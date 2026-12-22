import StrataGenerators.Properties.VerifierAgreement
import StrataGenerators.Properties.InterpEquivalence

/-!
# Renaming local variables flips no verdict

Renaming the locals of a structured procedure body to unused names gives an equivalent program,
so under `wp`, `symbolic` and `symexec` it flips no verdict, keeps an obligation for each
assertion, and raises only where the original raises. The new name of a local is a version
name (`b@1` for `b`) of another variable of the procedure when there is one, to check that the
verifier keeps it apart from the versions it makes.

Key definitions: `bodyLocals`, `renameLocals`, `unrenameLabel`, `renamingRuns`.
-/

namespace StrataGenerators.AlphaRenaming

open Lambda Core Imperative
open StrataGenerators.VerifierAgreement
open StrataGenerators.Procedure.TestSupport (bodyStmts)

/-- The variables the body of `q` declares that are not parameters of `q`, each once. -/
def bodyLocals (q : Procedure) : List Expression.Ident :=
  let ps := (StrataGenerators.InterpEquivalence.params q).map (·.1.name)
  let declared := Block.definedVars (P := Expression) (C := Command) (bodyStmts q.body) false
  declared.foldl (fun acc x =>
    if ps.contains x.name || acc.any (·.name == x.name) then acc else acc ++ [x]) []

/-- The first name not in `taken` among `v@1`, ..., `v@64`, where `v` is the first of `vars`
    other than `x` (else `x`), then `x@renamed`, `x@renamed1`, ... -/
def versionLikeName (taken : List String) (vars : List String) (x : String) : String :=
  let v := (vars.find? (· != x)).getD x
  let fresh := (List.range 64).findSome? fun j =>
    let n := s!"{v}@{j + 1}"
    if taken.contains n then none else some n
  let renamed (j : Nat) := if j == 0 then s!"{x}@renamed" else s!"{x}@renamed{j}"
  fresh.getD ((((List.range (taken.length + 1)).map renamed).find? (!taken.contains ·)).getD
    (renamed 0))

/-- `q` with `bodyLocals q` renamed by `versionLikeName` apart from `taken` and each other, and
    the old and new name pairs. A body that is not structured is kept. -/
def renameProcLocals (taken : List String) (q : Procedure) :
    Procedure × List (String × String) :=
  match q.body with
  | .structured ss isOpaque =>
    let vars := (StrataGenerators.InterpEquivalence.params q).map (·.1.name) ++
      (bodyLocals q).map (·.name)
    let (ss', pairs) := (bodyLocals q).foldl (fun (ss, pairs) x =>
      let n := versionLikeName (taken ++ pairs.map (·.2)) vars x.name
      (Statements.renameVar ss x ⟨n, x.metadata⟩ none, pairs ++ [(x.name, n)])) (ss, [])
    ({ q with body := .structured ss' isOpaque }, pairs)
  | _ => (q, [])

/-- `p` with the locals of each procedure renamed by `renameProcLocals`, apart from every name
    `p` or its procedures declare and the new names of earlier procedures, with the old and new
    name pairs. -/
def renameLocals (p : Program) : Program × List (String × String) :=
  let taken := p.declaredNames ++ p.decls.flatMap fun
    | .proc q _ => q.varNames
    | _ => []
  let (decls, pairs) := p.decls.foldl (fun (ds, pairs) d =>
    match d with
    | .proc q md =>
      let (q', more) := renameProcLocals (taken ++ pairs.map (·.2)) q
      (ds ++ [.proc q' md], pairs ++ more)
    | _ => (ds ++ [d], pairs)) ([], [])
  ({ p with decls }, pairs)

/-- The label `l` of the renamed program as a label of the original, given `(old, new)` pairs:
    `precondElim` names the precondition checks of an assignment after the variable
    (`set_x_calls_…`). -/
def unrenameLabel (names : List (String × String)) (l : String) : String :=
  (names.findSome? fun (old, new) =>
    let pre := s!"set_{new}_calls_"
    if l.startsWith pre then some s!"set_{old}_calls_{l.drop pre.length}" else none).getD l

/-- Whether a procedure of `p` declares a local variable in its body. -/
def hasBodyLocal (p : Program) : Bool :=
  (StrataGenerators.Program.UnprovenTransforms.programProcs p).any fun (_, q) =>
    !(bodyLocals q).isEmpty

/-- The run under `mode` on `renameLocals` of the program, labels mapped back, against the
    original: no flipped verdict, no lost obligation and no new error. -/
def renamingRun (mode : Core.VCGenMode) : VariantRun :=
  let verify : Program → IO (Except String (Array VCResult)) :=
    StrataGenerators.AdtLawsSmt.verifyWithOptions { baseOptions with vcgen := mode }
  { name := s!"renamed locals, vcgen {mode.flagName}",
    run := fun p => do
      let (p', names) := renameLocals p
      return (← verify p').map (·.map fun r =>
        { r with obligation.label := unrenameLabel names r.obligation.label }),
    base := if mode matches .wp then none else some verify,
    disagreements := fun base other =>
      verdictDisagreements base other false ++ base.filterMap fun (l, v) =>
        if v != .refuted && (other.lookup l).isNone then some s!"{l}: no obligation after renaming"
        else none,
    comparedOnError := true,
    changes := some ("with a local renamed", hasBodyLocal) }

/-- `renamingRun` under `wp`, `symbolic` and `symexec`. -/
def renamingRuns : List VariantRun :=
  [.wp, .symbolic, .symexec Core.MergeMode.default].map renamingRun

/-- `procedure P (x : int) { var y : int := x; assert [a]: y == x; }`. -/
def renamingWitness : Program :=
  let m := Core.coreLoc
  let x : Expression.Expr := .read m ⟨"x", ()⟩ (some .int)
  let y : Expression.Ident := ⟨"y", ()⟩
  let md : MetaData Expression := #[]
  let stmts : List Statement :=
    [.cmd (.cmd (.init y (.forAll [] .int) (.det x) md)),
     .cmd (.cmd (.assert "a" (.eq m (.read m y (some .int)) x) md))]
  let hdr : Procedure.Header :=
    { name := ⟨"P", ()⟩, typeArgs := [], inputs := [(⟨"x", ()⟩, .int)], outputs := [] }
  { decls := [.proc { header := hdr, spec := default, body := .structured stmts false } .empty] }

/-- The names of the locals of each procedure of `p`, and whether a procedure of `p` has a
    parameter named `n` or a body that declares, reads or assigns a variable named `n`. -/
def procLocalsAndUses (p : Program) (n : String) : List (List String) × Bool :=
  let procs := (StrataGenerators.Program.UnprovenTransforms.programProcs p).map (·.2)
  let uses (q : Procedure) : List String :=
    q.varNames ++ (HasVarsImp.readVars (P := Expression) q.body ++
      HasVarsImp.modifiedVars (P := Expression) q.body).map (·.name)
  (procs.map fun q => (bodyLocals q).map (·.name), procs.any fun q => (uses q).contains n)

end StrataGenerators.AlphaRenaming
