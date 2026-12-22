import StrataGenerators.Properties.VerifierAgreement
import StrataGenerators.Properties.InterpEquivalence

/-!
# Renaming local variables flips no verdict

Renaming a variable that a structured procedure body declares, at every read and write, to a
name the program does not use gives an equivalent program. So under each of the VC generators
`wp`, `symbolic` and `symexec`, the verifier never proves an assertion in one that it refutes in
the other, keeps an obligation for each assertion, and raises on the renamed program only where
it raises on the original. The
fresh names are built the way symbolic evaluation names the versions of a variable (`b@1` for
the first version of `b`), usually from another variable of the same procedure, so the renaming
also checks that the verifier keeps such a name apart from the names it makes.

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

/-- A name for `x` that is not in `taken`: the first of `v@1`, ..., `v@64` for the first
    variable `v` of `vars` other than `x`, or for `x` when there is none; when all of them are
    taken, the first of `x@renamed`, `x@renamed1`, `x@renamed2`, ... -/
def versionLikeName (taken : List String) (vars : List String) (x : String) : String :=
  let v := (vars.find? (· != x)).getD x
  let fresh := (List.range 64).findSome? fun j =>
    let n := s!"{v}@{j + 1}"
    if taken.contains n then none else some n
  let renamed (j : Nat) := if j == 0 then s!"{x}@renamed" else s!"{x}@renamed{j}"
  fresh.getD ((((List.range (taken.length + 1)).map renamed).find? (!taken.contains ·)).getD
    (renamed 0))

/-- `q` with each variable of `bodyLocals q` renamed by `versionLikeName`, avoiding `taken` and the
    names it gives, and each old name paired with its new name. A body other than a structured one
    is kept. -/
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

/-- `p` with the local variables of each procedure renamed by `renameProcLocals`, avoiding every
    name `p` declares, every variable name of its procedures and the names given in earlier
    procedures; and each old name paired with its new name. -/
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

/-- The label `l` of the renamed program as a label of the original, given the pairs of an old
    name and its new name: `precondElim` names the precondition checks of an assignment after
    the assigned variable (`set_x_calls_…`). Other labels are kept. -/
def unrenameLabel (names : List (String × String)) (l : String) : String :=
  (names.findSome? fun (old, new) =>
    let pre := s!"set_{new}_calls_"
    if l.startsWith pre then some s!"set_{old}_calls_{l.drop pre.length}" else none).getD l

/-- Whether a procedure of `p` declares a local variable in its body. -/
def hasBodyLocal (p : Program) : Bool :=
  (StrataGenerators.Program.UnprovenTransforms.programProcs p).any fun (_, q) =>
    !(bodyLocals q).isEmpty

/-- The run of `baseOptions` under `mode` on the program with its locals renamed, its labels
    mapped back by `unrenameLabel`, compared on every label with the run under `mode` on the
    original program: neither proves what the other refutes, and the renamed program keeps an
    obligation for each label of the original. A renamed run that raises where the original
    does not is a disagreement. -/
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
