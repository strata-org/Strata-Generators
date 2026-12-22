import StrataGenerators.Properties.PipelineTrace
import StrataGenerators.Test.Generators
import StrataGenerators.Properties.VerifierAgreement
import Strata.Languages.Core

/-!
# Phase orders other than the default

The orders here are a default phase order with a few edits: a phase dropped, two adjacent phases
swapped, or a nameable phase inserted. When repair accepts such an order, it must give an order
that validates exactly and that repair keeps as it is. A validated order must keep the claims of
each phase on generated programs, apart from known defects (`knownOrderMessages`) or `typeCheck`
on an input that does not type-check. Dropping a phase, or adding a phase that rewrites without
changing which assertions hold, must never turn a proved assertion into a refuted one or the
converse.

Key definitions: `editedOrders`, `repairFailure`, `orderViolations`, `knownOrderMessages`,
`editedOrderRuns`, `GenOrderedProgram`.
-/

namespace StrataGenerators.PhaseOrders

open Lambda Core
open StrataGenerators.PhaseChangedFlag
open StrataGenerators.PipelineTrace
open StrataGenerators.Test (TycheFeatures)

/-- The names of the phases of `ps`, in order. -/
def phaseNames (ps : List PipelinePhase) : List String := ps.map (·.phase.name)

/-- One edit of a phase order. An index past the end of the order or of the vocabulary wraps. -/
inductive OrderEdit where
  /-- Drop the phase at an index. -/
  | drop (i : Nat)
  /-- Swap the phases at an index and the next index. -/
  | swap (i : Nat)
  /-- Insert the phase of the vocabulary at the first index before the phase at the second. -/
  | insert (k i : Nat)
  deriving Repr

/-- `e` applied to the order `ps`, with a label for the edit (`drop P`, `swap P and Q`,
    `insert P before Q`); an insertion takes its phase from `vocab`. -/
def OrderEdit.apply (vocab ps : List PipelinePhase) (e : OrderEdit) :
    String × List PipelinePhase :=
  let n := ps.length
  let name (i : Nat) := ((ps[i]?).map (·.phase.name)).getD "the end"
  match e with
  | .drop i =>
    let i := i % max n 1
    (s!"drop {name i}", ps.eraseIdx i)
  | .swap i =>
    let i := i % max (n - 1) 1
    (s!"swap {name i} and {name (i + 1)}",
     ps.take i ++ ((ps.drop i).take 2).reverse ++ ps.drop (i + 2))
  | .insert k i =>
    let i := i % (n + 1)
    match vocab[k % max vocab.length 1]? with
    | some ph => (s!"insert {ph.phase.name} before {name i}", ps.take i ++ ph :: ps.drop i)
    | none => ("insert nothing", ps)

/-- Each edit of an order of length `n` over a vocabulary of `m` phases, each once. -/
def allEdits (n m : Nat) : List OrderEdit :=
  (List.range n).map .drop ++ (List.range (n - 1)).map .swap ++
    (List.range m).flatMap fun k => (List.range (n + 1)).map (.insert k)

/-- A phase order edited from the default order of a VC generation mode. -/
structure EditedOrder where
  /-- The mode and the edits. -/
  label : String
  /-- The default order of the mode. -/
  base : List PipelinePhase
  /-- The edited order, or the order it validates to. -/
  phases : List PipelinePhase

/-- The mode at index `mode` of `sweptModes`, the phases it can name, and its default order. -/
def modeOrder (mode : Nat) : Core.VCGenMode × List PipelinePhase × List PipelinePhase :=
  let m := (sweptModes[mode % sweptModes.length]?).getD .wp
  (m, Strata.Core.nameablePhases { phaseOptions with vcgen := m },
   pipelinePhasesWith phaseOptions m)

/-- The default order of the mode at index `mode` of `sweptModes`, with `edits` applied in turn
    over the phases the mode can name. -/
def applyEdits (mode : Nat) (edits : List OrderEdit) : EditedOrder :=
  let (m, vocab, base) := modeOrder mode
  let (labels, ps) := edits.foldl (fun (ls, ps) e =>
    let (l, next) := e.apply vocab ps
    (ls ++ [l], next)) ([], base)
  ⟨s!"{m.flagName}: {", ".intercalate labels}", base, ps⟩

/-- The orders one edit away from the default order of each mode of `sweptModes`: one phase
    dropped, two adjacent phases swapped, or one phase the mode can name inserted. -/
def editedOrders : List EditedOrder :=
  (List.range sweptModes.length).flatMap fun mode =>
    let (_, vocab, base) := modeOrder mode
    (allEdits base.length vocab.length).map fun e => applyEdits mode [e]

/-- What is wrong with the repair of `ps`, if anything: the order repair returns must validate
    exactly, and repairing it again must keep it as it is with no warning. `none` also when repair
    refuses `ps`. -/
def repairFailure (ps : List PipelinePhase) : Option String :=
  match Strata.Core.validatePipelineRepairing ps with
  | .error _ => none
  | .ok (vp, _) =>
    match Strata.Core.validatePipelineFromExact ProgramFactSet.empty vp.phases with
    | .error e => some s!"the repaired order {phaseNames vp.phases} does not validate: {e}"
    | .ok _ =>
      match Strata.Core.validatePipelineRepairing vp.phases with
      | .error e => some s!"repairing the repaired order fails: {e}"
      | .ok (again, ws) =>
        if ws.isEmpty && phaseNames again.phases == phaseNames vp.phases then none
        else some s!"repairing the repaired order changes it again: {ws}"

/-- The validated pipeline of `ps` when `ps` validates exactly. -/
def validatedExactly? (ps : List PipelinePhase) : Option (ValidatedPipeline ProgramFactSet.empty) :=
  (Strata.Core.validatePipelineFromExact ProgramFactSet.empty ps).toOption

/-- The order `ps` validates to: `ps` itself when it validates exactly, else the order repair
    gives, and `none` when repair refuses it too. -/
def validatedPhases (ps : List PipelinePhase) : Option (List PipelinePhase) :=
  match validatedExactly? ps with
  | some vp => some vp.phases
  | none => (Strata.Core.validatePipelineRepairing ps).toOption.map (·.1.phases)

/-- `o` with the phases `validatedPhases` gives, `none` when it does not validate. -/
def EditedOrder.validated? (o : EditedOrder) : Option EditedOrder :=
  (validatedPhases o.phases).map ({ o with phases := · })

/-- The orders of `editedOrders` that validate, each with the phases `validatedPhases` gives. -/
def validatedOrders : List EditedOrder := editedOrders.filterMap (·.validated?)

/-- The part of the diagnostic a phase raises on a label in the namespace it reserves for its
    markers. -/
def markerLabelMessage : String := "reserves for its markers"

/-- The phases that refuse a label in the namespace they reserve for their markers, so a second
    run of one of them refuses the markers its first run wrote. -/
def markerPhases : List String :=
  [Core.loopElimPipelinePhase, Core.insertLoopInvariantAssertsPipelinePhase,
   Core.callElimPipelinePhase, Core.cfgLoopElimPipelinePhase].map (·.phase.name)

/-- The name of the type-checking phase. -/
def typeCheckName : String := (Core.typeCheckPipelinePhase phaseOptions).phase.name

/-- The part of the diagnostic `typeCheck` raises on a call of a copy `monomorphizeFunctions`
    made. `typeCheck` checks against `Core.Factory`, and not the factory of the transform state
    the copies are added to, so it raises when it runs after monomorphization. -/
def monoCopyMessage : String := "Cannot infer the type of this operation: `$__mono"

/-- The part of the diagnostic `symExec` raises on a free variable, such as one in an obligation
    unit that `declObligations` writes when it runs before `symExec`. -/
def unboundVariableMessage : String := "unbound program variable"

/-- The known defects a validated order shows on generated programs: the phases that raise each
    one, and the part of the diagnostic they raise. -/
def knownOrderMessages : List (List String × String) :=
  [(markerPhases, markerLabelMessage), ([typeCheckName], monoCopyMessage),
   ([(Core.symExecPipelinePhase phaseOptions).phase.name], unboundVariableMessage)]

/-- Whether the diagnostic `e` that the phase named `phase` raises is the diagnostic of a known
    defect. -/
def isKnownOrderMessage (phase e : String) : Bool :=
  knownOrderMessages.any fun (phases, msg) =>
    phases.contains phase && StrataGenerators.Test.holdsSubstring e msg

/-- The claims at step `s` of a validated order that fail. The phase keeps the checkable facts
    the order tracks after it on its output and the ones it requires on its input, keeps
    distinct names distinct, keeps a well-typed program well typed where
    `retypeFailingExceptLift` checks it, and declares only fresh generated names. When
    `mustRun`, it also raises no diagnostic other than one of `knownOrderMessages`, or one from
    `typeCheck` on an input that does not type-check, as the output of `declObligations` may
    not, since its obligation units assert over free variables. -/
def orderStepFailing (mustRun : Bool) (s : PhaseStep) : List String :=
  let name := s.phase.phase.name
  let excused := name == typeCheckName && !inputTypeChecks s
  (match s.result with
    | .error e =>
      if mustRun && !excused && !isKnownOrderMessage name e
      then [s!"raises: {(e.takeEnd 300).toString}"]
      else []
    | .ok _ => []) ++
  (factsOutFailing s).map (s!"fact {·} fails on the output") ++
  (requiresFailing s).map (s!"required fact {·} fails on the input") ++
  retypeFailingExceptLift s ++ freshFailing s

/-- The claims of `orderStepFailing` that fail when the validated order `o` runs on `p`, each
    labeled with the order and the phase. Any diagnostic is allowed when the default order of the
    mode raises one on `p` too. -/
def orderViolations (o : EditedOrder) (p : Program) : List String :=
  let mustRun := (tracePipeline o.base p).all (·.result matches .ok _)
  violationsIn [(o.label, o.phases)] (orderStepFailing mustRun) p

/-- The diagnostics the phases `ps` raise on `p`. -/
def orderDiagnostics (ps : List PipelinePhase) (p : Program) : List String :=
  (tracePipeline ps p).filterMap fun s =>
    match s.result with
    | .error e => some e
    | .ok _ => none

/-- The diagnostics the order of `validatedOrders` labeled `label` raises on `p`; `none` when no
    order has that label. -/
def labeledOrderDiagnostics (label : String) (p : Program) : Option (List String) :=
  (validatedOrders.find? (·.label == label)).map (orderDiagnostics ·.phases p)

/-- The diagnostics the default order of `mode` raises on `p`. -/
def defaultDiagnostics (mode : Core.VCGenMode) (p : Program) : List String :=
  orderDiagnostics (pipelinePhasesWith phaseOptions mode) p

/-- `function f (x : int) : int requires x == 1; { int.safeMod(1, x) }`. Its body calls a function
    with a precondition, so `precondElim` adds a well-formedness lemma for `f`: under the
    precondition of `f`, the precondition of the call holds. `declObligations` turns the lemma
    into an obligation unit with no parameters that asserts it over the free variable `x@1`. -/
def declObligationsWitness : Program :=
  let m := Core.coreLoc
  let x : Expression.Expr := .read m ⟨"x", ()⟩ (some .int)
  let one : Expression.Expr := .const m (.intConst 1)
  let safeMod : Expression.Expr :=
    .op m ⟨"Int.SafeMod", ()⟩ (some (.arrow .int (.arrow .int .int)))
  let f : Function :=
    { name := ⟨"f", ()⟩, inputs := [(⟨"x", ()⟩, .int)], output := .int,
      body := some (LExpr.mkApp m safeMod [one, x]),
      preconditions := [{ expr := .eq m x one, md := default }] }
  { decls := [.func f .empty] }

/-- `procedure P (x : int) { while (x == 0) invariant [i]: true { } }`. -/
def loopMarkersWitness : Program :=
  let m := Core.coreLoc
  let x : Expression.Expr := .read m ⟨"x", ()⟩ (some .int)
  let md : Imperative.MetaData Expression := #[]
  let loop : Statement :=
    .loop (.det (.eq m x (.const m (.intConst 0)))) none [("i", .const m (.boolConst true))] [] md
  let hdr : Procedure.Header :=
    { name := ⟨"P", ()⟩, typeArgs := [], inputs := [(⟨"x", ()⟩, .int)], outputs := [] }
  { decls := [.proc { header := hdr, spec := default, body := .structured [loop] false } .empty] }

/-- `procedure P (x : int) { while (x == 0) invariant [i]: true { } }` with its body lowered to a
    control-flow graph. -/
def cfgLoopWitness : Program :=
  { decls := loopMarkersWitness.decls.map fun
      | .proc q md =>
        let body := match q.body with
          | .structured ss _ => ((Core.stmtsToCFG ss).map (.cfg · false)).getD q.body
          | b => b
        .proc { q with body } md
      | d => d }

/-- `procedure Q () returns (r : int) {}` and `procedure P () { var y : int; call y := Q(); }`. -/
def callTwiceWitness : Program :=
  let md : Imperative.MetaData Expression := #[]
  let y : Expression.Ident := ⟨"y", ()⟩
  let q : Procedure :=
    { header :=
        { name := ⟨"Q", ()⟩, typeArgs := [], inputs := [], outputs := [(⟨"r", ()⟩, .int)] },
      spec := default, body := .structured [] false }
  let p : Procedure :=
    { header := { name := ⟨"P", ()⟩, typeArgs := [], inputs := [], outputs := [] },
      spec := default,
      body := .structured
        [.cmd (.cmd (.init y (.forAll [] .int) .nondet md)), Statement.call "Q" none [.outArg y] md]
        false }
  { decls := [.proc q .empty, .proc p .empty] }

/-- `function g () : Set int { Set.empty<int>() }`. Monomorphization adds a copy of `Set.empty` at
    `int` to the factory of the transform state and calls the copy in `g`. -/
def monoCopyWitness : Program :=
  let m := Core.coreLoc
  let setInt : LMonoTy := .tcons "Set" [.int]
  let g : Function :=
    { name := ⟨"g", ()⟩, inputs := [], output := setInt,
      body := some (.op m ⟨"Set.empty", ()⟩ (some setInt)) }
  { decls := [.func g .empty] }

/-- Phases that rewrite a program or its obligations without changing which assertions hold.
    Procedure inlining is not among them: an assertion after a call that the callee's contract
    does not prove can follow from the callee's body. -/
def optionalRewritePhases : List String :=
  ["unrollBoundedQuantifiers", "functionInlining", "foldAxioms", "equalitySimplification",
   "contextualRewrite", "commonSubexprElim", "guardFwd", "defInline", "deadDefElim", "guardProp",
   "ctorFold"]

/-- The orders one edit away from `base` that validate exactly, each with a label: `base` without
    one phase, and `base` with one phase of `vocab` named in `optionalRewritePhases` and absent
    from `base`, at the first position where the order validates. -/
def verdictKeepingEdits (vocab base : List PipelinePhase) :
    List (String × ValidatedPipeline ProgramFactSet.empty) :=
  let drops := (List.range base.length).filterMap fun i =>
    (validatedExactly? (base.eraseIdx i)).map (s!"without {(phaseNames base)[i]?.getD ""}", ·)
  let extra := vocab.filter fun ph =>
    optionalRewritePhases.contains ph.phase.name && !(phaseNames base).contains ph.phase.name
  let inserts := extra.filterMap fun ph =>
    ((List.range (base.length + 1)).findSome? fun i =>
      validatedExactly? (base.take i ++ ph :: base.drop i)).map (s!"with {ph.phase.name}", ·)
  drops ++ inserts

open StrataGenerators.VerifierAgreement in
/-- For the modes `wp` and `symbolic`, a run of `baseOptions` under the mode through each order of
    `verdictKeepingEdits` of the mode's default order, with the run through the default order as
    its base. An edit can add or remove obligations, so the comparison covers the labels both runs
    check: neither run proves what the other refutes. -/
def editedOrderRuns : List VariantRun :=
  [Core.VCGenMode.wp, .symbolic].flatMap fun mode =>
    let opts := { baseOptions with vcgen := mode }
    (verdictKeepingEdits (Strata.Core.nameablePhases opts) (pipelinePhasesWith opts mode)).map
      fun (edit, vp) =>
        { name := s!"{mode.flagName} {edit}",
          run := fun p => StrataGenerators.AdtLawsSmt.verifyWithOptions opts p (some vp),
          base := if mode matches .wp then none
            else some (StrataGenerators.AdtLawsSmt.verifyWithOptions opts),
          disagreements := fun b o => verdictDisagreements (sharedLabels b o) o false }

/-- A generated program, and edits of the default order of the mode at an index of
    `sweptModes` that give an order that validates. -/
structure GenOrderedProgram where
  /-- The program the edited order runs on. -/
  gp : GenProgram
  /-- The index of the mode in `sweptModes`. -/
  mode : Nat
  /-- The edits, applied in turn. -/
  edits : List OrderEdit

/-- The edited order of `x`, before validation. -/
def GenOrderedProgram.order (x : GenOrderedProgram) : EditedOrder := applyEdits x.mode x.edits

/-- What fails for `x`: the repair claims of `repairFailure` on its edited order, and the claims of
    `orderViolations` when that order validates. -/
def GenOrderedProgram.violations (x : GenOrderedProgram) : List String :=
  (repairFailure x.order.phases).toList ++
    ((x.order.validated?).map (orderViolations · x.gp.prog)).getD []

instance : Repr GenOrderedProgram where
  reprPrec x _ := s!"phase order {x.order.label}:\n" ++ repr x.gp

/-- One edit: a drop, a swap or an insertion, each as likely, with indices at most 40, which
    wrap. -/
def drawEdit : Plausible.Gen OrderEdit := do
  let kind ← Plausible.Gen.choose Nat 0 2 (Nat.zero_le _)
  let i ← Plausible.Gen.choose Nat 0 40 (Nat.zero_le _)
  let k ← Plausible.Gen.choose Nat 0 40 (Nat.zero_le _)
  return match kind.val with
    | 0 => .drop i.val
    | 1 => .swap i.val
    | _ => .insert k.val i.val

/-- A mode and one to three edits of its default order that give an order that validates, drawn
    again until they do, at most 200 times; the default order of `wp` after that. -/
def drawValidEdits : Plausible.Gen (Nat × List OrderEdit) := do
  for _ in List.range 200 do
    let mode ← Plausible.Gen.choose Nat 0 (sweptModes.length - 1) (Nat.zero_le _)
    let count ← Plausible.Gen.choose Nat 1 3 (by omega)
    let edits ← (List.range count.val).mapM fun _ => drawEdit
    if (applyEdits mode.val edits).validated?.isSome then return (mode.val, edits)
  return (sweptModes.findIdx (· matches .wp), [])

instance : Plausible.Arbitrary GenOrderedProgram where
  arbitrary := do
    let gp ← Plausible.Arbitrary.arbitrary
    let (mode, edits) ← drawValidEdits
    return ⟨gp, mode, edits⟩

/-- One edit fewer, when the order still validates, or the program shrunk as a `GenProgram`. -/
instance : Plausible.Shrinkable GenOrderedProgram where
  shrink x :=
    ((List.range x.edits.length).filterMap fun i =>
      let y := { x with edits := x.edits.eraseIdx i }
      if y.order.validated?.isSome then some y else none) ++
    (Plausible.Shrinkable.shrink x.gp).map ({ x with gp := · })

instance : TycheFeatures GenOrderedProgram where
  features x := TycheFeatures.features x.gp ++
    [("phase_order", .nominal x.order.label), ("num_edits", .ordinal x.edits.length)]

end StrataGenerators.PhaseOrders
