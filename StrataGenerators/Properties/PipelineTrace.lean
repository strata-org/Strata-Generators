import StrataGenerators.Properties.PhaseChangedFlag
import StrataGenerators.Properties.UnprovenTransforms
import StrataGenerators.Test.Cli

/-!
# Running the default pipeline phase by phase

`Core.verify` runs the phases of `corePipelinePhases` through `runTransformsRecording`, which
returns only the last program. The properties here need every intermediate program, so
`tracePipeline` runs the same phases with the same transform state and returns one `PhaseStep`
per phase: its input, its result, and the facts the phase contracts say hold on the input.

Key definitions: `tracePipeline`, `tracedPipelines`, `PhaseStep`, `violationsIn`,
`factViolations`, `requiresViolations`, `retypeViolations`, `freshViolations`, `rerunViolations`,
`twiceViolations`, `callElimViolations`.
-/

namespace StrataGenerators.PipelineTrace

open Lambda Core
open StrataGenerators.PhaseChangedFlag
open StrataGenerators.Program.TestSupport
open StrataGenerators.Procedure.TestSupport (bodyStmts findProc)
open StrataGenerators.Program.UnprovenTransforms (declNames nodup allLabels stmtsAssertLabels)

/-- One phase of a traced pipeline run. -/
structure PhaseStep where
  phase : PipelinePhase
  /-- The transform state the phase runs from. -/
  stateIn : Transform.CoreTransformState
  input : Program
  /-- The facts that the contracts of the phases before this one say hold on `input`. -/
  factsIn : ProgramFactSet
  /-- The changed flag and output, or the diagnostic the phase raised. -/
  result : Except String (Bool × Program)
  /-- The transform state after the phase. -/
  stateOut : Transform.CoreTransformState

/-- The program the phase returned, if it did not raise a diagnostic. -/
def PhaseStep.output? (s : PhaseStep) : Option Program :=
  match s.result with
  | .ok (_, p) => some p
  | .error _ => none

/-- The facts the pipeline tracks after the phase: what it establishes, and what it preserves
    of the facts on its input. -/
def PhaseStep.factsOut (s : PhaseStep) : ProgramFactSet :=
  Strata.Pipeline.applyPhase s.phase.establishes s.phase.preserves s.factsIn

/-- The state `runTransformsRecording` starts a run from: it records `p` as the current program
    and does not let the first phase trust the recorded identifier prefixes. -/
def runStart (st : Transform.CoreTransformState) (p : Program) : Transform.CoreTransformState :=
  { st with currentProgram := some p, identPrefixesTrusted := false, unchangedSteps := [],
            heapLayoutApplied := false }

/-- Runs `phases` on `p` from `st`, threading the transform state and the tracked facts as
    `runTransformsRecording` does. The trace stops after the first phase that raises a
    diagnostic. -/
def traceFrom (st : Transform.CoreTransformState) (σ : ProgramFactSet) (p : Program) :
    List PipelinePhase → List PhaseStep
  | [] => []
  | pp :: rest =>
    match Transform.runWith p pp.transform st with
    | (.ok (changed, next), st') =>
      let step : PhaseStep :=
        ⟨pp, st, p, σ, .ok (changed, next), st'⟩
      let trusted := pp.maintainsIdentPrefixes &&
        (st.identPrefixesTrusted || next.identPrefixesCovered)
      step :: traceFrom { st' with identPrefixesTrusted := trusted } step.factsOut next rest
    | (.error e, st') => [⟨pp, st, p, σ, .error (s!"{e.message}"), st'⟩]

/-- The steps of a run of `phases` on `p`, as `Core.verify` runs them: from a state whose factory
    is `Core.Factory`, in two runs split after type checking (`splitAfterTypeCheck`), the second
    continuing from the state the first ends in. -/
def tracePipeline (phases : List PipelinePhase) (p : Program) : List PhaseStep :=
  let st0 := { Transform.CoreTransformState.emp with factory := Core.Factory }
  let (tc, linked) := splitAfterTypeCheck phases
  let first := traceFrom (runStart st0 p) ProgramFactSet.empty p tc
  match first.getLast? with
  | none => traceFrom (runStart st0 p) ProgramFactSet.empty p linked
  | some last =>
    match last.result with
    | .ok (_, q) => first ++ traceFrom (runStart last.stateOut q) last.factsOut q linked
    | .error _ => first

/-- The default phase order under each mode of `sweptModes` (`symbolic`, `wp` and `symexec`),
    labeled by the mode's flag name. -/
def tracedPipelines : List (String × List PipelinePhase) :=
  sweptModes.map fun mode => (mode.flagName, pipelinePhasesWith phaseOptions mode)

/-- The mode and phase of `s`, followed by `what` when it is not empty. -/
def stepLabel (mode : String) (s : PhaseStep) (what : String := "") : String :=
  s!"{mode}/{s.phase.phase.name}" ++ (if what.isEmpty then "" else s!": {what}")

/-- The labels `check` reports on the steps of each run of `runs` on `p`, where a run is a label
    and a phase list; `check` also gets the names of the phases that ran before the step. -/
def violationsIn (runs : List (String × List PipelinePhase))
    (check : List String → PhaseStep → List String) (p : Program) : List String :=
  runs.flatMap fun (mode, phases) =>
    ((tracePipeline phases p).foldl (fun (earlier, acc) s =>
        (s.phase.phase.name :: earlier, acc ++ (check earlier s).map (stepLabel mode s ·)))
      ([], [])).2

/-- The labels `check` reports on the steps of every traced pipeline run on `p`. -/
def violationsOver (check : PhaseStep → List String) (p : Program) : List String :=
  violationsIn tracedPipelines (fun _ => check) p

-- ── Fact contracts ────────────────────────────────────────────────────────

/-- The facts of `σ` that have an executable check and fail it on `p`. -/
def failingFacts (σ : ProgramFactSet) (p : Program) : List String :=
  (Strata.Pipeline.factsOf σ).filterMap fun f =>
    match f.check? with
    | some c => if c p then none else some f.name
    | none => none

/-- The checkable facts the pipeline says hold after the step that fail on its output. -/
def factsOutFailing (s : PhaseStep) : List String :=
  match s.output? with
  | some out => failingFacts s.factsOut out
  | none => []

/-- The checkable facts a phase requires that fail on its input. -/
def requiresFailing (s : PhaseStep) : List String :=
  failingFacts s.phase.requires s.input

/-- The mode, phase and fact of each checkable fact the pipeline tracks after a phase that fails
    on the phase's output. -/
def factViolations (p : Program) : List String := violationsOver factsOutFailing p

/-- The mode, phase and fact of each checkable fact a phase requires that fails on its input. -/
def requiresViolations (p : Program) : List String := violationsOver requiresFailing p

-- ── Type checking and declared names ──────────────────────────────────────

/-- The phases that turn a program into the proof obligations the back end reads, and SSA, which
    turns them into passive form. Their output holds assertions and axioms over free variables
    and declares a recursive function as a plain function, so the checker does not accept it as
    a program, by design. -/
def obligationPhases : List String :=
  [(Core.symbolicEvalPipelinePhase phaseOptions).phase.name,
   (Core.declObligationsPipelinePhase phaseOptions).phase.name,
   (Core.symExecPipelinePhase phaseOptions).phase.name,
   Core.ssaPipelinePhase.phase.name]

/-- Whether `s` is a `stringsToSmt` step whose output `out` holds a `distinct` declaration or a
    procedure with an expression that still has a non-SMT string. The phase keeps such a term at
    its source types while it retypes the declarations the term reads, so the output does not
    type-check. It does so for the values of a `distinct` whose type holds a function type
    (`distinctOfFunctionsWitness`), and for a command it cannot translate that reads a variable
    whose declaration it translates (`keptCommandWitness`). -/
def stringsToSmtKeepsSourceTerm (s : PhaseStep) (out : Program) : Bool :=
  s.phase.phase.name == Core.stringsToSmtPipelinePhase.phase.name &&
    out.decls.any fun d => match d with
      | .distinct .. | .proc .. => d.allExprs.any Core.exprHasNonSmtStr
      | _ => false

/-- The checker's diagnostic for `p` against the factory `F`, cut to its end, where the checker
    writes what it rejected; `none` when it accepts `p`. -/
def typeCheckErrorWith (F : Lambda.Factory CoreLParams) (p : Program) : Option String :=
  (progTypeCheckError p F).map fun e => (e.takeEnd 200).toString

/-- Whether the type checker accepts the input of `s` with the factory the phase runs from. -/
def inputTypeChecks (s : PhaseStep) : Bool := (progTypeCheckError s.input s.stateIn.factory).isNone

/-- Whether the type-check half of `retypeFailing` makes a claim at `s`: the phase returned a
    program, is not one of `obligationPhases`, is not `stringsToSmtKeepsSourceTerm`, and its
    input type-checks. After the obligation phases the input of a phase holds free variables and
    seldom type-checks, so the claim covers the program-to-program phases and few steps of the
    phases after them. -/
def typeCheckClaimed (s : PhaseStep) : Bool :=
  match s.output? with
  | some out => !obligationPhases.contains s.phase.phase.name &&
      !stringsToSmtKeepsSourceTerm s out &&
      inputTypeChecks s
  | none => false

/-- The type-check half of `retypeFailing`: when `typeCheckClaimed s`, the output type-checks. -/
def typeCheckFailing (s : PhaseStep) : List String :=
  match s.output? with
  | some out =>
    if !typeCheckClaimed s then [] else
    match typeCheckErrorWith s.stateOut.factory out with
    | some e => [s!"output does not type-check: {e}"]
    | none => []
  | none => []

/-- A phase whose input type-checks has an output that type-checks (`typeCheckFailing`, only when
    `checkTypes` holds), and a phase whose input declares distinct names has an output that
    does. -/
def retypeFailing (checkTypes : Bool) (s : PhaseStep) : List String :=
  match s.output? with
  | none => []
  | some out =>
    (if checkTypes then typeCheckFailing s else [])
    ++ (if nodup (declNames s.input) && !nodup (declNames out)
      then ["output declares a name twice"] else [])

/-- The phase whose output fails the type-check half of `retypeFailing` on generated input for a
    known reason: the function `lambdaLift` lifts a lambda to carries the lambda's defining
    axiom, which mentions the function itself, and the checker cannot type that use. -/
def lambdaLiftPhaseName : String := Core.lambdaLiftPipelinePhase.phase.name

/-- The message the checker gives for the known reason of `lambdaLiftPhaseName`. -/
def lambdaLiftKnownMessage : String := "Cannot infer the type of this operation"

/-- `retypeFailing` with the type-check half everywhere except at `lambdaLift`. -/
def retypeFailingExceptLift (s : PhaseStep) : List String :=
  retypeFailing (s.phase.phase.name != lambdaLiftPhaseName) s

/-- `retypeFailingExceptLift` over every traced run of `p`. -/
def retypeViolations (p : Program) : List String := violationsOver retypeFailingExceptLift p

/-- The type-check half of `retypeFailing` at `lambdaLift` alone, over every traced run of `p`,
    keeping the failures whose message does (`known`) or does not hold `lambdaLiftKnownMessage`. -/
def liftRetypeViolations (known : Bool) (p : Program) : List String :=
  violationsOver (fun s => if s.phase.phase.name == lambdaLiftPhaseName then
    (typeCheckFailing s).filter fun m =>
      StrataGenerators.Test.holdsSubstring m lambdaLiftKnownMessage == known
    else []) p

/-- The phase name of each step over the traced runs of `p` at which the type-check half of
    `retypeFailing` makes a claim. -/
def retypeInScope (p : Program) : List String :=
  tracedPipelines.flatMap fun (_, phases) =>
    (tracePipeline phases p).filterMap fun s =>
      if typeCheckClaimed s then some s.phase.phase.name else none

/-- Two functions `f` and `g` without inputs, of type `ty`, and the declaration
    `distinct [l]: [f, g]`. -/
def distinctOfFunctionsWitness (ty : LMonoTy) : Program :=
  let m := Core.coreLoc
  let fn (n : String) : Decl := .func { name := ⟨n, ()⟩, inputs := [], output := ty } .empty
  let c (n : String) : Expression.Expr := .op m ⟨n, ()⟩ (some ty)
  { decls := [fn "f", fn "g", .distinct ⟨"l", ()⟩ [c "f", c "g"] .empty] }

/-- A procedure that declares `x : cpString` with no initial value and asserts
    `forall k : Map keyTy int :: cpstr.in_smt(x)`. -/
def keptCommandWitness (keyTy : LMonoTy) : Program :=
  let m := Core.coreLoc
  let cp := LMonoTy.strOf .codePoints
  let x : Expression.Ident := ⟨"x", ()⟩
  let inSmt : Expression.Expr := .op m ⟨"CpStr.InSmt", ()⟩ (some (.arrow cp .bool))
  let body : Expression.Expr := .app m inSmt (.read m x (some cp))
  let claim := LExpr.all m "k" (some (LMonoTy.tcons "Map" [keyTy, .int])) body
  let md : Imperative.MetaData Expression := #[]
  let stmts : List Statement :=
    [.cmd (.cmd (.init x (.forAll [] cp) .nondet md)), .cmd (.cmd (.assert "a" claim md))]
  let hdr : Procedure.Header :=
    { name := ⟨"K", ()⟩, typeArgs := [], inputs := [], outputs := [] }
  { decls := [.proc { header := hdr, spec := default, body := .structured stmts false } .empty] }

/-- The checker's diagnostic for the output of each `stringsToSmt` step of every traced run of
    `p` whose input type-checks, `none` for an output it accepts. -/
def stringsToSmtOutputErrors (p : Program) : List (Option String) :=
  tracedPipelines.flatMap fun (_, phases) =>
    (tracePipeline phases p).filterMap fun s =>
      if s.phase.phase.name != Core.stringsToSmtPipelinePhase.phase.name || !inputTypeChecks s
      then none
      else s.output?.map (typeCheckErrorWith s.stateOut.factory)

-- ── Fresh names ───────────────────────────────────────────────────────────

/-- `xs` with one occurrence of each element of `ys` removed: the elements `xs` has more often
    than `ys`. -/
def listMinus (xs ys : List String) : List String := ys.foldl List.erase xs

/-- The names in the namespace reserved for generated names (`$__`) that `out` declares more
    often than `inp` does, as declarations or as variables of a procedure of the same name. -/
def newInternalNames (inp out : Program) : List String :=
  let procVars (p : Program) (n : String) : List String :=
    ((findProc p n).map Procedure.varNames).getD []
  let decls := listMinus out.declaredNames inp.declaredNames
  let vars := out.decls.flatMap fun
    | .proc q _ =>
      let n := CoreIdent.toPretty q.header.name
      listMinus q.varNames (procVars inp n)
    | _ => []
  (decls ++ vars).filter Strata.Name.isInternal

/-- Each generated name a phase declares is new: it is not a name of the phase's input, in any
    position (`Program.internalNames`). -/
def freshFailing (s : PhaseStep) : List String :=
  match s.output? with
  | none => []
  | some out =>
    let taken := Std.HashSet.ofList s.input.internalNames
    (newInternalNames s.input out).filterMap fun n =>
      if taken.contains n then some s!"declares {n}, a name of its input" else none

/-- The generated names the traced phases declare that their inputs already hold. -/
def freshViolations (p : Program) : List String := violationsOver freshFailing p

/-- The step a phase makes on its own output, continuing the transform state of the run, when the
    pipeline's facts after the phase cover what the phase requires and the checkable ones hold on
    that output. -/
def PhaseStep.rerun? (s : PhaseStep) : Option PhaseStep :=
  match s.output? with
  | none => none
  | some out =>
    if !(Strata.Pipeline.missingFacts s.phase.requires s.factsOut).isEmpty ||
        !(failingFacts s.phase.requires out).isEmpty then none
    else (traceFrom (runStart s.stateOut out) s.factsOut out [s.phase]).head?

/-- A phase run again on its own output declares only fresh generated names, and keeps a
    well-typed program well typed with distinct declared names, with the type-check half skipped
    at `lambdaLift` (`retypeFailingExceptLift`). -/
def rerunViolations (p : Program) : List String :=
  violationsOver (fun s => match s.rerun? with
    | some r => freshFailing r ++ retypeFailingExceptLift r
    | none => []) p

/-- The phases of `phases` before the first of `obligationPhases`: the transforms from a program
    to a program. -/
def programPhases (phases : List PipelinePhase) : List PipelinePhase :=
  phases.takeWhile fun ph => !obligationPhases.contains ph.phase.name

/-- The program-to-program phases run twice, the second run on the output of the first from a
    fresh state, as on a program saved after the first run: each step of the second run declares
    only fresh generated names, keeps a well-typed program well typed with distinct declared
    names (`retypeFailingExceptLift`), and keeps every checkable fact the pipeline tracks. -/
def twiceViolations (p : Program) : List String :=
  tracedPipelines.flatMap fun (mode, phases) =>
    let pre := programPhases phases
    let first := tracePipeline pre p
    match first.length == pre.length, first.getLast?.bind PhaseStep.output? with
    | true, some q =>
      violationsIn [(mode, pre)]
        (fun _ s => freshFailing s ++ retypeFailingExceptLift s ++ factsOutFailing s) q
    | _, _ => []

-- ── Call elimination ──────────────────────────────────────────────────────

/-- The number of non-free preconditions of the procedure of `p` named `n`, which call
    elimination asserts at each call of it. -/
def assertedPreconditions (p : Program) (n : String) : Nat :=
  ((findProc p n).map fun q =>
    (q.spec.preconditions.toList.filter fun (_, c) => c.attr != .Free).length).getD 0

/-- The assertion labels of the bodies of `p`'s procedures. -/
def programAssertLabels (p : Program) : List String :=
  p.decls.flatMap fun
    | .proc q _ => stmtsAssertLabels (bodyStmts q.body)
    | _ => []

/-- The labels of each procedure of `p`, with the procedure's name: its contract clauses, and the
    blocks, assertions and assumptions of its body. -/
def procLabels (p : Program) : List (String × List String) :=
  p.decls.filterMap fun
    | .proc q _ => some (CoreIdent.toPretty q.header.name,
        q.spec.preconditions.keys ++ q.spec.postconditions.keys ++ allLabels (bodyStmts q.body))
    | _ => none

/-- The contract of call elimination beyond what its correctness theorem covers. It adds exactly
    one assertion per non-free precondition of the callee at each call, and the labels it adds to
    a procedure are distinct and are labels of no procedure of its input. -/
def callElimFailing (s : PhaseStep) : List String :=
  match s.output? with
  | none => []
  | some out =>
    let calls := s.input.decls.flatMap fun
      | .proc q _ => (Core.Statements.callSites (bodyStmts q.body)).map (·.procName)
      | _ => []
    let expected := (calls.map (assertedPreconditions s.input)).sum
    let before := (programAssertLabels s.input).length
    let after := (programAssertLabels out).length
    let taken := Std.HashSet.ofList ((procLabels s.input).flatMap (·.2))
    let countMsg :=
      if after == before + expected then []
      else [s!"has {after} assertions after {before}, for {expected} asserted preconditions"]
    let labelMsgs := (procLabels out).filterMap fun (n, ls) =>
      let fresh := listMinus ls (((procLabels s.input).lookup n).getD [])
      if !nodup fresh then some s!"{n}: adds a label twice: {fresh}"
      else match fresh.find? taken.contains with
        | some l => some s!"{n}: adds the label {l} of its input"
        | none => none
    countMsg ++ labelMsgs

/-- The name `callElim` runs under in the default order. -/
def callElimPhaseName : String := Core.callElimPipelinePhase.phase.name

/-- `callElimFailing` at the call elimination step of every traced run of `p`. -/
def callElimViolations (p : Program) : List String :=
  violationsOver (fun s => if s.phase.phase.name == callElimPhaseName then callElimFailing s
    else []) p

end StrataGenerators.PipelineTrace
