import StrataGenerators.Properties.PipelineTrace
import Strata.Languages.Core.InterpreterEval

/-!
# Behavior-preserving phases keep the concrete runs of a procedure

Strata's concrete interpreter (`runCoreEval`) runs a procedure body from a store. A phase that
keeps behavior gives a procedure, run from the same store before and after the phase, the
same outcome: a run that ends normally ends normally with the same output values, and a run
that fails an assertion still fails one. A phase that adds checks the interpreter does not make
may also turn a run into one that fails such a check or cannot evaluate it. Runs that get stuck
or need a nondeterministic choice before the phase make no claim.

The procedures run are those without type parameters whose parameters all have a type with a
literal here (`literalOf?`), from two stores: every parameter at its first literal, and
every parameter at its second. Every run enforces its assumptions (`runOpts`).

Key definitions: `runOutcome`, `interpViolations`.
-/

namespace StrataGenerators.InterpEquivalence

open Lambda Core Imperative
open StrataGenerators.PipelineTrace
open StrataGenerators.Procedure.TestSupport (bodyStmts findProc)

/-- The strings of carrier `c` the stores use: the empty string, and the string holding `0`,
    which is an element of every carrier. -/
def strLiteral (c : Strata.Str.Carrier) (k : Nat) : Strata.Str.StrOf c :=
  if h : c.wf (List.replicate k 0) = true then .mk _ h else default

/-- The `k`-th literal (`k` is 0 or 1) of a type the stores here give values to: integers,
    Booleans, reals, bitvectors and strings of every carrier. -/
def literalOf? (k : Nat) (ty : LMonoTy) : Option Expression.Expr :=
  match ty with
  | .int => some (.intConst Core.valueLoc k)
  | .bool => some (.boolConst Core.valueLoc (k == 1))
  | .real => some (.const Core.valueLoc (.rationalConst k))
  | .bitvec n => some (.const Core.valueLoc (.bitvecConst n (BitVec.ofNat n k)))
  | _ =>
    [Strata.Str.Carrier.bytes, .units, .units32, .codePoints, .smt].findSome? fun c =>
      if ty == LMonoTy.strOf c then some (.const Core.valueLoc (.strConst c (strLiteral c k)))
      else none

/-- The parameters of `q`, inputs then outputs. -/
def params (q : Procedure) : List (CoreIdent × LMonoTy) :=
  q.header.inputs.toList ++ q.header.outputs.toList

/-- The store binding every parameter of `q` to its `k`-th literal, if each has one. -/
def storeOf (q : Procedure) (k : Nat) : Option (RStore Expression) := do
  let binds ← (params q).mapM fun (x, ty) => (literalOf? k ty).map (x, ·)
  pure fun y => (binds.find? (·.1 == y)).map (·.2)

/-- How a run ended: normally, with the value of each output, or at a failed assertion. -/
inductive Outcome where
  | normal (outputs : List LConst)
  | assertFailed
  deriving DecidableEq, Repr

/-- The fuel of a run. -/
def runFuel : Nat := 2000

/-- The options of every run here: it halts at the first false assertion, and an `assume` it
    cannot show true stops it, so that each run lies on a path the program allows. -/
def runOpts : EvalOpts := { EvalOpts.legacy runFuel with assumePolicy := .enforce }

/-- The outcome of running the body of `q` under the procedures of `p` and the factory `F`, from
    the store with every parameter at its `k`-th literal. `none` when `q` has type parameters or a
    parameter without a literal, or when the run does not end normally or at a failed assertion:
    it gets stuck, needs a nondeterministic choice, is stopped by an `assume`, or ends with an
    output that is not a constant. -/
def runOutcome (p : Program) (F : Lambda.Factory CoreLParams) (q : Procedure) (k : Nat) :
    Option Outcome := do
  if !q.header.typeArgs.isEmpty then none
  let σ ← storeOf q k
  match runCoreEvalWith (findProc p) runOpts runFuel
      (.stmts (bodyStmts q.body) (IEnv.ofStore σ F)) with
  | (.ok cfg, _) =>
    let st := cfg.getEnv.store.get
    let outs ← q.header.outputs.keys.mapM fun x => match st x with
      | some (.const _ c) => some c
      | _ => none
    pure (.normal outs)
  | (.error (.assertFailed _), _) => pure .assertFailed
  | _ => none

/-- The factory a program's procedures run under: `F` with the functions `p` declares and the
    functions its datatypes generate (`Simplify.programFactory`). -/
def runFactory (F : Lambda.Factory CoreLParams) (p : Program) : Lambda.Factory CoreLParams :=
  match Transform.runWith p Core.Simplify.programFactory
      { Transform.CoreTransformState.emp with factory := F } with
  | (.ok G, _) => G
  | (.error _, _) => F

/-- The phases of the default order that keep the behavior of a deterministic body: they
    rewrite expressions to equal ones, or remove or add declarations a body does not run. -/
def behaviorPreservingPhases : List String :=
  [Core.eraseAscriptionsPipelinePhase.phase.name, Core.termCheckPipelinePhase.phase.name,
   Core.seqTotalizePipelinePhase.phase.name, Core.monomorphizeFunctionsPipelinePhase.phase.name,
   Core.simplifyPhase.phase.name]

/-- The phases that also assert checks the interpreter does not make: the loop invariants
    (`insertLoopInvariantAsserts`) and the preconditions of the functions a body calls
    (`precondElim`). A run they change may fail one of those checks or not evaluate it. -/
def checkAddingPhases : List String :=
  [Core.precondElimPipelinePhase.phase.name,
   Core.insertLoopInvariantAssertsPipelinePhase.phase.name]

/-- The procedures of a step's input whose run from one of the two stores changes outcome after
    the phase, with the two outcomes. A run that ends in the input and not in the output is a
    change; after a phase of `checkAddingPhases` only a normal end with other outputs is, since
    an added check may fail or may not evaluate. -/
def interpFailing (s : PhaseStep) : List String :=
  let name := s.phase.phase.name
  let addsChecks := checkAddingPhases.contains name
  if !behaviorPreservingPhases.contains name && !addsChecks then [] else
  match s.output? with
  | none => []
  | some out =>
    let Fin := runFactory s.stateIn.factory s.input
    let Fout := runFactory s.stateOut.factory out
    s.input.decls.flatMap fun
      | .proc q _ =>
        let n := CoreIdent.toPretty q.header.name
        [0, 1].filterMap fun k =>
          match runOutcome s.input Fin q k with
          | none => none
          | some before =>
            let after := (findProc out n).bind (runOutcome out Fout · k)
            let mayDiffer := addsChecks && !(after matches some (Outcome.normal _))
            if after == some before || mayDiffer then none
            else some s!"{n} from store {k}: {repr before} before, {repr after} after"
      | _ => []

/-- The behavior changes `interpFailing` finds over every traced run of `p`. -/
def interpViolations (p : Program) : List String := violationsOver interpFailing p

end StrataGenerators.InterpEquivalence
