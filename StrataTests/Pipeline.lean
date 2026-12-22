import StrataGenerators.Test
import StrataGenerators.Properties.PipelineTrace
import StrataGenerators.Properties.ExprRewriters
import StrataGenerators.Properties.InterpEquivalence
import StrataGenerators.Properties.VerifierAgreement
import StrataGenerators.Properties.PhaseOrders
import StrataGenerators.Properties.AlphaRenaming

/-!
# Properties of the verification pipeline

Most properties run a generated program through `corePipelinePhases` under the VC generation modes
`symbolic`, `wp` and `symexec`, keeping every intermediate program, and check a claim at each
phase: the phase fact contracts, type checking and distinct names, fresh generated names, the
contract of call elimination, and concrete runs before and after a phase. A failure names the
mode and the phase where the claim broke. Edited phase orders get the fact, typing,
distinct-name, fresh-name and no-diagnostic claims, and their repair is checked
(`PhaseOrders`). Tracing pipelines is slow, so the tracing properties run at most 300 trials
each (`maxTrials`).

Other properties check the expression rewriters of the pipeline on closed expressions, and, under
`--smt`, that verification options, edited phase orders and renamed locals flip no verdict
(`agreementAction`).
-/

open Lambda Core
open StrataGenerators.Test
open StrataGenerators.PipelineTrace
open StrataGenerators.TuningProfiles
open StrataGenerators.Procedure.TestSupport (mkProgram)

/-- The contracts of the phases: each checkable fact the pipeline says holds after a phase holds
    on its output, and each checkable fact a phase requires holds on its input. -/
@[strata_properties (maxTrials := 300)]
def pipelineFactContracts : List TestDecl :=
  family GenProgram
    [ ("pipeline: every tracked fact with a check holds after each phase",
       fun gp => factViolations gp.prog = []),
      ("pipeline: every required fact with a check holds on the phase input",
       fun gp => requiresViolations gp.prog = []) ]

/-- A phase keeps a well-typed program well typed and its declared names distinct; `lambdaLift`
    is held to the second claim only, and has a property of its own for the first. -/
@[strata_property (maxTrials := 300)]
def pipelineRetype : TestDecl :=
  .property "pipeline: each phase output type-checks and declares distinct names"
    fun (gp : GenProgram) => retypeViolations gp.prog = []

/-- `lambdaLift` keeps a well-typed program well typed: a known failure for its documented reason,
    and an ordinary property for any other reason. -/
@[strata_properties (maxTrials := 300)]
def pipelineRetypeLambdaLift : List TestDecl :=
  [ knownFailure "`lambdaLift` lifts `fun x : real => 1` to a function whose attached axiom \
      mentions the function itself, and the type checker rejects that use (\"Cannot infer the \
      type of this operation\")" <|
      .property "pipeline: lambdaLift output type-checks"
        fun (gp : GenProgram) => liftRetypeViolations true gp.prog = [],
    .property "pipeline: lambdaLift output fails to type-check only for its known reason"
      fun (gp : GenProgram) => liftRetypeViolations false gp.prog = [] ]

/-- `stringsToSmt` on `distinct [l]: [f, g]`: a known failure for values of a function type from a
    non-SMT string, which the retype property leaves out (`stringsToSmtKeepsSourceTerm`), and
    a control at `u8String`, whose values the phase translates. The known failure holds when the
    checker no longer rejects the output for the mismatch it is known by, so a change in how it
    fails is reported too. -/
@[strata_properties]
def pipelineDistinctOfFunctions : List TestDecl :=
  let errors (ty : LMonoTy) := stringsToSmtOutputErrors (distinctOfFunctionsWitness ty)
  [ knownFailure "`stringsToSmt` retypes `f` and `g` of type `u8String -> int` to `string -> int`, \
      but keeps them at the source type in `distinct [l]: [f, g]`, so its output does not \
      type-check" <|
      TestDecl.witness "pipeline: stringsToSmt keeps a distinct over functions well typed"
        (!(errors (.arrow (LMonoTy.strOf .bytes) .int)).any fun e =>
          e.any (holdsSubstring · "Impossible to unify")),
    TestDecl.witness "pipeline: stringsToSmt keeps a distinct over strings well typed"
      (let es := errors (LMonoTy.strOf .bytes); !es.isEmpty && es.all Option.isNone) ]

/-- `stringsToSmt` on an assertion over `x : cpString` under `forall k : Map keyTy int`: a known
    failure when the keys are `cpString`, which the retype property leaves out
    (`stringsToSmtKeepsSourceTerm`), and a control with `int` keys, whose assertion the phase
    translates. -/
@[strata_properties]
def pipelineKeptCommand : List TestDecl :=
  let errors (ty : LMonoTy) := stringsToSmtOutputErrors (keptCommandWitness ty)
  [ knownFailure "`stringsToSmt` cannot translate a map with `cpString` keys, so it keeps the \
      assertion as it is, reading `x` as `cpString`, while it declares `x` as `string`, so its \
      output does not type-check" <|
      TestDecl.witness "pipeline: stringsToSmt keeps a command it cannot translate well typed"
        (!(errors (LMonoTy.strOf .codePoints)).any fun e =>
          e.any (holdsSubstring · "Impossible to unify")),
    TestDecl.witness "pipeline: stringsToSmt keeps a translated command well typed"
      (let es := errors .int; !es.isEmpty && es.all Option.isNone) ]

/-- How many steps the type-check half of the retype property makes a claim at, by phase, over
    generated programs. A phase after the obligation phases gets few, since its input holds free
    variables. -/
@[strata_diagnostic]
def pipelineRetypeInScope : Diagnostic where
  name := "pipeline: steps at which the output must type-check, by phase:"
  run cfg := do
    let mut counts : List (String × Nat) := []
    for i in List.range (min cfg.numTrials 60) do
      let gp ← Plausible.Gen.run (Plausible.Arbitrary.arbitrary (α := GenProgram))
        (i % (cfg.maxSize + 1))
      for n in retypeInScope gp.prog do
        counts := match counts.lookup n with
          | some c => (counts.filter (·.1 != n)) ++ [(n, c + 1)]
          | none => counts ++ [(n, 1)]
    IO.println s!"  {counts}"

/-- The fact contracts on programs of generated procedures only, whose bodies are deeper than a
    whole program's and hold more loops and calls under the loop- and call-heavy weightings. -/
@[strata_property (tunings := [("default", stmtDefault), ("loop-heavy", stmtLoopHeavy),
    ("call-heavy", procCallHeavy)]) (maxTrials := 300)]
def pipelineFactContractsProcs : TestDecl :=
  .property "pipeline: every tracked fact with a check holds after each phase (procedures)"
    fun (gp : GenProcs) => factViolations (mkProgram gp.procs) = []

/-- The required facts on programs of generated procedures only. -/
@[strata_property (tunings := [("default", stmtDefault), ("loop-heavy", stmtLoopHeavy),
    ("call-heavy", procCallHeavy)]) (maxTrials := 300)]
def pipelineRequiresProcs : TestDecl :=
  .property "pipeline: every required fact with a check holds on the phase input (procedures)"
    fun (gp : GenProcs) => requiresViolations (mkProgram gp.procs) = []

/-- Type checking and distinct names after each phase, on programs of generated procedures only. -/
@[strata_property (tunings := [("default", stmtDefault), ("loop-heavy", stmtLoopHeavy),
    ("call-heavy", procCallHeavy)]) (maxTrials := 300)]
def pipelineRetypeProcs : TestDecl :=
  .property "pipeline: each phase output type-checks and declares distinct names (procedures)"
    fun (gp : GenProcs) => retypeViolations (mkProgram gp.procs) = []

/-- Fresh-name hygiene: a phase declares only generated names its input does not hold, also when
    it runs again on its own output, and the program-to-program phases keep their claims when
    the whole prefix runs again on its own output from a fresh state. -/
@[strata_properties (maxTrials := 300)]
def pipelineFreshNames : List TestDecl :=
  family GenProgram
    [ ("pipeline: each generated name a phase declares is new",
       fun gp => freshViolations gp.prog = []),
      ("pipeline: a phase run on its own output keeps its claims",
       fun gp => rerunViolations gp.prog = []),
      ("pipeline: the program phases run twice keep their claims",
       fun gp => twiceViolations gp.prog = []) ]

/-- The parts of the contract of call elimination its correctness theorem does not cover: one
    assertion per asserted callee precondition at each call, and fresh, distinct labels. -/
@[strata_property (tunings := [("default", stmtDefault), ("call-heavy", procCallHeavy)])
    (maxTrials := 300)]
def pipelineCallElim : TestDecl :=
  .property "pipeline: callElim asserts each callee precondition once with fresh labels"
    fun (gp : GenProcs) => callElimViolations (mkProgram gp.procs) = []

/-- Call elimination on whole programs, whose procedures call procedures with contracts drawn
    over every declaration kind. -/
@[strata_property (maxTrials := 300)]
def pipelineCallElimProgram : TestDecl :=
  .property "pipeline: callElim asserts each callee precondition once with fresh labels (program)"
    fun (gp : GenProgram) => callElimViolations gp.prog = []

open StrataGenerators.ExprRewriters in
/-- The expression rewriters of the pipeline keep the type of a closed well-typed expression and,
    when it evaluates to a constant, that constant. `foldConnectives` rarely meets its shape in a
    generated expression, so a second property wraps each Boolean draw in that shape. -/
@[strata_properties]
def pipelineRewritersKeepValue : List TestDecl :=
  family ClosedTypedExpr
    [ ("pipeline: foldConnectives keeps the type and value of a closed expression",
       fun te => rewriteFailure Core.FoldConnectives.foldConnectives te.expr te.ty = none),
      ("pipeline: foldConnectives keeps the value of a connective with a literal operand",
       fun te => connectiveFailures te.expr te.ty = []),
      ("pipeline: seqTotalize keeps the type and value of a closed expression",
       fun te => rewriteFailure Core.SeqTotalize.totalize te.expr te.ty = none),
      ("pipeline: the simplify fold keeps the type and value of a closed expression",
       fun te => rewriteFailure (Core.Simplify.fold simplifyCtx.foldFactory simplifyCtx.evalFuel)
         te.expr te.ty = none),
      ("pipeline: the equality-simplification fold keeps the type and value of a closed \
          expression",
       fun te => rewriteFailure (Core.EqualitySimplification.foldTerm simplifyCtx.foldFactory {}
         simplifyCtx.evalFuel) te.expr te.ty = none) ]

/-- Phases that keep behavior keep the concrete runs of a procedure: the same outputs after a
    normal end, a failed assertion after a failed one. -/
@[strata_property (maxTrials := 300)]
def pipelineInterpEquivalence : TestDecl :=
  .property "pipeline: behavior-preserving phases keep the concrete runs of a procedure"
    fun (gp : GenProgram) => StrataGenerators.InterpEquivalence.interpViolations gp.prog = []

/-- The same on programs of generated procedures only, whose bodies hold more statements, loops
    and calls. -/
@[strata_property (tunings := [("default", stmtDefault), ("loop-heavy", stmtLoopHeavy),
    ("call-heavy", procCallHeavy)]) (maxTrials := 300)]
def pipelineInterpEquivalenceProcs : TestDecl :=
  .property "pipeline: behavior-preserving phases keep the concrete runs of a procedure \
      (procedures)"
    fun (gp : GenProcs) =>
      StrataGenerators.InterpEquivalence.interpViolations (mkProgram gp.procs) = []

open StrataGenerators.VerifierAgreement in
/-- The `--smt` properties `name` and `name (program)`: on programs of generated procedures and
    on generated whole programs, each run of `variants` agrees with its base (`agreementAction`). -/
def agreementTests (name : String) (variants : List VariantRun := optionRuns) : List TestDecl :=
  [(name, drawProcs), (name ++ " (program)", drawProgram)].map fun (testName, draw) =>
    .action testName (fun cfg => ActionResult.ofTuple <$>
        agreementAction draw cfg.numTrials cfg.maxSize variants)
      (gate := some "smt")

/-- The verification options that choose how obligations are produced and discharged do not
    change a verdict: what one run proves no other run refutes, a refuted assertion keeps an
    obligation, and axiom pruning keeps proofs. -/
@[strata_properties]
def pipelineOptionsAgree : List TestDecl :=
  agreementTests "pipeline: verification options do not change a verdict"

open StrataGenerators.PhaseOrders in
/-- When repair accepts an order one edit from a default order, it gives an order that validates
    exactly and that repair keeps; a witness shows it accepts some such order that is not
    exact. -/
@[strata_properties]
def pipelineRepairedOrders : List TestDecl :=
  [ .witnesses "pipeline: a repaired phase order validates and repairing it again changes nothing"
      editedOrders (·.label) fun o => (repairFailure o.phases).isNone,
    .witness "pipeline: repair accepts an order one edit away that does not validate exactly"
      (editedOrders.any fun o =>
        (validatedExactly? o.phases).isNone && (validatedPhases o.phases).isSome) ]

open StrataGenerators.PhaseOrders in
/-- On a generated program, an order up to three edits from a default order that validates,
    perhaps after repair, keeps the phase claims apart from known defects, and its repair
    validates exactly and is stable (`GenOrderedProgram.violations`). -/
@[strata_property (maxTrials := 300)]
def pipelineEditedOrders : TestDecl :=
  .property "pipeline: a validated phase order a few edits from the default keeps each phase's \
      claims"
    fun (x : GenOrderedProgram) => x.violations = []

open StrataGenerators.PhaseOrders in
/-- Known failures for the defects of validated orders, with controls that the default order
    runs each program; checks that the marker and obligation defect orders validate exactly and
    that a defect is excused only after its cause. -/
@[strata_properties]
def pipelineEditedOrderWitnesses : List TestDecl :=
  let raises (label msg : String) (p : Program) : Bool :=
    ((labeledOrderDiagnostics label p).getD []).any (holdsSubstring · msg)
  let runs (mode : Core.VCGenMode) (p : Program) : Bool :=
    (typeCheckErrorWith Core.Factory p).isNone && defaultDiagnostics mode p = []
  let twice (mode ph : String) := s!"{mode}: insert {ph} before {ph}"
  let symExecAfterObligations := "symexec: insert declObligations before symExec"
  let excusedOnlyAfterCause (label raiser cause : String) (p : Program) : Bool :=
    (labeledOrder? label).any fun o =>
      (orderViolations o p).isEmpty &&
      !(violationsIn [(label, o.phases)] (fun earlier s =>
          if s.phase.phase.name == raiser && (s.result matches .error _) then
            orderStepFailing true (earlier.filter (· != cause)) s
          else []) p).isEmpty
  let exactLabels := symExecAfterObligations ::
    [("symbolic", "loopElim"), ("symbolic", "insertLoopInvariantAsserts"),
     ("symbolic", "callElim"), ("symexec", "cfgLoopElim")].map fun (m, ph) => twice m ph
  TestDecl.witness "pipeline: the orders of the marker and obligation defects validate exactly"
    (exactLabels.all fun l =>
      (editedOrders.find? (·.label == l)).any fun o => (validatedExactly? o.phases).isSome) ::
  TestDecl.witness "pipeline: a known defect is excused only after the phase that causes it"
    (excusedOnlyAfterCause symExecAfterObligations symExecName declObligationsName
        declObligationsWitness &&
      excusedOnlyAfterCause (twice "symbolic" "callElim") callElimPhaseName callElimPhaseName
        callTwiceWitness) ::
  [ knownFailure "`symExec` cannot bind the free `x@1` of the obligation `declObligations` \
      writes for the well-formedness lemma of `f`" <|
      TestDecl.witness "pipeline: symExec after declObligations runs a function precondition"
        (!raises symExecAfterObligations unboundVariableMessage declObligationsWitness),
    TestDecl.witness "pipeline: the symexec order runs a function precondition"
      (runs (.symexec Core.MergeMode.default) declObligationsWitness),
    knownFailure "a second `loopElim` refuses the guard label the first wrote, which has its \
      reserved marker prefix" <|
      TestDecl.witness "pipeline: loopElim runs on its own output"
        (!raises (twice "symbolic" "loopElim") markerLabelMessage loopMarkersWitness),
    knownFailure "a second `insertLoopInvariantAsserts` refuses the labels the first \
      wrote, which have its reserved marker prefix" <|
      TestDecl.witness "pipeline: insertLoopInvariantAsserts runs on its own output"
        (!raises (twice "symbolic" "insertLoopInvariantAsserts") markerLabelMessage
          loopMarkersWitness),
    TestDecl.witness "pipeline: the symbolic order runs a loop with an invariant"
      (runs .symbolic loopMarkersWitness),
    knownFailure "a second `callElim` refuses the havoc label the first wrote, which has its \
      reserved marker prefix" <|
      TestDecl.witness "pipeline: callElim runs on its own output"
        (!raises (twice "symbolic" "callElim") markerLabelMessage callTwiceWitness),
    TestDecl.witness "pipeline: the symbolic order runs a call"
      (runs .symbolic callTwiceWitness),
    knownFailure "a second `cfgLoopElim` refuses the havoc label the first wrote, which has \
      its reserved marker prefix" <|
      TestDecl.witness "pipeline: cfgLoopElim runs on its own output"
        (!raises (twice "symexec" "cfgLoopElim") markerLabelMessage cfgLoopWitness),
    TestDecl.witness "pipeline: the symexec order runs a loop in a control-flow graph"
      (runs (.symexec Core.MergeMode.default) cfgLoopWitness),
    knownFailure "`typeCheck` checks against `Core.Factory`, not the transform state's factory, \
      so it cannot type the copy of `Set.empty` that `monomorphizeFunctions` made" <|
      TestDecl.witness "pipeline: typeCheck after monomorphizeFunctions accepts its copies"
        (!raises "symbolic: insert typeCheck before simplify"
          monoCopyMessage monoCopyWitness),
    TestDecl.witness "pipeline: the symbolic order runs a call of a monomorphized function"
      (runs .symbolic monoCopyWitness) ]

open StrataGenerators.PhaseOrders in
/-- Under `wp` and `symbolic`, dropping a phase from the default order or adding one of
    `optionalRewritePhases`, when the order still validates exactly, flips no verdict on the
    labels both runs check (`editedOrderRuns`). -/
@[strata_properties]
def pipelineEditedOrderVerdicts : List TestDecl :=
  agreementTests "pipeline: dropping a phase or adding a rewriting phase flips no verdict"
    editedOrderRuns

open StrataGenerators.AlphaRenaming in
/-- Under `wp`, `symbolic` and `symexec`, renaming the locals of each procedure to version-like
    names keeps verdicts and obligations and raises only where the original does
    (`renamingRun`); witnesses check one renaming and a mapped-back precondition label. -/
@[strata_properties]
def pipelineRenamedLocals : List TestDecl :=
  TestDecl.witness "pipeline: renaming the local y of P(x) gives x@1"
    (procLocalsAndUses (renameLocals renamingWitness).1 "y" == ([["x@1"]], false)) ::
  TestDecl.witness "pipeline: the label of a precondition check on a renamed local maps back"
    (unrenameLabel [("u", "x@1")] "set_x@1_calls_f_0" == "set_u_calls_f_0" &&
      unrenameLabel [("u", "x@1")] "assert_a" == "assert_a") ::
  agreementTests "pipeline: renaming local variables flips no verdict" renamingRuns
