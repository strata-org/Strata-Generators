import StrataGenerators.Test
import StrataGenerators.TycheViz

/-!
# Properties of the `changed` flag of a pipeline phase

Several phases set `changed := true` without testing whether the program changed;
`knownDefectivePhases` lists them. The `proc:` suite checks `FilterProcedures` and
`PrecondElim` one at a time. The properties here state the contract *uniformly over a list of
phases*, so they also cover a phase that someone adds later.
-/

open Lambda Core Imperative
open StrataGenerators.Test
open StrataGenerators.PhaseChangedFlag

/-- The two witnesses for a phase that changes nothing. Each witness gives a phase and a
    program that the phase cannot change. The verdict is therefore a closed `Bool`, and a
    random sample would hide which case the witness covers. The `RemoveIrrelevantAxioms` witness
    pins a site that sets the flag without a test; `FilterProcedures` computes its flag. -/
@[strata_properties]
def phaseNoOpWitnesses : List TestDecl :=
  [ ("phase: RemoveIrrelevantAxioms changed flag is faithful on a no-op",
     irrelevantAxiomsNoOp,
     some "`RemoveIrrelevantAxioms` sets `changed := true` without a test, so a no-op run \
       reports a change"),
    ("phase: FilterProcedures changed flag is faithful on a no-op",
     filterNoOp, none) ].map fun (name, witness, reason?) =>
      let d := (TestDecl.witness name witness.check).withEnumeratedPanel
        [({ witness } : PhaseNoOpResult)]
      match reason? with
      | some r => knownFailure r d
      | none => d

/-- The uniform sweep over each phase of `corePipelinePhases` and over
    `RemoveIrrelevantAxioms`. The property finds a *new* phase that sets the flag without a
    test. Its panel names the phases whose flag was wrong on each sample, so a new label in
    the panel is the signal. -/
@[strata_property]
def phaseAllChangedFlag : TestDecl :=
  let name := "phase: every pipeline phase has a faithful changed flag"
  knownFailure "the sweep includes the phases that set `changed := true` without a test \
    (e.g. `RemoveIrrelevantAxioms`), so it fails on the empty program" <|
  (TestDecl.property name
    (fun (gp : GenProcs) => checkAllPhasesChangedFlag gp.procs)).withPanel
    (genPhaseSweepProp name (checkAllPhasesChangedFlag ·) allCorePhases)

/-- Each phase *except* the known sites that set `changed := true` without a test. The
    property guards the phases that really compute the flag. -/
@[strata_property]
def phaseHonestChangedFlag : TestDecl :=
  let name := "phase: non-hardcoded pipeline phases have a faithful changed flag"
  (TestDecl.property name
    (fun (gp : GenProcs) => checkHonestPhasesChangedFlag gp.procs)).withPanel
    (genPhaseSweepProp name (checkHonestPhasesChangedFlag ·) honestPhases)

/-- The one-sided claim for the phases that set `changed := true` without a test: when such a
    phase reports no change, it changed nothing. -/
@[strata_property]
def phaseDefectiveNeverDeniesChange : TestDecl :=
  TestDecl.property "phase: a phase with a known defective flag never denies a change"
    (fun (gp : GenProcs) => checkDefectivePhasesNoFalseDenial gp.procs)
