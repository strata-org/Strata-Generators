import StrataGenerators.TestScaffold
import StrataGenerators.Properties.AdtLawsSmt

/-!
# Verification options do not change verdicts

`Core.verify` takes options that choose how obligations are produced and discharged: the VC
generator (`wp`, `symbolic`, `symexec`, `usp`, `uwp`), the incremental back end, parallel workers,
the array theory and the solver. None of them changes what is true, so an assertion one run
proves another run must not refute, and an assertion the base run refutes must still get an
obligation. Axiom pruning drops axioms, so a pruned run may fail to prove what the full run
proves, but what it proves stays proved.

`agreementAction` compares the base run with a list of runs (`VariantRun`), by default one for
each option set.

Key definitions: `labelVerdicts`, `optionVariants`, `verdictDisagreements`, `VariantRun`,
`agreementAction`.
-/

namespace StrataGenerators.VerifierAgreement

open Core

/-- The options every run starts from: quiet, with a short solver timeout, the `wp` VC generator
    and the default solver (`cvc5`). -/
def baseOptions : VerifyOptions := { VerifyOptions.quiet with solverTimeout := 3 }

/-- The verdict a run gives an assertion label, over all of its obligations. -/
inductive LabelVerdict where
  /-- Every obligation of the label is proved. -/
  | proved
  /-- The solver found a model falsifying some obligation of the label. -/
  | refuted
  /-- Neither: an obligation is unknown, timed out or could not be encoded. -/
  | open
  deriving DecidableEq, Repr

/-- Whether the solver found a model falsifying the obligation of `r`. -/
def isRefuted (r : VCResult) : Bool :=
  match r.outcome with
  | .ok o => (o.validityProperty matches .sat _)
  | .error _ => false

/-- The verdict of each assertion label of `rs`. -/
def labelVerdicts (rs : Array VCResult) : List (String × LabelVerdict) :=
  let labels := (rs.toList.map (·.obligation.label)).eraseDups
  labels.map fun l =>
    let mine := rs.toList.filter (·.obligation.label == l)
    if mine.any isRefuted then (l, .refuted)
    else if mine.all VCResult.isSuccess then (l, .proved)
    else (l, .open)

/-- The option sets compared with `baseOptions`, each with a label and whether a proof under it
    must be a proof under the base (`true`), or the verdicts must agree both ways (`false`). -/
def optionVariants : List (String × VerifyOptions × Bool) :=
  [ ("vcgen symbolic", { baseOptions with vcgen := .symbolic }, false),
    ("vcgen symexec", { baseOptions with vcgen := .symexec .default }, false),
    ("incremental", { baseOptions with incremental := true }, false),
    ("two workers", { baseOptions with parallelWorkers := 2 }, false),
    ("array theory", { baseOptions with useArrayTheory := true }, false),
    ("vcgen usp", { baseOptions with vcgen := .usp }, false),
    ("vcgen uwp", { baseOptions with vcgen := .uwp }, false),
    ("solver z3", { baseOptions with solver := "z3" }, false),
    ("pruning directed", { baseOptions with removeIrrelevantAxioms := .Directed }, true),
    ("pruning precise", { baseOptions with removeIrrelevantAxioms := .Precise }, true) ]

/-- The labels whose verdicts under the base and under a variant contradict: one proves what the
    other refutes, or the variant has no obligation for a label the base refutes; with `oneWay`,
    only a proof under the variant of what the base refutes, or a refuted label it drops. -/
def verdictDisagreements (base other : List (String × LabelVerdict)) (oneWay : Bool) :
    List String :=
  base.filterMap fun (l, v) =>
    match v, other.lookup l with
    | .refuted, some .proved => some s!"{l}: refuted, proved by the variant"
    | .refuted, none => some s!"{l}: refuted, no obligation under the variant"
    | .proved, some .refuted =>
      if oneWay then none else some s!"{l}: proved, refuted by the variant"
    | _, _ => none

/-- A run compared with the base run. -/
structure VariantRun where
  /-- The label of the run. -/
  name : String
  /-- How the run verifies a program. -/
  run : Program → IO (Except String (Array VCResult))
  /-- The disagreements between the verdicts of the base run and of this run. -/
  disagreements : List (String × LabelVerdict) → List (String × LabelVerdict) → List String
  /-- Whether a run that raises where the base run does not is a disagreement, and is also
      compared as a run with no obligation. -/
  comparedOnError : Bool := false
  /-- A description of the programs the run is meant to change, and a test that recognizes them;
      the report counts the programs that pass the test. -/
  changes : Option (String × (Program → Bool)) := none

/-- A run under each of `optionVariants`, compared by `verdictDisagreements`. -/
def optionRuns : List VariantRun :=
  optionVariants.map fun (name, opts, oneWay) =>
    { name, run := StrataGenerators.AdtLawsSmt.verifyWithOptions opts,
      disagreements := fun base other => verdictDisagreements base other oneWay }

/-- Checks that each run of `variants` agrees with the run under `baseOptions` on `numTrials`
    programs (at most 100) that `draw` makes at sizes up to `maxSize`. Prints the verdict counts
    of the base run; for each run, over the programs the base run verified, how many it raised
    on, how many base labels it compared and how many it is meant to change; up to five distinct
    errors; and up to three disagreeing programs. The denominator is the number of programs the
    base run verified; the property fails when that is zero. -/
def agreementAction (draw : Nat → IO Program) (numTrials maxSize : Nat)
    (variants : List VariantRun := optionRuns) :
    IO (Bool × Nat × Nat × Option String) := do
  let total := min numTrials 100
  let mut compared := 0
  let mut bad := 0
  let mut verdicts : List LabelVerdict := []
  let mut errors : List String := []
  let mut tallies : List (Nat × Nat × Nat) := variants.map fun _ => (0, 0, 0)
  for i in List.range total do
    let p ← draw (i % (maxSize + 1))
    match ← StrataGenerators.AdtLawsSmt.verifyWithOptions baseOptions p with
    | .error e => errors := errors ++ [s!"base: {e.take 100}"]
    | .ok baseRs =>
      compared := compared + 1
      let base := labelVerdicts baseRs
      verdicts := verdicts ++ base.map (·.2)
      let mut found : List String := []
      let mut row : List (Nat × Nat × Nat) := []
      for v in variants do
        let changed := if (v.changes.map (·.2 p)).getD false then 1 else 0
        match ← v.run p with
        | .error e =>
          errors := errors ++ [s!"{v.name}: {e.take 100}"]
          row := row ++ [(1, 0, changed)]
          if v.comparedOnError then
            found := found ++ s!"{v.name}: raised: {e.take 100}" ::
              (v.disagreements base []).map (s!"{v.name}: " ++ ·)
        | .ok rs =>
          let other := labelVerdicts rs
          row := row ++ [(0, (base.filter fun (l, _) => (other.lookup l).isSome).length, changed)]
          found := found ++ (v.disagreements base other).map (s!"{v.name}: " ++ ·)
      tallies := List.zipWith (fun (a, b, c) (d, e, f) => (a + d, b + e, c + f)) tallies row
      if !found.isEmpty then
        bad := bad + 1
        if bad ≤ 3 then IO.println s!"    DISAGREE: {found}\n{p}"
  let count (v : LabelVerdict) := (verdicts.filter (· == v)).length
  IO.println s!"    {compared} of {total} programs verified; base labels: {count .proved} proved, \
    {count .refuted} refuted, {count .open} open; {errors.length} runs raised an error"
  for (v, raised, labels, changed) in variants.zip tallies do
    let what := (v.changes.map fun (d, _) => s!"; {changed} programs {d}").getD ""
    IO.println s!"      {v.name}: raised on {raised} programs, compared {labels} labels{what}"
  for e in errors.eraseDups.take 5 do IO.println s!"      error: {e}"
  if compared == 0 then pure (false, 0, 0, some "no program was verified")
  else if bad == 0 then pure (true, compared, compared, none)
  else pure (false, compared - bad, compared, some s!"{bad} of {compared} programs disagree")

/-- A program of generated procedures at size `n`. -/
def drawProcs (n : Nat) : IO Program := do
  let gp ← Plausible.Gen.run (Plausible.Arbitrary.arbitrary (α := GenProcs)) n
  return StrataGenerators.Procedure.TestSupport.mkProgram gp.procs

/-- A generated whole program at size `n`. -/
def drawProgram (n : Nat) : IO Program := do
  return (← Plausible.Gen.run (Plausible.Arbitrary.arbitrary (α := GenProgram)) n).prog

end StrataGenerators.VerifierAgreement
