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

`agreementAction` compares each of a list of runs (`VariantRun`) with its base, by default the
run under `baseOptions`; the default list has a run for each option set.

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

/-- The verdicts of `base` on the labels that `other` also has. -/
def sharedLabels (base other : List (String × LabelVerdict)) : List (String × LabelVerdict) :=
  base.filter fun (l, _) => (other.lookup l).isSome

/-- A run compared with another run on the same program, its base. -/
structure VariantRun where
  /-- The label of the run. -/
  name : String
  /-- How the run verifies a program. -/
  run : Program → IO (Except String (Array VCResult))
  /-- How the base verifies a program; the run under `baseOptions` when `none`. -/
  base : Option (Program → IO (Except String (Array VCResult))) := none
  /-- The disagreements between the verdicts of the base and of this run. -/
  disagreements : List (String × LabelVerdict) → List (String × LabelVerdict) → List String
  /-- Whether a run that raises where its base does not is a disagreement, and is also compared
      as a run with no obligation. -/
  comparedOnError : Bool := false
  /-- A description of the programs the run is meant to change, and a test that recognizes them;
      the report counts the programs that pass the test. -/
  changes : Option (String × (Program → Bool)) := none

/-- A run under each of `optionVariants`, compared by `verdictDisagreements`. -/
def optionRuns : List VariantRun :=
  optionVariants.map fun (name, opts, oneWay) =>
    { name, run := StrataGenerators.AdtLawsSmt.verifyWithOptions opts,
      disagreements := fun base other => verdictDisagreements base other oneWay }

/-- Checks that each run of `variants` agrees with its base on `numTrials` programs (at most 100)
    that `draw` makes at sizes up to `maxSize`, on which the run under `baseOptions` does not
    raise. A run is compared on a program only when its own base verifies it. Prints the verdict
    counts of the run under `baseOptions`; for each run, how many programs it raised on, how many
    its base raised on when it has its own base, how many labels of its base it compared and how
    many of the programs its base verified it is meant to change; up to five distinct errors; and
    up to three disagreeing programs. The denominator is the number of programs the run under
    `baseOptions` verified. The property fails when that is zero, when the base of some run
    raised on every one of those programs, or when a run disagrees with its base. -/
def agreementAction (draw : Nat → IO Program) (numTrials maxSize : Nat)
    (variants : List VariantRun := optionRuns) :
    IO (Bool × Nat × Nat × Option String) := do
  let total := min numTrials 100
  let mut compared := 0
  let mut bad := 0
  let mut verdicts : List LabelVerdict := []
  let mut errors : List String := []
  let mut tallies : List (Nat × Nat × Nat × Nat) := variants.map fun _ => (0, 0, 0, 0)
  for i in List.range total do
    let p ← draw (i % (maxSize + 1))
    match ← StrataGenerators.AdtLawsSmt.verifyWithOptions baseOptions p with
    | .error e => errors := errors ++ [s!"base: {e.take 100}"]
    | .ok baseRs =>
      compared := compared + 1
      let base := labelVerdicts baseRs
      verdicts := verdicts ++ base.map (·.2)
      let mut found : List String := []
      let mut row : List (Nat × Nat × Nat × Nat) := []
      for v in variants do
        let vBase ← match v.base with
          | none => pure (.ok base)
          | some b => (·.map labelVerdicts) <$> b p
        match vBase with
        | .error e =>
          errors := errors ++ [s!"{v.name}, base: {e.take 100}"]
          row := row ++ [(0, 0, 0, 1)]
        | .ok vBase =>
          let changed := if (v.changes.map (·.2 p)).getD false then 1 else 0
          match ← v.run p with
          | .error e =>
            errors := errors ++ [s!"{v.name}: {e.take 100}"]
            row := row ++ [(1, 0, changed, 0)]
            if v.comparedOnError then
              found := found ++ s!"{v.name}: raised: {e.take 100}" ::
                (v.disagreements vBase []).map (s!"{v.name}: " ++ ·)
          | .ok rs =>
            let other := labelVerdicts rs
            row := row ++ [(0, (sharedLabels vBase other).length, changed, 0)]
            found := found ++ (v.disagreements vBase other).map (s!"{v.name}: " ++ ·)
      tallies := List.zipWith (fun (a, b, c, d) (e, f, g, h) => (a + e, b + f, c + g, d + h))
        tallies row
      if !found.isEmpty then
        bad := bad + 1
        if bad ≤ 3 then IO.println s!"    DISAGREE: {found}\n{p}"
  let count (v : LabelVerdict) := (verdicts.filter (· == v)).length
  IO.println s!"    {compared} of {total} programs verified; base labels: {count .proved} proved, \
    {count .refuted} refuted, {count .open} open; {errors.length} runs raised an error"
  for (v, raised, labels, changed, baseRaised) in variants.zip tallies do
    let what := (v.changes.map fun (d, _) => s!"; {changed} programs {d}").getD ""
    let ownBase := if v.base.isSome then s!", its base raised on {baseRaised}" else ""
    IO.println s!"      {v.name}: raised on {raised} programs{ownBase}, compared {labels} \
      labels{what}"
  for e in errors.eraseDups.take 5 do IO.println s!"      error: {e}"
  let starved := (variants.zip tallies).filterMap fun (v, _, _, _, baseRaised) =>
    if baseRaised == compared then some s!"{v.name}: its base raised on every program" else none
  if compared == 0 then pure (false, 0, 0, some "no program was verified")
  else if !starved.isEmpty then pure (false, 0, compared, some ("; ".intercalate starved))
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
