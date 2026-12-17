import Plausible
import Basalt.Tuning.Basic
import Basalt.IO
import StrataGenerators.Tyche

/-!
# The vocabulary for a property test

This module holds the types that the author of a property uses, and the runner that runs one
property. Nothing here depends on a harness. No declaration knows about LSpec, about the
output file of Tyche, or about the command line.

## The one idea

A property *carries* its generator as data. A `PropertyRunner α` holds the `Plausible.Gen`,
the renderer, the shrinker and the Tyche breakdown for the input type. `Body.sampled` then
packs the input type away as an existential. One heterogeneous `List TestDecl` can therefore
hold every property in the suite, and a driver is a fold over that list that never mentions
an input type.

A `PropertyRunner` holds exactly the data of the `SampleableExt` class of Plausible.
Therefore `TestDecl.run` gives it back to the runner of Plausible, `Testable.checkIO`, as an
explicit instance. The schedule of the trials, the reduction of a counterexample and the
count for `gaveUp` are all the work of Plausible. This module adds no logic for sampling.
-/

open Plausible

namespace StrataGenerators.Test

/-- The number of trials for each property that a run uses by default. -/
def defaultNumTrials : Nat := 1000

/-- The maximum size of a generator that a run uses by default.

    A generator reads this number as its own bound, which is the depth of a term, a level of the
    nesting or a number of the declarations. Therefore the number is small. Each generator of
    `TestScaffold` receives it unchanged. -/
def defaultMaxSize : Nat := 5

/-- The settings for a run. The driver reads them from the command line one time, and it
    gives them to each property. `gates` holds the tags that the run enables, and the flag
    `--smt` adds the tag `"smt"`. If the `TestDecl.gate` field of a property is not in this
    list, the driver reports the property as skipped and does not run it. -/
structure RunConfig where
  numTrials : Nat := defaultNumTrials
  maxSize   : Nat := defaultMaxSize
  gates     : List String := []
  /-- The seed for each property (`--seed=N`), or `none` for a seed from the operating
      system. A property with a seed of its own ignores this field.

      1 seed serves all properties, as `hspec` and `tasty-quickcheck` also do. Two
      properties of 1 input type then get the same inputs, so a run with a seed covers
      less than a run without one. Use a seed to get a failure again, not to gate a merge.

      A `Body.action` reads this field as its own seed, because the action must give the
      seed to its own generators. -/
  seed      : Option Nat := none
  deriving Inhabited

/-- A seed set at the declaration, together with the trial count and the maximum size of the
    run that found it.

    The seed alone does not fix the inputs. Plausible gives trial `n` the size
    `(numTrials - n - 1) * maxSize / numTrials`, so a change to either number changes the
    inputs of each trial. A pin therefore holds all 3 numbers, and a property with a pin runs
    at its own trial count and maximum size, whatever the command line gives. The default
    values are the default values of a run. -/
structure SeedPin where
  seed      : Nat
  numTrials : Nat := defaultNumTrials
  maxSize   : Nat := defaultMaxSize
  deriving Inhabited, Repr, BEq

/-- The Plausible configuration for a `RunConfig`, at its seed if it has one.

    With `randomSeed`, `Testable.checkIO` runs the trials from `mkStdGen seed` and not from
    the process-wide `IO.stdGenRef`. A property with a seed thus takes nothing from the
    global generator, and it cannot change the inputs of another property. -/
def RunConfig.toConfiguration (cfg : RunConfig) : Configuration :=
  { numInst := cfg.numTrials, maxSize := cfg.maxSize, randomSeed := cfg.seed }

/-- The report of a property that drives itself with `IO`. It gives the verdict, the number
    of its own samples that passed, the number of samples that it drew, and a message.

    The shape agrees with the tuple of `LSpec.TestSeq.individualIO`, so such a property joins
    the registry without a change. A round trip from `format` to `parse` that shrinks and
    prints its own reproducers is one example. A check for SMT agreement that starts a
    subprocess for each term is another. -/
structure ActionResult where
  passed  : Bool
  samples : Nat
  total   : Nat
  message : Option String := none

/-- Builds an `ActionResult` from the tuple `(success, samples, total, message)` that a check
    which drives itself returns. -/
def ActionResult.ofTuple : Bool × Nat × Nat × Option String → ActionResult
  | (passed, samples, total, message) => { passed, samples, total, message }

/-- The Tyche axes of an input type. The class breaks a generated value into named facets, so
    a panel can separate a *vacuous* draw from a live one.

    This is a fourth class next to `Arbitrary`, `Repr` and `Shrinkable` of Plausible, and for
    the same reason. An axis such as `num_decls`, `decl_kinds` or `program_size` is a fact
    about the *type* and not about one claim, so each property over that type wants the same
    axes. One instance therefore gives a Tyche panel to a property that someone writes later.

    The catch-all instance gives no axis. A type needs its own instance only when it has
    something to plot. -/
class TycheFeatures (α : Type) where
  features : α → List (String × Tyche.Feature)

instance (priority := low) : TycheFeatures α := ⟨fun _ => []⟩

/-- An input type whose generator reads its branch weights from a `Tuning`. This is the fourth thing
    a property might say about its input, after the generator, the printer and the shrinker.

    A `Tuning` is a *runtime* value: an array of weight schedules that address the `frequency` sites of
    the underlying Strata generator. It cannot arrive through `Arbitrary`, because `arbitrary : Gen α`
    has nowhere to put one. Hence a second class, and hence `TestDecl.tuned` rather than an optional
    argument on `TestDecl.property`. A type with no instance here cannot be tuned, and a request to
    tune it is a missing-instance error at the property rather than a tuning that is ignored.

    Every instance satisfies `genWith defaults = Arbitrary.arbitrary`, and one `example` per instance
    in `StrataGenerators.Test.Generators` pins that. A tuned property therefore differs from its
    untuned form only in the weights, and the "default" row of `underTunings` is exactly the property
    that `TestDecl.property` would register.

    Tuning is θ-invariant at `SPMF`, so a tuning changes only the *distribution*. No `θ` can
    make a well-typed shape unreachable, so a tuned property tests the same claim over the same
    language. -/
class TunableGen (α : Type) where
  /-- The type's generator with the weights of the underlying Strata generator read from `θ`. -/
  genWith : Tuning → Gen α
  /-- The sites that `θ` addresses. `TestDecl.withTuning` checks a hand-built tuning against them, so
      a tuning of the wrong length is rejected rather than read against the wrong branches. -/
  sites : Array Site

/-- How many branch weights a type's tuning is expected to carry. -/
def TunableGen.arity (α : Type) [TunableGen α] : Nat :=
  (TunableGen.sites α).foldl (fun n s => n + s.arity) 0

/-- What a `TunableGen` instance contributes to a registration: how to rebuild the generator from a
    `Tuning`, and how many branch weights that `Tuning` must carry.

    The arity travels with the retuning because `TestDecl.withTuning` is the only place where a `θ`
    and a property meet, and `α` is gone by then. `TunableGen.arity α` is therefore no longer
    available to check against. Without the arity here, a `Tuning` built for a *different* generator
    would be accepted and misread, because `Tuning.weight` answers a missing index with the default
    `(1, 0)`. -/
structure Retuning (α : Type) where
  genWith : Tuning → Gen α
  arity   : Nat

/-- `TunableGen` as *data*, present for every type. It is `some` when the type has a `TunableGen`
    instance, and `none` when it does not.

    This is the `TycheFeatures` pattern, a class with a low-priority catch-all, and it is here for the
    same reason. `TestDecl.property` must record the retuning *where `α` is still known*, because
    `Body.sampled` then packs `α` away existentially and nothing downstream can recover it.
    `@[strata_property (tuning := θ)]` applies whatever the property recorded. A type with no
    `TunableGen` instance records `none`, and a request to tune it then fails loudly rather than does
    nothing. -/
class MaybeTunable (α : Type) where
  retune? : Option (Retuning α)

instance (priority := low) : MaybeTunable α := ⟨none⟩

instance [TunableGen α] : MaybeTunable α :=
  ⟨some ⟨TunableGen.genWith, TunableGen.arity α⟩⟩

/-- The generator, the printer and the shrinker for one input type, as data. These are the
    parts of a run that are not the check.

    This structure is the first-class form of the `Arbitrary`, `Repr`, `Shrinkable` and
    `TycheFeatures` instances. A property does not name it in the usual case, because
    `TestDecl.property` builds it from the instances in the same way as Plausible. It is data
    for two reasons: `Body.sampled` makes the input type *existential*, and a property can
    need something other than the default of its type.

    The name comes from the "property runner" of Keles et al., *Programmable Property-Based
    Testing* (ICFP 2026). The figures of that paper divide a runner into these same parts: a
    generator, a shrinker and a printer that feed the check. The *runner* of the paper is the
    loop over those parts that generates, checks, shrinks and prints, and `runSampled` is that
    loop. -/
structure PropertyRunner (α : Type) where
  gen      : Gen α
  render   : α → String
  /-- The reductions of one step, with the smallest first. The default is an empty list. A
      property that keeps the default loses only the quality of its counterexamples. -/
  shrink   : α → List α := fun _ => []
  /-- The Tyche axes for an input value. -/
  features : α → List (String × Tyche.Feature) := fun _ => []

/-- The `PropertyRunner` that the instances of Plausible give. `TestDecl.property` uses this
    function, so the phrase "the generator for `α`" means the same thing here as it means to
    `#test` and to `Plausible.Testable.check`. -/
def PropertyRunner.ofInstances (α : Type)
    [Arbitrary α] [Repr α] [Shrinkable α] [TycheFeatures α] : PropertyRunner α :=
  { gen      := Arbitrary.arbitrary
    render   := fun x => toString (repr x)
    shrink   := Shrinkable.shrink
    features := TycheFeatures.features }

/-- Adds axes to the Tyche breakdown of a runner. A property uses this when its panel needs an
    axis that the input type does not give. -/
def PropertyRunner.withFeatures (runner : PropertyRunner α)
    (features : α → List (String × Tyche.Feature)) : PropertyRunner α :=
  { runner with features := fun x => runner.features x ++ features x }

/-- Replaces the renderer of a runner. A property uses this when its counterexample needs a
    diagnostic view and not the default output of the input type. -/
def PropertyRunner.withRender (spec : PropertyRunner α) (render : α → String) : PropertyRunner α :=
  { spec with render }

/-- How a property gets its verdict. The type `α` of the sampled shapes is existential, so
    properties over different input types share one registry. -/
inductive Body where
  /-- Draws `numTrials` inputs from `runner`, scores each input with `check`, and reduces the
      first counterexample. Almost every property has this shape.

      `check` returns a `Prop`. Two instances travel with it, because a different consumer
      needs each one and neither instance is available later:

      * Plausible runs `inst`. The registration site must capture it, because that site is
        the only place that knows the shape of `check x`. The shape selects the
        `PrintableProp` instance that makes a counterexample readable. A `Testable` instance
        that a later step builds from `dec` falls back to the catch-all and reports
        `issue: ⋯ does not hold`.
      * The Tyche panel and the shrinker need `dec`, because both must *decide* each
        candidate and not only test it.

      `retune?` is a third passenger of the same kind. It says how to rebuild `runner.gen`
      from a `Tuning`, when the input type has a `TunableGen` instance. The registration site
      must capture it too, because that site is the last place that knows `α`.
      `@[strata_property (tuning := θ)]` applies it afterwards, when `α` is gone. -/
  | sampled {α : Type} (runner : PropertyRunner α) (check : α → Prop)
      (dec : DecidablePred check) (inst : ∀ x, Testable (check x))
      (retune? : Option (Retuning α))
  /-- One witness that the author builds. The verdict is a closed `Bool` and there is no
      sampling. Use it for a claim whose best statement is one program or one operator, such
      as a phase that changes nothing, or one bitvector width. A random sample would hide
      which case the claim covers. -/
  | witness (verdict : Bool)
  /-- A *fixed and finite* input space, scored one element at a time. The property is the
      conjunction over the elements. The Tyche panel lists the space one time, and it does
      not sample the space with replacement. -/
  | witnesses {α : Type} (cases : List α) (render : α → String) (check : α → Bool)
      (features : α → List (String × Tyche.Feature) := fun _ => [])
  /-- An `IO` action that drives itself. It samples, shrinks and prints on its own, and it
      reports only a verdict. Use it when the oracle is a subprocess, or when the diagnostics
      must come between the draws. -/
  | action (run : RunConfig → IO ActionResult)

/-- What a property claims about its own verdict.

    Almost every property claims to hold. That claim is `mustHold`, and it is the default.
    Use `knownFailure` for a property that states a *real defect in the code under test*. The
    claim is right and the implementation is wrong. The property therefore stays in the suite
    as the net around the future fix, and it does not block a merge for a defect that someone
    already reported.

    `reason` is prose, and it is the place for the upstream report. It takes the place of the
    counterexample on the report line, so it is the only explanation that a reader gets. Name
    the defect in it.

    `knownFailure` is *not* a way to quiet a property that is only noisy. The run fails as
    soon as someone fixes the defect, so the mark cannot hide a change that breaks a property
    that holds today. The mark is also wrong for a property that a draw falsifies only
    sometimes. Such a property holds on most runs, and the mark would then make the suite red
    on those runs. Leave that property without a mark, and pin the defect with a `#guard` on a
    witness that you build by hand. -/
inductive Expectation where
  /-- The property must hold. This is the value for each property that does not say
      otherwise. -/
  | mustHold
  /-- The property must not hold, because the code under test has a defect. The report hides
      its counterexample and the run continues. If the property ever *holds*, the run fails,
      because a fix must not go without notice. -/
  | knownFailure (reason : String)
  deriving Inhabited

/-- One property under test. This structure is all that the author of a property writes.

    `name` is the only label. It is the line in each report and the title of the Tyche panel.
    Its `area:` prefix also gives the report group. The name must be unique in the registry,
    and `Report.duplicateNames` checks this at the start of a run, because two properties with
    one name would join their panels.

    There is no separate field for the group. The report group is a *function of the name*, so
    the author gives one string and a check, and nothing else. -/
structure TestDecl where
  name  : String
  /-- The tag that enables the property. The property runs only when the driver receives this
      tag, and the flag `--smt` gives the tag `"smt"`. A value of `none` always runs. -/
  gate  : Option String := none
  /-- What this property claims about its own verdict. The field has a default, so a property
      says nothing about a known defect until its author adds `knownFailure`. -/
  expect : Expectation := .mustHold
  /-- A seed for this property alone, with its trial count and maximum size. The property then
      gets the same inputs on each run, whatever the command line gives. `none` is the default
      and lets the run decide. Write
      `@[strata_property (seed := 42, numTrials := 1000, maxSize := 5)]`, or
      `withSeed 42 1000 5` in a term. See `SeedPin`. -/
  seed : Option SeedPin := none
  /-- The most trials this property runs. A run with more trials runs this many; a run with
      fewer runs its own number. Unlike a seed, the cap keeps the run's seed and its other
      settings, so the inputs still change from run to run. Write
      `@[strata_property (maxTrials := 300)]`, or `withTrialCap 300` in a term. -/
  trialCap : Option Nat := none
  /-- Whether the run emits a Tyche panel. A sampled property and a property over a set of
      witnesses get a panel by default. A `witness` body and an `action` body have nothing to
      sample, so the smart constructors below set this field to `false` for them. -/
  tyche : Bool := true
  /-- A Tyche panel of its own, in place of the panel that the body gives.

      The panel from the body covers a `Bool` check over a `PropertyRunner`, and almost every
      property has that shape. A property is an exception when its oracle is an `IO` action,
      such as a solver run or a round trip from `format` to `parse`. It is also an exception
      when its panel needs a breakdown that the input does not give. Such a property gives its
      own writer here, so the panel stays next to the property and not in a central file that
      someone must edit at the same time.

      The arguments are the open output handle, the configuration of the run, the number of
      samples for this panel, and the start time of the run. -/
  panel : Option (IO.FS.Handle → RunConfig → Nat → Nat → IO Unit) := none
  body  : Body

/-- A report that does not gate. It prints, and it never changes the exit code. Statistics for
    coverage and counts that locate an error are diagnostics and not properties, because they
    measure a distribution and they assert no fact. The registry holds them in the same way as
    a property, so you add a new one in a single file. -/
structure Diagnostic where
  /-- The heading above the report. It is also the title of the Tyche panel, if the diagnostic
      has one. -/
  name : String
  run  : RunConfig → IO Unit
  /-- A Tyche panel for the same measurement. A diagnostic can have a panel although it gates
      nothing, because a panel is where a reader can see a distribution. -/
  panel : Option (IO.FS.Handle → RunConfig → Nat → Nat → IO Unit) := none

-- ── Smart constructors ────────────────────────────────────────────────

/-- **Use this function to state a property.** It takes a decidable `Prop` over a type that
    Plausible can sample. The generator, the printer and the shrinker come from the
    `Arbitrary`, `Repr` and `Shrinkable` instances of that type. The Tyche axes come from its
    `TycheFeatures` instance.

    This is `quickCheck prop_foo` of QuickCheck, where `prop_foo :: T -> Bool` gets its
    generator from the type of its argument. Give the argument a type annotation, because the
    annotation selects the generator:

    ```lean
    .property "mypass: idempotent"
      fun (gp : GenProgram) => myPass (myPass gp.prog) = myPass gp.prog
    ```

    A check that returns a `Bool` also works, because `Bool` coerces to `Prop`. You can
    therefore give a named `check*` predicate to this function without a change. A claim whose
    shape is an equality or an order is better as a `Prop`. The `PrintableProp` instance of
    Plausible then prints *both sides* of the comparison, and not the single word `false`.

    A named predicate can also give a `Prop`, and it then keeps that rendering. Such a predicate must be an
    `abbrev`, and not a `def`. The instance `dec` below comes from a search for an instance, and that search
    unfolds a reducible definition only. Therefore a plain `def` that gives a `Prop` fails *here*, at the
    registration of the property, and it compiles on its own.

    Such a predicate must also carry the equality at its *top level*. `PrintableProp` reads the shape at the
    top, so a predicate whose body starts with a bounded `∀` prints a placeholder, as a `Bool` does. Read the
    section about a named predicate that gives a `Prop` in `docs/writing-properties.md`.
    `StrataGenerators/Properties/MonomorphizeFns.lean` is a module that uses that form throughout.

    `TestDecl.forAll` does the same work, and its caller names the runner. Use it for the rare property that
    needs something other than the default of its type. -/
def TestDecl.property (name : String)
    [Arbitrary α] [Repr α] [Shrinkable α] [TycheFeatures α] [MaybeTunable α]
    (check : α → Prop) [dec : DecidablePred check] [inst : ∀ x, Testable (check x)]
    (gate : Option String := none) : TestDecl :=
  { name, gate,
    body := .sampled (PropertyRunner.ofInstances α) check dec inst MaybeTunable.retune? }

/-- A property over a `PropertyRunner` that the caller names. Use it when the default
    instances of the type are wrong for the property: a narrower draw, a diagnostic renderer,
    or one more Tyche axis. This is the `forAll` of QuickCheck, which also names its generator.
    Prefer `TestDecl.property`. -/
def TestDecl.forAll (name : String) (runner : PropertyRunner α) (check : α → Prop)
    [dec : DecidablePred check] [inst : ∀ x, Testable (check x)]
    (gate : Option String := none) : TestDecl :=
  -- No retuning. This property names its generator explicitly, so a `Tuning` has nothing to act on,
  -- and `@[strata_property (tuning := …)]` on one of these says so.
  { name, gate, body := .sampled runner check dec inst none }

/-- **Retune a property's generator.** Replaces the generator of a sampled property by the same
    generator with its branch weights read from `θ`. It also records `label` on the property's Tyche
    breakdown, so panels of one claim under different weightings stay apart.

    This is what `@[strata_property (tuning := θ)]` applies. Three things make a tuning inapplicable,
    and each fails loudly rather than ignores `θ`. The input type may have no `TunableGen` instance.
    The property may come from `TestDecl.forAll`, which names its generator explicitly. Or the length
    of `θ` may not match the generator's arity, and `Tuning.weight` would then read past the end of
    the schedule and answer with the default `(1, 0)`. Each failure becomes a property that reports
    the reason, so a mistake shows up as a red line rather than as a run that is untuned, or worse,
    *mis*-tuned.

    A bespoke Tyche panel is **dropped** here, and the derived panel takes over. A panel that
    `TestDecl.withPanel` attaches closes over its own sampler, and over the property's name, when the
    property is built. Under a tuning it would therefore plot the untuned generator. In a matrix of
    weightings it would also write every row under one name, which collapses the rows in
    `tyche_output.jsonl`. The derived panel samples `runner.gen`, which is the tuned generator, and it
    takes its title from `d.name` as it runs, so it survives the rename that each row gets. -/
def TestDecl.withTuning (θ : Tuning) (label : String) (d : TestDecl) : TestDecl :=
  match d.body with
  | .sampled runner check dec inst (some r) =>
    if θ.schedules.size != r.arity then
      tuningUnavailable d s!"the tuning carries {θ.schedules.size} weight schedules and this \
        property's generator exposes {r.arity}. A tuning built for a different generator is read \
        index by index against the wrong branches, because `Tuning.weight` answers an out-of-range \
        index with the default weight rather than fails"
    else
      let runner' : PropertyRunner _ :=
        { runner with
          gen := r.genWith θ
          features := fun x => runner.features x ++ [("tuning", .nominal label)] }
      { d with panel := none, body := .sampled runner' check dec inst (some r) }
  | .sampled _ _ _ _ none =>
    tuningUnavailable d
      "its input type has no `TunableGen` instance, or the property comes from `TestDecl.forAll`, \
       which names its generator explicitly. Either way, a tuning has nothing to act on"
  | _ => tuningUnavailable d "it does not sample a generated input"
where
  /-- A property that fails with an explanation, so a tuning that cannot be applied is a red line
      naming the mistake rather than a silently untuned run. -/
  tuningUnavailable (d : TestDecl) (why : String) : TestDecl :=
    let res : ActionResult :=
      { passed := false, samples := 0, total := 0,
        message := some s!"a tuning was requested for this property, but {why}" }
    { d with tyche := false, panel := none, body := .action fun _ => pure res }

/-- Rename a property. A matrix of weightings appends each label, so that every row has its own
    unique name. -/
def TestDecl.rename (name : String) (d : TestDecl) : TestDecl := { d with name }

/-- **One claim, several distributions.** Registers the same property once per labelled weighting.
    Each row is named `"⟨name⟩ [⟨label⟩]"`, so each has its own verdict, its own reported line and its
    own Tyche panel.

    This is what `@[strata_property (tunings := …)]` applies, and it is usually better than a single
    tuning. The interesting question is rarely whether a property holds under one weighting. It is
    whether the property holds under that weighting *and* under the default. A row that passes at the
    defaults and fails loop-heavy is a distribution-sensitive defect, and it gates CI here rather than
    sits in a report.

    Pass a generator's own `.defaults` for the untuned row. `genWith defaults` is the type's
    `Arbitrary` instance, so that row is exactly the property as written. -/
def TestDecl.underTuningsOf (tunings : List (String × Tuning)) (d : TestDecl) : List TestDecl :=
  tunings.map fun (label, θ) => (d.withTuning θ label).rename s!"{d.name} [{label}]"

/-- **A property over a tuned generator**, stated as a term rather than through the attribute. It is
    `TestDecl.property` with the input's branch weights read from `θ`.

    Prefer `@[strata_property (tuning := θ)]`, which says the same thing and does not repeat the
    property's shape. This definition serves a property that a program builds, where an attribute has
    no declaration to attach to. -/
def TestDecl.tuned (name : String) (θ : Tuning)
    [Arbitrary α] [Repr α] [Shrinkable α] [TycheFeatures α] [MaybeTunable α]
    (check : α → Prop) [dec : DecidablePred check] [inst : ∀ x, Testable (check x)]
    (label : String := "tuned") (gate : Option String := none) : TestDecl :=
  (TestDecl.property name check gate).withTuning θ label

/-- `TestDecl.underTuningsOf` over a property stated here rather than tagged. Prefer
    `@[strata_property (tunings := …)]`. -/
def TestDecl.underTunings (name : String) (tunings : List (String × Tuning))
    [Arbitrary α] [Repr α] [Shrinkable α] [TycheFeatures α] [MaybeTunable α]
    (check : α → Prop) [dec : DecidablePred check] [inst : ∀ x, Testable (check x)]
    (gate : Option String := none) : List TestDecl :=
  TestDecl.underTuningsOf tunings (TestDecl.property name check gate)

/-- A property whose verdict is a closed `Bool`. It has no generated input. -/
def TestDecl.witness (name : String) (verdict : Bool)
    (gate : Option String := none) : TestDecl :=
  { name, gate, tyche := false, body := .witness verdict }

/-- A property over a fixed and finite input space. -/
def TestDecl.witnesses (name : String) (cases : List α) (render : α → String)
    (check : α → Bool)
    (features : α → List (String × Tyche.Feature) := fun _ => [])
    (gate : Option String := none) : TestDecl :=
  { name, gate, body := .witnesses cases render check features }

/-- A property that drives itself with `IO`. -/
def TestDecl.action (name : String) (run : RunConfig → IO ActionResult)
    (gate : Option String := none) : TestDecl :=
  { name, gate, tyche := false, body := .action run }

/-- **Marks a property that a defect in the code under test falsifies.** The report hides its
    counterexample, and the property stops gating the exit code. If the property ever holds,
    the run fails and it names this call as the code to delete.

    This is a prefix and not a method, so a reader sees the mark first and the property needs
    no parentheses:

    ```lean
    @[strata_property]
    def cseOutputTypechecks : TestDecl :=
      knownFailure "<the defect, and a link to the upstream issue>" <|
        TestDecl.property "cse: the output typechecks"
          fun (gp : GenProgram) => checkCseOutputTypechecks gp.prog
    ```

    The reason travels with the mark, and it does not sit in a central list that someone must
    edit at the same time. The registry is therefore the one answer to the question of which
    properties are known to fail, and `--list` prints that answer. For one member of a
    `family`, give the `Expectation` as the third component of the entry, because an attribute
    and a prefix cannot address one entry of a list.

    Prefer this mark to the deletion of a property, and to a comment around it. A property
    that you delete stops watching the defect, and nothing then reports the fix. -/
def knownFailure (reason : String) (d : TestDecl) : TestDecl :=
  { d with expect := .knownFailure reason }

/-- **Give this property its own seed**, so it gets the same inputs on each run, whatever
    the command line gives. The pin also sets the trial count and the maximum size, because
    the seed alone does not fix the inputs (see `SeedPin`). Their default values are the
    default values of a run.

    A prefix, as `knownFailure` is, so the seed reads before the property. The attribute
    `@[strata_property (seed := 42)]` expands to this. Use the attribute at a declaration.
    Use this function for a `family` member, or for a property built in a term.

    Use a seed for a defect that only some inputs show. A seed that gives such an input
    makes the property fail on each run, and `knownFailure` can then watch it.

    The cost: the property gets the same inputs forever, so it stops the search for new
    defects. Give a seed to 1 property, not to a group, and remove it together with the
    `knownFailure` mark that it helps. -/
def withSeed (seed : Nat) (numTrials := defaultNumTrials) (maxSize := defaultMaxSize)
    (d : TestDecl) : TestDecl :=
  { d with seed := some { seed, numTrials, maxSize } }

/-- **Cap the number of trials of this property**, for a property whose trials are slow. The
    property runs at most `n` trials, and otherwise at the settings of the run, so its inputs
    still change from run to run and `--seed=` and `--quick` still apply. A prefix, as
    `withSeed` is. The attribute `@[strata_property (maxTrials := n)]` expands to this.

    Use a cap to keep a slow property's run time down, and a seed to keep one input. -/
def withTrialCap (n : Nat) (d : TestDecl) : TestDecl :=
  { d with trialCap := some n }

/-- The settings that this property runs at: the settings of the run, with the pin of the
    property in place of the seed, the trial count and the maximum size, or with the trial count
    capped by `trialCap`.

    A pin at the declaration wins over the command line. This is the opposite of the usual
    precedence, and it is deliberate: the pin is what makes a rare failure reliable. If the
    command line replaced a part of it, the property becomes unreliable again. Its
    `knownFailure` mark then fails the run on each input that does not show the defect. -/
def TestDecl.runConfig (d : TestDecl) (cfg : RunConfig) : RunConfig :=
  match d.seed, d.trialCap with
  | some p, _ => { cfg with seed := some p.seed, numTrials := p.numTrials, maxSize := p.maxSize }
  | none, some n => { cfg with numTrials := min cfg.numTrials n }
  | none, none => cfg

/-- Whether the body of this property draws random inputs. Only such a body reads the seed,
    the trial count and the maximum size. A `witness` body and a `witnesses` body do not. -/
def TestDecl.drawsInputs (d : TestDecl) : Bool :=
  match d.body with
  | .sampled .. | .action _ => true
  | .witness _ | .witnesses .. => false

/-- Adds a Tyche panel of its own that samples `gen`. The argument `gen` is an `IO` action that
    gives a sample with its classes.

    Use this for a property whose panel needs more than the panel from the body: an `IO`
    oracle, or a breakdown of *why* a sample did not hold that the input does not give. The
    title of the panel comes from the `name` of the property, so the two always agree. -/
def TestDecl.withPanel [Tyche.TycheSample β] (d : TestDecl) (gen : IO β) : TestDecl :=
  { d with tyche := true
           panel := some (fun handle _ numSamples runStart =>
             Tyche.runInto handle gen d.name numSamples runStart) }

/-- Adds a Tyche panel of its own that lists a fixed and finite set of samples in place of a
    draw. Use it for a property whose input space is finite. -/
def TestDecl.withEnumeratedPanel [Tyche.TycheSample β] (d : TestDecl) (cases : List β) :
    TestDecl :=
  { d with tyche := true
           panel := some (fun handle _ _ runStart =>
             Tyche.writeInto handle cases d.name runStart) }

/-- Gives a diagnostic a Tyche panel that samples `gen`. -/
def Diagnostic.withPanel [Tyche.TycheSample β] (d : Diagnostic) (gen : IO β) :
    Diagnostic :=
  { d with panel := some (fun handle _ numSamples runStart =>
             Tyche.runInto handle gen d.name numSamples runStart) }

/-- The report group, which is the `area` part of a name of the form `area: description`.

    The group comes from the name and no one declares it, so the two cannot disagree. A name
    that holds no `": "` is its own group. -/
def TestDecl.group (d : TestDecl) : String :=
  (d.name.splitOn ": ").headD d.name

/-- Whether the gates of this run let the property run. -/
def TestDecl.enabled (d : TestDecl) (cfg : RunConfig) : Bool :=
  match d.gate with
  | none => true
  | some g => cfg.gates.contains g

-- ── Running one property ──────────────────────────────────────────────

/-- The verdict of one property, in the form every renderer needs. -/
structure Outcome where
  passed  : Bool
  /-- The number of samples that passed, and the number of samples that the run drew, when
      the body knows them. A report line prints them as `(n/m)`. The value is `none` for a
      property with one witness, which has no count of trials. -/
  counts  : Option (Nat × Nat) := none
  message : Option String := none
  /-- `true` when the run did not enable the gate of the property. The driver then reports the
      property as skipped and not as a pass, so a solver that is not present does not look
      like a pass. -/
  skipped : Bool := false
  /-- `true` when `Outcome.reconcile` changed a raw verdict into the expected verdict. The
      property then asserts nothing about this run, so a driver reports it as `XFAIL` and not
      as a pass. This is the same reason as for `skipped`: a defect that the report hides must
      not look like a pass. -/
  xfail   : Bool := false

/-- Reads a `TestResult` of Plausible as an `Outcome`. Both bodies that use Plausible go
    through this function, so a `Bool` property and a `Prop` property report in the same
    way. -/
def Outcome.ofTestResult (cfg : Configuration) {p : Prop} : TestResult p → Outcome
  | .success _ => { passed := true, counts := some (cfg.numInst, cfg.numInst) }
  | .gaveUp n => { passed := false, message := some s!"Gave up {n} times" }
  | .failure _ xs n =>
    { passed := false, message := some (Testable.formatFailure "Found problems!" xs n) }

/-- Runs a decidable `Prop` over a generator through the runner of Plausible.

    The call gives the fields of the runner as explicit instances, and Lean does not
    synthesize them. This is what lets the input type be existential. The `varTestable`
    instance of `Plausible.Testable` needs `SampleableExt α`, and the default `SampleableExt`
    instance of Plausible holds `Arbitrary`, `Repr` and `Shrinkable`. A property that
    `TestDecl.property` builds therefore runs against the same instances that Plausible would
    find.

    The code applies `NamedBinder` by hand, because `varTestable` matches only a `∀` that has
    that decoration. `mk_decorations` cannot help here, because a term builds the proposition
    and no one writes it as syntax.

    The `Prop` reaches Plausible *without a decision*, and this is what gives a readable
    counterexample such as `issue: 1 = 2 does not hold` in place of
    `issue: false does not hold`. A decision first erases the shape that `PrintableProp`
    reads. -/
def runSampled (α : Type) [Repr α] [Shrinkable α] [Arbitrary α]
    (check : α → Prop) [∀ x, Testable (check x)] (cfg : Configuration) : IO Outcome := do
  let r ← Testable.checkIO (NamedBinder "input" (∀ x : α, check x)) cfg
  pure (Outcome.ofTestResult cfg r)

/-- Quote `s` for a POSIX shell. A property name has spaces and colons, and it can have a `'`. -/
private def shellQuote (s : String) : String :=
  "'" ++ s.replace "'" "'\\''" ++ "'"

/-- Put the seed on a *failing* verdict, with the command line that gives the counterexample
    again. `eff` is the configuration that the property ran at, after `TestDecl.runConfig`.

    Only on a failure. A property that passes has nothing to replay, and 1 line for each
    property that passes hides the 1 line that counts. A run without a seed gets no note,
    because no number can give its inputs again.

    The command line holds each setting that decides the inputs: the trial count, the maximum
    size and the seed. It holds the gate too, because without the gate the property does not
    run. A property with a pin needs no settings on the command line, because its pin wins. -/
def Outcome.noteSeed (o : Outcome) (d : TestDecl) (eff : RunConfig) : Outcome :=
  match eff.seed with
  | none => o
  | some s =>
    if o.passed then o
    else
      -- Show the settings next to the counterexample, so the reader does not have to find
      -- them in the header. A seed at the declaration needs no advice: the property gets
      -- this input until someone removes the seed.
      --
      -- The advice cannot see how the property was registered, so it covers the 2 cases.
      -- `@[strata_properties (seed := …)]` pins each member of the list, so a member gets
      -- the term form. The attribute keeps an existing `(tuning := …)`, because the tuning
      -- also decides the inputs.
      let (t, m) := (eff.numTrials, eff.maxSize)
      let gate := match d.gate with | some g => s!" --{g}" | none => ""
      let only := s!" --only={shellQuote d.name}{gate}"
      let settings := s!"seed {s}, {t} trials, max size {m}"
      let pinArg := s!"(seed := {s}, numTrials := {t}, maxSize := {m})"
      let place :=
        if d.trialCap.isSome then
          s!"put `{pinArg}` in place of the `(maxTrials := …)` of the `@[strata_property]` \
            attribute of the property, since the two do not combine. For a member of a \
            `@[strata_properties]` list, put `withSeed {s} {t} {m} <|` in front of the member, \
            in place of its `withTrialCap`."
        else
          s!"add `{pinArg}` to the `@[strata_property]` attribute of the property, after its \
            `(tuning := …)` if it has one. For a member of a `@[strata_properties]` list, put \
            `withSeed {s} {t} {m} <|` in front of the member."
      let note :=
        if d.seed.isSome then
          s!"{settings} (set at the declaration). Replay with `lake test --{only}`"
        else
          s!"{settings}. Replay with `lake test -- {t} {m} --seed={s}{only}`. To keep this \
            input, {place}"
      { o with message := some ((o.message.map (· ++ "\n    ")).getD "" ++ note) }

/-- Set the 2 process-wide generators to `seed`.

    There are 2 generators. `Gen.run` and `IO.rand` read `IO.stdGenRef`. A Basalt generator
    that runs at `G := IO` reads `Basalt.ioGen`, a SplitMix generator, through the
    `RandomChoice IO` instance. If only `IO.stdGenRef` gets the seed, each property that runs
    a generator at `G := IO` gets new inputs on each run. -/
def setProcessSeed (seed : Nat) : IO Unit := do
  IO.setRandSeed seed
  ioGen.set (SplitMix.ofSeed seed.toUInt64)

/-- Run `act` with the process-wide generators at `seed`, then put back the old states.

    A `Body.action` samples for itself, and this module cannot give it a seed. The action
    calls `Gen.run`, `IO.rand` or a generator at `G := IO`. These read `IO.stdGenRef` or
    `ioGen` (see `setProcessSeed`), so these 2 generators are the only way in from here.

    The old states go back to keep the seed local to the action. Without this step, each
    property after the action also gets fixed inputs. The suite then stops the search for
    new defects in properties that asked for no seed. -/
private def withSeededRng (seed : Option Nat) (act : IO α) : IO α := do
  match seed with
  | none => act
  | some s =>
    let savedStd ← IO.stdGenRef.get
    let savedSplit ← ioGen.get
    try
      setProcessSeed s
      act
    finally
      IO.stdGenRef.set savedStd
      ioGen.set savedSplit

/-- Reconciles a raw verdict with the claim of the declaration.

    Each verdict in the package goes through this function, and each driver reads the result.
    Therefore the two drivers cannot disagree about a known failure, and they cannot disagree
    about a pass. The reconciliation happens one time, below the output.

    The function returns a skipped property without a change. The run did not enable its gate,
    so there is no verdict to reconcile. A report of `XFAIL` for a property that did not run
    would claim that someone saw the defect. -/
def Outcome.reconcile (o : Outcome) : Expectation → Outcome
  | .mustHold => o
  | .knownFailure reason =>
    if o.skipped then o
    else if o.passed then
      -- The defect is fixed, or the mark was wrong. Either way this must be seen.
      { o with passed := false,
               message := some s!"expected to fail, but passed — the defect appears to \
                 be fixed, so drop its known-failure mark ({reason})" }
    else
      -- Drop `o.message`. `Testable.formatFailure` put the counterexample there, and it is
      -- noise for a defect that someone already understands and reported.
      { o with passed := true, xfail := true, message := some reason }

/-- Runs one property and reports the *raw* verdict, before the reconciliation against
    `TestDecl.expect`.

    This function is separate from `run` for two reasons. The suppression is then one visible
    step, and it is not part of each of the four bodies. A consumer that wants the verdict
    without the reconciliation also has one. The Tyche pass scores each sample through the
    `dec` field of the body, so a mark does not change a panel. This is the correct behaviour,
    because a panel is where a reader sees the distribution of a known failure. -/
def TestDecl.runRaw (d : TestDecl) (cfg : RunConfig) : IO Outcome := do
  if !d.enabled cfg then
    return { passed := true, skipped := true }
  let eff := d.runConfig cfg
  -- 0 trials draws nothing, and Plausible then reports a pass. A `knownFailure` property would
  -- report a false fix, and a plain property would hide its defect.
  if d.drawsInputs && eff.numTrials == 0 then
    return { passed := false
             message := some "0 trials: the property draws no inputs and tests nothing. \
               Give at least 1 trial." }
  match d.body with
  | .sampled runner check _ inst _ =>
    let o ← @runSampled _ ⟨fun x _ => runner.render x⟩ ⟨runner.shrink⟩ ⟨runner.gen⟩
      check inst eff.toConfiguration
    pure (o.noteSeed d eff)
  | .witness verdict => pure { passed := verdict }
  | .witnesses cases render check _ =>
    let failures := cases.filter (fun c => !check c)
    let total := cases.length
    if failures.isEmpty then
      pure { passed := true, counts := some (total, total) }
    else
      let shown := failures.take 3 |>.map render
      pure { passed := false
             counts := some (total - failures.length, total)
             message := some s!"{failures.length}/{total} cases fail, e.g. \
               {String.intercalate "; " shown}" }
  | .action run =>
    -- The action samples for itself, so the seed goes to it 2 ways: `eff.seed` if the
    -- action gives a seed to its own generators, and the process-wide generator if the
    -- action calls `Gen.run`, which is the usual case. A pin also reaches the action as
    -- `eff.numTrials` and `eff.maxSize`.
    let r ← withSeededRng eff.seed (run eff)
    pure (Outcome.noteSeed { passed := r.passed, counts := some (r.samples, r.total),
                             message := r.message } d eff)

/-- Runs one property and reconciles the verdict against the claim of the property. **A driver
    calls this function.** `runRaw` is for a consumer that wants the verdict without the
    reconciliation.

    The result is a `skipped` outcome when the gates of the run do not let the property run. It
    is an `xfail` outcome when `TestDecl.expect` says that the property is known to fail. -/
def TestDecl.run (d : TestDecl) (cfg : RunConfig) : IO Outcome := do
  let raw ← d.runRaw cfg
  return raw.reconcile d.expect

end StrataGenerators.Test
