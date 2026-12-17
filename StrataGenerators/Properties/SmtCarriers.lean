import StrataGenerators.HasTypeAGen.SmtEval
import Strata.Transform.StringsToSmt

/-!
# SMT and concrete evaluation agree on the string carriers

The base-type agreement property (`SmtEval.smtEvalAgreementAction`) covers SMT-LIB strings and
the scalar types. This one covers the string carriers the encoder reads only after
`stringsToSmt` writes them as SMT-LIB strings (`StringsToSmt.trExpr`). For a closed term of a
carrier type that evaluates to a constant, the translation of the term must equal the translation
of that constant: the evaluator takes the first to the second, and each solver proves them
equal. A closed sequence, map or set term does not evaluate to a constant, so collections are
compared only as subterms of the base types.

Key definitions: `carrierTypes`, `compareTranslation`, `carrierAgreementAction`.
-/

namespace StrataGenerators.SmtCarriers

open Lambda StrataGenerators.SmtEval

/-- The target types: the string carriers other than SMT-LIB's. -/
def carrierTypes : List (String × LMonoTy) :=
  [ ("cpString", LMonoTy.strOf .codePoints), ("u8String", LMonoTy.strOf .bytes),
    ("u16String", LMonoTy.strOf .units), ("u32String", LMonoTy.strOf .units32) ]

/-- The counts of one type: comparisons that agreed, comparisons that did not, and the first
    error, if any. -/
structure Cell where
  passed : Nat := 0
  failed : Nat := 0
  /-- Terms whose translation makes no claim (`translationClaimed`). -/
  skipped : Nat := 0
  firstError : Option String := none

/-- The constant `e` evaluates to, as an expression, if it evaluates to one. -/
def constOf? (e : LExpr') : Option LExpr' :=
  match eval 100 e with
  | v@(.const _ _) => some v
  | _ => none

/-- The root of the names `stringsToSmt` generates. A generated term applies only functions of
    `Core.Factory`, and none of them starts with it. -/
def genRoot : String := Core.StringsToSmt.genRootBase

/-- Whether the translation `e` of a closed term makes a claim: every operator of `e` is a
    function of `Core.Factory`, and `e` holds no non-SMT string. A translation can name a function
    the phase declares in the program, such as `StringsToSmt.CastU8Off` or the uninterpreted
    function it reads a term with no exact translation through (`StringsToSmt.Abs`); neither the
    evaluator nor the encoder knows those here. A term the phase keeps as it is, such as a carrier
    operation used as a function value, keeps its non-SMT strings, and the SMT encoder refuses it.
    Declaring the phase's functions to the solver would need the base-type check
    (`SmtEval.checkValidExpr`) to take a factory, so it is not done. -/
def translationClaimed (e : LExpr') : Bool :=
  (Lambda.LExpr.getOps e).all (fun o => Core.Factory.toArray.any (·.name.name == o.name)) &&
    !Core.exprHasNonSmtStr e

/-- The two comparisons for a closed term `e` of a carrier type that evaluates to the constant
    `v`, with `a` the translation of `e` and `b` the translation of `v`: the evaluator takes `a` to
    the constant `b`, and each solver proves `a == b`. Returns the outcome of each comparison,
    `none` for one that could not run, with the reason, and no comparison when the translation of
    `e` makes no claim (`translationClaimed`). -/
def compareTranslation (solvers : List String) (e v : LExpr') :
    IO (List (Option Bool) × Option String) := do
  match Core.StringsToSmt.trExpr genRoot e with
  | .ok a =>
    if !translationClaimed a then return ([], none) else
    match Core.StringsToSmt.trExpr genRoot v with
    | .error msg => return ([], some s!"stringsToSmt: {msg}")
    | .ok b =>
      let byEval := some ((constOf? a).any (· == b))
      let eq : LExpr' := .eq Core.coreLoc a b
      let mut out := [byEval]
      let mut err : Option String := none
      for solver in solvers do
        match ← checkValidExpr eq solver with
        | .ok r => out := out ++ [r]
        | .error msg =>
          out := out ++ [none]
          if err.isNone then err := some msg
      return (out, err)
  | .error msg => return ([], some s!"stringsToSmt: {msg}")

/-- Runs the comparison on `numTrials` terms (at most 160), shared between the carrier types,
    against each available solver. A comparison that does not agree fails the property, and so
    does a run with nothing compared; each type reports its counts and its first error, so that
    an empty cell shows. -/
def carrierAgreementAction (numTrials maxSize : Nat) : IO (Bool × Nat × Nat × Option String) := do
  let solvers ← availableAgreementSolvers
  if solvers.isEmpty then return (false, 0, 0, some "no solver available")
  let perType := max 1 (min numTrials 160 / carrierTypes.length)
  let mut cells : List (String × Cell) := []
  for (label, ty) in carrierTypes do
    let mut cell : Cell := {}
    for i in List.range perType do
      match ← genClosedBaseTerm coreOpCtx ty (max 1 (i % (maxSize + 1))) with
      | none => pure ()
      | some e =>
        match constOf? e with
        | none => pure ()
        | some v =>
          let (results, err) ← compareTranslation solvers e v
          if results.isEmpty && err.isNone then cell := { cell with skipped := cell.skipped + 1 }
          if cell.firstError.isNone then cell := { cell with firstError := err }
          for r in results do
            match r with
            | some true => cell := { cell with passed := cell.passed + 1 }
            | some false =>
              cell := { cell with failed := cell.failed + 1 }
              if cell.failed ≤ 2 then
                let tr (x : LExpr') : String := match Core.StringsToSmt.trExpr genRoot x with
                  | .ok y => ppExpr y
                  | .error m => m
                IO.println s!"    FAIL [{label}]: {ppExpr e}\n      translated: {tr e}\n      \
                  its value translated: {tr v}"
            | none => pure ()
    cells := cells ++ [(label, cell)]
  let failed := (cells.map (·.2.failed)).sum
  let passed := (cells.map (·.2.passed)).sum
  let note := String.intercalate "; " (cells.map fun (l, c) =>
    s!"{l}: {c.passed} agree, {c.failed} disagree, {c.skipped} skipped" ++
      (c.firstError.map fun m => s!", first error: {(m.take 120).toString}").getD "")
  IO.println s!"    {note}"
  pure (failed == 0 && passed > 0, passed, passed + failed, some note)

end StrataGenerators.SmtCarriers
