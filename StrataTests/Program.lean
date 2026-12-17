import StrataGenerators.Test
import StrataGenerators.Properties.ProgramRoundtrip

/-!
# Properties of the whole-program generator

`genProgram` makes a complete and well-typed Core `Program`. It emits every kind of
declaration, and it threads the ambient context through the fold over the declarations. It is
sound against the declarative specification `ProgramWellTyped`. It also covers abstract types,
aliases, axioms, `distinct`, datatype blocks and functions, which the shape of a list of
procedures does not.

This generator is also the only place that shows the derived functions of a datatype from end
to end. A datatype block adds to the vocabulary of operators, and *later* functions and
procedures draw from that vocabulary. The body of such a declaration can therefore call a
constructor, a tester or an accessor of the block.

The whole-program shrinker reduces a counterexample. It keeps each candidate well-typed,
because it runs `Program.typeCheck` again on the candidate. The property
`typechecker accepts generated programs` is the one exception. A counterexample to it is a
program that the oracle rejects, so no smaller candidate passes the filter, and the report
gives the witness without a reduction. The `rejection_cause` axis and the status note of the
`Repr` instance name the expected cause of a rejection, or give the checker's message.
-/

open Lambda Core Imperative
open StrataGenerators.Test
open StrataGenerators.Program.TestSupport
open ProgramGen.TestSupport

/-- The five properties for a whole program. The type checker accepts each generated program,
    except one with a reserved name or a clash between names of different kinds. The other four
    properties are invariants of a well-typed program.

    Those four properties have the type check of the input as a condition. They are vacuous
    on a draw the checker rejects, and a real claim on every other draw. The shrinker can also
    reduce a counterexample to any of the four. -/
@[strata_properties]
def programChecks : List TestDecl :=
  family GenProgram
    [ ("program: typechecker accepts generated programs",
       fun gp => checkProgramTypeCheckerComplete gp.prog),
      ("program: getNames of a well-typed program are distinct",
       fun gp => checkProgramNamesNodup gp.prog),
      ("program: typeCheck output re-typechecks",
       fun gp => checkProgramTypeCheckIdempotent gp.prog),
      ("program: stripMetaData preserves typeability",
       fun gp => checkProgramStripMetaPreservesTyping gp.prog),
      ("program: eraseTypes preserves typeability",
       fun gp => checkProgramEraseTypesPreservesTyping gp.prog) ]

/-- The four claims that hold only *across* declarations. No shape of a smaller generator can
    state them.

    These four claims are **unconditional**. The fold of the generator establishes each one,
    and the acceptance of the draw by the type checker does not. Therefore they stay
    non-vacuous on a program the checker rejects, and they are the checks that watch a call
    to a derived function of a datatype. -/
@[strata_properties]
def programADTProps : List TestDecl :=
  family GenProgram
    [ ("program: declared names are globally distinct",
       fun gp => checkNamesNodup gp.prog),
      ("program: datatype blocks pass addMutualBlock",
       fun gp => checkDatatypeBlocksAccepted gp.prog),
      ("program: called ADT functions are declared",
       fun gp => checkCalledDerivedAreDeclared gp.prog),
      ("program: ADT calls follow the datatype declaration",
       fun gp => checkDerivedCallsFollowDeclaration gp.prog) ]

/-- The whole-program shrinker's checks. The check for a datatype block with a reserved tester
    name needs a checker stricter than Core's `Program.typeCheck`. -/
@[strata_properties]
def programShrinkChecks : List TestDecl :=
  (rejectedProgramShrinkChecks ++ renamedTyArgShrinkChecks).map (fun (name, verdict) =>
    TestDecl.witness name verdict) ++
  [ knownFailure "needs a checker that rejects this program; Core's `Program.typeCheck` \
      accepts it" (TestDecl.witness reservedTesterShrinkCheck.1 reservedTesterShrinkCheck.2) ]

/-- A hand-built witness for the sampled property `program: typeCheck output re-typechecks`,
    which a draw falsifies only sometimes. -/
@[strata_property]
def programPolyInoutRetypechecks : TestDecl :=
  TestDecl.witness "program: a polymorphic procedure with an inout parameter re-typechecks"
    polyInoutProcRetypechecks

/-- An action over one sample whose verdict is `check`. -/
def witnessAction (check : IO Bool) : RunConfig → IO ActionResult :=
  fun _ => do
    let ok ← check
    pure ⟨ok, if ok then 1 else 0, 1, none⟩

/-- A well-typed program that prints without a conversion error parses back, gives bodies to the
    same functions, prints to the same text and type-checks. Shapes with a known defect, and the
    shapes where the parser is stricter than the checker, are left out
    (`ProgramRoundtrip.roundtripGuards`). -/
@[strata_property]
def programRoundtrip : TestDecl :=
  .action "program: a well-typed program survives printing and parsing"
    (fun cfg => ActionResult.ofTuple <$>
      StrataGenerators.ProgramRoundtrip.programRoundtripAction cfg.numTrials cfg.maxSize)

open StrataGenerators.ProgramRoundtrip in
/-- The shapes the round trip leaves out, each known defect on a program built by hand, and one of
    the shapes where the parser is stricter than the checker. A known-failure witness holds when
    its defect does not show with the diagnostic it is known by, so a change in how it fails is
    reported too. Each witness except the bodiless function and the nullary call has a control:
    the same program without the shape, which is accepted. -/
@[strata_properties]
def programRoundtripWitnesses : List TestDecl :=
  [ knownFailure "the printer writes the body `true` for a recursive function without a body, \
      so the parsed program gives it a body" <|
      .action "program: a bodiless recursive function survives printing and parsing"
        (witnessAction do
          return !(← roundtripFailsWith "gives other functions a body" bodilessRecWitness)),
    knownFailure "`LConstr.testerName` defaults to `isJ`, which the printer writes as is, while \
      the parser names the tester `C..isJ`, so the printed call does not parse" <|
      .action "program: a call of a default-named tester survives printing and parsing"
        (witnessAction do
          return !(← roundtripFailsWith "Unknown variable isJ" defaultTesterWitness)),
    .action "program: a call of a tester named as the parser names it survives printing and \
        parsing"
      (witnessAction (roundtripHolds parserTesterWitness)),
    knownFailure "a type parameter named with a `.` is printed as is, and the parser does not \
      read it back as one name" <|
      .action "program: a type parameter named with a dot survives printing and parsing"
        (witnessAction do
          return !(← roundtripFailsWith "Undeclared type or category" specialTypeParamWitness)),
    .action "program: a type parameter named without a dot survives printing and parsing"
      (witnessAction (roundtripHolds plainTypeParamWitness)),
    knownFailure "the parser reads the name of a function without inputs, even written `I()`, \
      as a variable of that name when there is one, and the printer writes the call bare, so \
      the round trip changes what the expression reads" <|
      .action "program: a call of a nullary function next to a variable of its name survives \
          printing and parsing"
        (witnessAction nullaryCallSurvives),
    knownFailure "the parser reads the name of a function with inputs as a variable of that name \
      when there is one, so a call of the function does not parse (\"Expected function\")" <|
      .action "program: a call of a function next to a parameter of its name parses"
        (witnessAction do return !(← textFailsWith "Expected function" (shadowedCallText "Z"))),
    .action "program: a call of a function next to a parameter named apart from it parses"
      (witnessAction (parsesAndTypeChecks (shadowedCallText "Y"))),
    .action "program: a recursive polymorphic call at another instance type-checks in a body"
      (witnessAction (parsesAndTypeChecks polymorphicSelfBodyText)),
    knownFailure "the checker reads a self-call in a precondition at the function's own type \
      parameters, while a body may call the function at another instance" <|
      .action "program: a recursive polymorphic call at another instance type-checks in a \
          precondition"
        (witnessAction do
          return !(← textFailsWith "Rigid type variable 'a' was refined"
            polymorphicSelfPreconditionText)),
    .action "program: a nested recursive polymorphic call at another instance type-checks"
      (witnessAction (parsesAndTypeChecks nestedSelfCallText)),
    knownFailure "the checker reads a self-call that is applied to a further self-call at the \
      function's own type parameters" <|
      .action "program: a recursive polymorphic call applied to another self-call type-checks"
        (witnessAction do
          return !(← textFailsWith "Rigid type variable 'L' was refined" overAppliedSelfCallText)),
    .action "program: a parameter named apart from the type parameters keeps them visible"
      (witnessAction (parsesAndTypeChecks binderDistinctText)),
    knownFailure "a parameter or field named like a type parameter of its declaration hides \
      that type parameter in the types of the binders after it" <|
      .action "program: a parameter named like a type parameter keeps the type parameter visible"
        (witnessAction do
          return !(← textFailsWith "Expected a type instead of int" binderShadowsTypeParamText)),
    .action "program: a type parameter named apart from a function keeps the function callable"
      (witnessAction (parsesAndTypeChecks typeParamNamedApartText)),
    -- Not a defect: the parser may be stricter than the checker, and this witness documents
    -- that it is.
    .action "program: a type parameter named like a function is read as the type parameter"
      (witnessAction (textFailsWith "is a type variable when an expression is required"
        typeParamNamedLikeFunctionText)) ]
