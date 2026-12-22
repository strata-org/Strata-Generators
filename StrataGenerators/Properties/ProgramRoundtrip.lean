import StrataGenerators.TestScaffold
import StrataGenerators.FunctionHasTypeAGen.Roundtrip
import StrataGenerators.Test.TycheReport
import StrataGenerators.Test.Cli

/-!
# Printing and parsing a whole program

A well-typed generated program that the printer writes without a conversion error must parse
back, give bodies to the same functions, print to the same text, and type-check again. The
function round trip covers one function at a time; this one covers every declaration kind and
the way declarations refer to each other.

A program with a shape that meets a known printer, parser or checker defect, or a parser that is
stricter than the checker, is out of scope (`roundtripGuards`); a hand-built witness pins each
known defect, failing with its own diagnostic. So is a program whose parsed text leaves a type
undetermined (`undeterminedMessage`), a known incompleteness of the checker.

Key definitions: `roundtripOutcome`, `roundtripGuards`, `programRoundtripAction`.
-/

namespace StrataGenerators.ProgramRoundtrip

open Core
open Strata
open StrataGenerators.Program.TestSupport
open StrataGenerators.PrinterCoverage (errorMarker)

/-- The functions of `p` in order, each with whether it has a body. -/
def functionBodies (p : Program) : List (String × Bool) :=
  p.decls.flatMap fun
    | .func f _ => [(f.name.name, f.body.isSome)]
    | .recFuncBlock fs _ => fs.map fun f => (f.name.name, f.body.isSome)
    | _ => []

/-- Whether a recursive function block of `p` holds a function without a body. The printer
    writes the body `true` for it, with no conversion error. -/
def hasBodilessRecFunction (p : Program) : Bool :=
  p.decls.any fun
    | .recFuncBlock fs _ => fs.any (·.body.isNone)
    | _ => false

/-- The testers of `p`'s datatypes whose name is not the `D..isC` the parser gives the tester of
    constructor `C` of datatype `D`. `LConstr.testerName` defaults to `isC`. -/
def nonParserTesterNames (p : Program) : List String :=
  p.decls.flatMap fun
    | .type (.data block) _ => block.flatMap fun d => d.constrs.filterMap fun c =>
        if c.testerName == d.name ++ "..is" ++ c.name.name then none else some c.testerName
    | _ => []

/-- Whether an expression of `p` calls a tester under a name the parser does not give it. The
    printer writes the call under that name, which then does not parse. -/
def callsNonParserTester (p : Program) : Bool :=
  let bad := nonParserTesterNames p
  !bad.isEmpty && !p.allExprs fun e => !(Lambda.LExpr.getOps e).any (bad.contains ·.name)

/-- The type parameters `p` writes: those of its datatypes, aliases, functions, procedures and
    lemmas. -/
def typeParamNames (p : Program) : List String :=
  p.decls.flatMap fun
    | .type (.data block) _ => block.flatMap (·.typeArgs)
    | .type (.syn ts) _ => ts.typeArgs
    | .func f _ => f.typeArgs
    | .recFuncBlock fs _ => fs.flatMap (·.typeArgs)
    | .proc q _ => q.header.typeArgs
    | .lemma l _ => l.typeArgs
    | _ => []

/-- Whether a type or type parameter of `p` has a name holding `.`, `|` or `\`. The printer
    writes such a name as is, and the parser does not read it back as one name. -/
def hasSpecialTypeParamName (p : Program) : Bool :=
  (typeParamNames p ++ p.typeNames).any fun n => n.any fun c => c == '.' || c == '|' || c == '\\'

/-- Whether a polymorphic function of `p` calls itself in a precondition. The checker reads such
    a call at the function's own type parameters unless its operator annotation says otherwise,
    so the call at another instance type-checks as built but not once printed and parsed. -/
def preconditionCallsPolymorphicSelf (p : Program) : Bool :=
  let calls (f : Function) := !f.typeArgs.isEmpty && f.preconditions.any fun pc =>
    (Lambda.LExpr.getOps pc.expr).any (·.name == f.name.name)
  p.decls.any fun
    | .func f _ => calls f
    | .recFuncBlock fs _ => fs.any calls
    | _ => false

/-- The head of an application and its arguments, in order. -/
def appSpine : Expression.Expr → Expression.Expr × List Expression.Expr
  | .app _ f a => let (h, as) := appSpine f; (h, as ++ [a])
  | e => (e, [])

/-- Whether `e` holds an application of the operator `n` to more than `arity` arguments, one of
    the arguments beyond `arity` mentioning `n`. -/
def overAppliedSelfCall (n : String) (arity : Nat) : Expression.Expr → Bool
  | e@(.app _ f a) =>
    (match appSpine e with
     | (.op _ o _, args) => o.name == n && args.length > arity &&
         (args.drop arity).any fun x => (Lambda.LExpr.getOps x).any (·.name == n)
     | _ => false) || overAppliedSelfCall n arity f || overAppliedSelfCall n arity a
  | .abs _ _ _ b => overAppliedSelfCall n arity b
  | .quant _ _ _ _ tr b => overAppliedSelfCall n arity tr || overAppliedSelfCall n arity b
  | .ite _ c t f =>
    overAppliedSelfCall n arity c || overAppliedSelfCall n arity t || overAppliedSelfCall n arity f
  | .eq _ a b => overAppliedSelfCall n arity a || overAppliedSelfCall n arity b
  | _ => false

/-- Whether a polymorphic recursive function of `p` applies a call of itself to further arguments,
    one of them again a call of itself. The checker reads that outer call at the function's own
    type parameters unless its operator annotation says otherwise, so a body that calls the
    function at another instance this way type-checks as built but not once printed and parsed. -/
def overAppliesPolymorphicSelf (p : Program) : Bool :=
  p.decls.any fun
    | .recFuncBlock fs _ => fs.any fun f => !f.typeArgs.isEmpty &&
        f.body.any (overAppliedSelfCall f.name.name f.inputs.length)
    | _ => false

/-- Whether some binder of `binders`, which come in order, has a name in `params` that the type of
    a later binder mentions. -/
def laterBinderUses (params : List String) (binders : List (String × Lambda.LMonoTy)) : Bool :=
  match binders with
  | [] => false
  | (x, _) :: rest =>
    (params.contains x && rest.any fun (_, ty) => ty.freeVars.contains x) ||
      laterBinderUses params rest

/-- Whether a constructor field, function input or procedure parameter of `p` has the name of a
    type parameter of its declaration that the type of a later binder mentions. The parser reads
    that name in the later type as the binder, not as the type parameter. -/
def binderShadowsTypeParam (p : Program) : Bool :=
  let names (bs : List (Expression.Ident × Lambda.LMonoTy)) := bs.map fun (x, ty) => (x.name, ty)
  let fnShadows (f : Function) := laterBinderUses f.typeArgs (names f.inputs.toList)
  p.decls.any fun
    | .type (.data block) _ => block.any fun d =>
        d.constrs.any fun c => laterBinderUses d.typeArgs (c.args.map fun (x, ty) => (x.name, ty))
    | .func f _ => fnShadows f
    | .recFuncBlock fs _ => fs.any fnShadows
    | .proc q _ => laterBinderUses q.header.typeArgs
        (names (q.header.inputs.toList ++ q.header.outputs.toList))
    | _ => false

/-- Whether a type or a type parameter of `p` has the name of a function of `p`, a constructor,
    tester or accessor of a datatype included. The checker keeps type and function names apart;
    the parser keeps one namespace for both, so it refuses the second declaration of a type name,
    and reads a type parameter's name in an expression of its declaration as the type parameter
    ("is a type variable when an expression is required"). A parser may be stricter than the
    checker, so this is not a defect, and the round trip does not apply. -/
def typeNameIsFunctionName (p : Program) : Bool :=
  let fns := p.funcNames
  (p.typeNames ++ typeParamNames p).any fns.contains

/-- Whether a procedure variable or a function parameter of `p` has the name of a function of
    `p` (a function a datatype derives, or the enclosing function itself, included) and the
    procedure or function that declares it calls that function. There the parser reads the name
    as the variable: a call without arguments, which the printer writes bare, reads the variable,
    and a call with arguments does not parse ("Expected function"). -/
def variableShadowsFunction (p : Program) : Bool :=
  let fns := p.funcNames
  let shadows (d : Decl) (vs : List String) := vs.any fun v =>
    fns.contains v && d.allExprs.any fun e => (Expression.opNames e).contains v
  let fnShadows (f : Function) md := shadows (.func f md) (f.inputs.keys.map (·.name))
  p.decls.any fun
    | .proc q md => shadows (.proc q md) q.varNames
    | .func f md => fnShadows f md
    | .recFuncBlock fs md => fs.any (fnShadows · md)
    | _ => false

/-- The checker's message for an expression whose type only its operator annotations fix. The
    printer does not write an operator's instance, and the checker does not infer an instance the
    rest of the text leaves open, so such a program is accepted as built and rejected once printed
    and parsed: the class of the eraseTypes property, a known incompleteness of the checker. -/
def undeterminedMessage : String := "undetermined"

/-- The result of the round trip of `p`: `none` when it is out of scope, because the checker
    rejects `p`, the printer reports a conversion error for it, or the parsed program leaves a type
    undetermined (`undeterminedMessage`); otherwise `some none` when the round trip holds, or
    `some (some why)`. The parsed program must also give a body to exactly
    the functions `p` gives one, which the printed text alone does not show. -/
def roundtripOutcome (p : Program) : IO (Option (Option String)) := do
  let s := (Core.formatProgram p).pretty
  if !progTypeChecks p || (s.splitOn errorMarker).length > 1 then return none
  match ← parseCoreProgramErr s with
  | .error e => return some (some s!"does not parse: {(e.take 240).toString}")
  | .ok q =>
    if functionBodies q != functionBodies p then
      return some (some s!"gives other functions a body after parsing: {functionBodies q}")
    else if (Core.formatProgram q).pretty != s then
      return some (some s!"prints differently after parsing: {(Core.formatProgram q).pretty}")
    else match progTypeCheckError q with
      | some e =>
        if StrataGenerators.Test.holdsSubstring e undeterminedMessage then return none
        return some (some s!"does not type-check after parsing: {(e.takeEnd 240).toString}")
      | none => return some none

/-- Whether `p` type-checks and prints without a conversion error, and its parsed text leaves a
    type undetermined (`undeterminedMessage`). -/
def isUndeterminedAfterParse (p : Program) : IO Bool := do
  let s := (Core.formatProgram p).pretty
  if !progTypeChecks p || (s.splitOn errorMarker).length > 1 then return false
  match ← parseCoreProgramErr s with
  | .ok q =>
    return (progTypeCheckError q).any (StrataGenerators.Test.holdsSubstring · undeterminedMessage)
  | .error _ => return false

/-- The shapes the round trip leaves out, each with a label: a known defect of the printer, the
    parser or the checker, or, for `typeNameIsFunctionName`, a parser stricter than the checker. -/
def roundtripGuards : List (String × (Program → Bool)) :=
  [ ("bodiless recursive function", hasBodilessRecFunction),
    ("tester under a non-parser name", callsNonParserTester),
    ("special character in a type name", hasSpecialTypeParamName),
    ("polymorphic self-call in a precondition", preconditionCallsPolymorphicSelf),
    ("over-applied polymorphic self-call", overAppliesPolymorphicSelf),
    ("binder hides a type parameter", binderShadowsTypeParam),
    ("type named like a function", typeNameIsFunctionName),
    ("variable named like a function", variableShadowsFunction) ]

/-- The label of the first guard of `roundtripGuards` that `p` meets, if any. -/
def guardHit? (p : Program) : Option String :=
  (roundtripGuards.find? fun (_, g) => g p).map (·.1)

/-- The round trip of `p`, out of scope also when `p` meets a guard of `roundtripGuards`. -/
def guardedRoundtripOutcome (p : Program) : IO (Option (Option String)) :=
  if (guardHit? p).isSome then pure none else roundtripOutcome p

/-- Whether the guarded round trip of `p` is in scope and fails. -/
def roundtripFails (p : Program) : IO Bool := do
  return (← guardedRoundtripOutcome p).any Option.isSome

-- ── Witnesses ─────────────────────────────────────────────────────────────

/-- Whether the round trip of `p` is in scope and fails with a reason that holds `why`. -/
def roundtripFailsWith (why : String) (p : Program) : IO Bool := do
  match ← roundtripOutcome p with
  | some (some w) => return StrataGenerators.Test.holdsSubstring w why
  | _ => return false

/-- Whether `text` fails to parse, or parses to a program the checker rejects, with a message that
    holds `why`. -/
def textFailsWith (why : String) (text : String) : IO Bool := do
  match ← parseCoreProgramErr text with
  | .error e => return StrataGenerators.Test.holdsSubstring e why
  | .ok q => return (progTypeCheckError q).any (StrataGenerators.Test.holdsSubstring · why)

/-- Whether `text` parses to a program the checker accepts. -/
def parsesAndTypeChecks (text : String) : IO Bool := do
  match ← parseCoreProgram text with
  | some q => return progTypeChecks q
  | none => return false

/-- A recursive function `f () : bool` without a body. It prints as `rec function f () : bool
    { true }`, which parses as a function with a body. -/
def bodilessRecWitness : Program :=
  { decls := [.recFuncBlock
      [{ name := ⟨"f", ()⟩, isRecursive := true, inputs := [], output := .bool }] .empty] }

/-- A datatype `C` with the constructors `K(x : int)` and `J()`, whose testers are named
    `pfx ++ "K"` and `pfx ++ "J"`, and a function whose body calls the tester of `J`. -/
def testerWitness (pfx : String) : Program :=
  let m := Core.coreLoc
  let cTy : Lambda.LMonoTy := .tcons "C" []
  let block : List (Lambda.LDatatype Unit) :=
    [{ name := "C", typeArgs := [],
       constrs := [{ name := ⟨"K", ()⟩, args := [(⟨"x", ()⟩, .int)], testerName := pfx ++ "K" },
                   { name := ⟨"J", ()⟩, args := [], testerName := pfx ++ "J" }],
       constrs_ne := rfl }]
  let body : Expression.Expr :=
    .app m (.op m ⟨pfx ++ "J", ()⟩ (some (.arrow cTy .bool)))
      (.app m (.op m ⟨"K", ()⟩ (some (.arrow .int cTy))) (.const m (.intConst 1)))
  { decls := [.type (.data block) .empty,
      .func { name := ⟨"w", ()⟩, inputs := [], output := .bool, body := some body } .empty] }

/-- `testerWitness` under the default tester names of `LConstr.testerName`, `isK` and `isJ`. -/
def defaultTesterWitness : Program := testerWitness "is"

/-- `testerWitness` under the names the parser gives the testers, `C..isK` and `C..isJ`. -/
def parserTesterWitness : Program := testerWitness "C..is"

/-- A datatype `D` whose type parameter `c.` holds a `.`, and whose constructor has a field of
    that type. -/
def specialTypeParamWitness : Program :=
  let block : List (Lambda.LDatatype Unit) :=
    [{ name := "D", typeArgs := ["c."],
       constrs := [{ name := ⟨"K", ()⟩, args := [(⟨"x", ()⟩, .ftvar "c.")] }],
       constrs_ne := rfl }]
  { decls := [.type (.data block) .empty] }

/-- A function `I () : int` and a procedure with a variable `I` whose assertion calls the
    function `I`. -/
def variableShadowsNullaryWitness : Program :=
  let m := Core.coreLoc
  let md : Imperative.MetaData Expression := #[]
  let iId : CoreIdent := ⟨"I", ()⟩
  let call : Expression.Expr := .op m iId (some .int)
  let body : List Statement :=
    [.cmd (.cmd (.init iId (.forAll [] .int) (.det (.intConst m 0)) md)),
     .cmd (.cmd (.assert "a" (.eq m call (.intConst m 1)) md))]
  { decls := [
      .func { name := iId, inputs := [], output := .int, body := some (.intConst m 1) } .empty,
      .proc { header := { name := ⟨"P", ()⟩, typeArgs := [], inputs := [], outputs := [] },
              spec := default, body := .structured body false } .empty] }

/-- Whether the call of the function `I` in `variableShadowsNullaryWitness` survives printing and
    parsing. It does not when the parsed procedure reads `I` as a variable and calls no `I`. -/
def nullaryCallSurvives : IO Bool := do
  match ← parseCoreProgram (Core.formatProgram variableShadowsNullaryWitness).pretty with
  | none => return true
  | some q =>
    let exprs := q.decls.flatMap fun
      | .proc r _ => match r.body with
        | .structured ss _ => Core.Statements.allExprs ss
        | _ => []
      | _ => []
    let calls := exprs.any fun e => (Lambda.LExpr.getOps e).any (·.name == "I")
    let reads := exprs.any fun e => (Lambda.LExpr.freeVars e).any (·.1.name == "I")
    return calls || !reads

/-- A recursive polymorphic function whose precondition calls it at the instance `u32String`. -/
def polymorphicSelfPreconditionText : String :=
  "program Core;\n\nrec function R<a> (k : int) : a requires u32str.le(R(3), R(0));\n" ++
    "{\n  R(k)\n};\n"

/-- The same function with a call at another instance in its body instead, which the checker
    accepts. -/
def polymorphicSelfBodyText : String :=
  "program Core;\n\nrec function R<a> (k : int) : a\n{\n  Sequence.select!(R(k), R(0))\n};\n"

/-- A function `Z` with an input and a procedure with a parameter named `param`, whose body calls
    the function `Z`. -/
def shadowedCallText (param : String) : String :=
  "program Core;\n\nfunction Z (b : bool) : regex;\n" ++
    "procedure P (inout " ++ param ++ " : regex)\n{\n  var T : regex := Z(true);\n};\n"

/-- A recursive polymorphic function whose body applies a call of itself to a further argument
    that is again a call of itself: `e(1)` at `int -> L`, applied to `e(1)` at `int`. -/
def overAppliedSelfCallText : String :=
  "program Core;\n\nrec function e<L> (k : int) : L\n{\n  e(1, e(1))\n};\n"

/-- The same function calling itself at another instance without the further argument, which the
    checker accepts. -/
def nestedSelfCallText : String :=
  "program Core;\n\nrec function e<L> (k : int) : L\n{\n  e(e(1))\n};\n"

/-- A function whose first input has the name of its type parameter, and whose second input has
    the type parameter as its type. -/
def binderShadowsTypeParamText : String :=
  "program Core;\n\nfunction f<N> (N : int, x : N) : N;\n"

/-- The same function with the first input renamed, which parses and type-checks. -/
def binderDistinctText : String :=
  "program Core;\n\nfunction f<N> (M : int, x : N) : N;\n"

/-- A procedure with a type parameter named like a function, whose precondition calls that
    function. -/
def typeParamNamedLikeFunctionText : String :=
  "program Core;\n\nfunction f () : bool;\nprocedure Gz<f, Qf> ()\nspec {\n  requires [Z]: f;\n" ++
    "  } {\n  \n};\n"

/-- The same procedure with the type parameter renamed, which parses and type-checks. -/
def typeParamNamedApartText : String :=
  "program Core;\n\nfunction f () : bool;\nprocedure Gz<g, Qf> ()\nspec {\n  requires [Z]: f;\n" ++
    "  } {\n  \n};\n"

/-- `specialTypeParamWitness` with the type parameter named `c`, which survives printing and
    parsing. -/
def plainTypeParamWitness : Program :=
  let block : List (Lambda.LDatatype Unit) :=
    [{ name := "D", typeArgs := ["c"],
       constrs := [{ name := ⟨"K", ()⟩, args := [(⟨"x", ()⟩, .ftvar "c")] }],
       constrs_ne := rfl }]
  { decls := [.type (.data block) .empty] }

/-- Whether the round trip of `p` is in scope and holds. -/
def roundtripHolds (p : Program) : IO Bool := do
  return (← roundtripOutcome p) == some none

-- ── The sampled round trip ────────────────────────────────────────────────

/-- The round trip over `numTrials` generated programs. It prints how many programs each guard
    left out and up to three failures, each shrunk, with the reason. The denominator is the
    number of programs in scope; the property fails when that is zero. -/
def programRoundtripAction (numTrials maxSize : Nat) :
    IO (Bool × Nat × Nat × Option String) := do
  let mut inScope := 0
  let mut failures := 0
  let mut undetermined := 0
  let mut guarded : List (String × Nat) := roundtripGuards.map fun (l, _) => (l, 0)
  for i in List.range numTrials do
    let gp ← Plausible.Gen.run (Plausible.Arbitrary.arbitrary (α := GenProgram))
      (i % (maxSize + 1))
    match guardHit? gp.prog with
    | some l => guarded := guarded.map fun (l', c) => (l', if l' == l then c + 1 else c)
    | none =>
      match ← roundtripOutcome gp.prog with
      | none =>
        if ← isUndeterminedAfterParse gp.prog then undetermined := undetermined + 1
      | some none => inScope := inScope + 1
      | some (some _) =>
        inScope := inScope + 1
        failures := failures + 1
        if failures ≤ 3 then
          let small ← StrataGenerators.Test.minimizeWithM shrinkProgram roundtripFails 200 gp.prog
          let why := match ← guardedRoundtripOutcome small with
            | some (some w) => w
            | _ => ""
          IO.println s!"    FAIL: {why}\n{Core.formatProgram small}"
  IO.println s!"    {inScope} of {numTrials} programs in scope; left out by guard: {guarded}; \
    type undetermined after parsing: {undetermined}"
  if inScope == 0 then pure (false, 0, 0, some "no program in scope")
  else if failures == 0 then pure (true, inScope, inScope, none)
  else pure (false, inScope - failures, inScope, some s!"{failures} of {inScope} programs fail")

end StrataGenerators.ProgramRoundtrip
