import StrataGenerators.PrimitiveGens
import Strata.Languages.SMT.DDMTransform.Translate
import Strata.Languages.SMT.Term
import Strata.Languages.Core.SMTEncoder

open Strata.SMT StrataGenerators.PrimitiveGens

/-!
# The SMT-LIB escape function for a string literal

This file holds a property-based test that the escape function writes every non-ASCII
codepoint of a Core string literal as a `\u{...}` escape. If a non-ASCII codepoint instead
goes into the SMT-LIB query as **raw UTF-8 bytes**, cvc5 rejects the query outright, with
`Parse Error: Non-printable character in string literal`. z3 accepts the query, but it reads
each byte as a separate character. Thus `str.len "é"` is `2` for z3, and the interpreted
`Str.Length` of Strata, which is `Int.ofNat s.length` and counts *codepoints*, gives `1`.

## Why the test has this shape

Three things make this test better than a test that drives a solver:

1. **It needs no solver.** The cause is `escapeSMTStringLit`, which is a pure function from a
   `String` to a `String`. A check of its output puts the property in the *default* suite,
   and not behind the `--smt` gate. A machine with no cvc5 therefore cannot skip it. A
   property that does not run, and that says nothing about the skip, hides a defect.
2. **The oracle is exact, and not an approximation.** SMT-LIB 2.6+ requires a
   string literal to hold only printable ASCII, and it requires every other
   codepoint as a `\u{...}` escape. Thus "each character of the emitted literal is
   in `[0x20, 0x7E]`" is the specification itself. `escapedIsPrintableAscii` below
   is that predicate.
3. **It puts the blame in one place.** A test at the solver level reports "cvc5
   errored", which can be any of a dozen problems in the encoder. This test
   reports the codepoint that causes the failure.

## What the generator contributes

The property draws each string from `genStrOf .smt`, the generator of the `string` constants of
the expression generator, and serializes the term that Strata's SMT encoder emits for that
constant. A verdict here is therefore evidence about the real generation path. The property is not
vacuous, because the element pool of `genStrOf` holds a codepoint at each boundary of the escape
function. The `String.arbitrary` of Basalt gives an alphanumeric character only, and on that
generator the defect stays hidden.
-/

namespace StrataGenerators.SmtStringEscaping

/-- The printable-ASCII range of SMT-LIB 2.6+: `0x20`, the space, through `0x7E`,
    the character `~`. A string literal that conforms holds only these characters.
    Every other codepoint must appear as a `\u{...}` escape. -/
def isPrintableAscii (c : Char) : Bool := c ≥ ' ' && c ≤ '~'

/-- The SMT-LIB text that goes to the solver for the `string` constant `s`: the term that Strata's
    SMT encoder emits for the constant, serialized by `Strata.SMTDDM.termToString`. `none` when
    either step fails.

    `termToString` is the *true* serializer for each `Term` on its way to the solver, because
    `Solver.termToSMTString` calls it. The path includes the format option
    `smtStringEscaping := true`, which selects the SMT escape function instead of the one for the
    Strata source. -/
def emittedLiteral? (s : Strata.SmtStr) : Option String :=
  match Core.litToSMTTerm default (.strConst .smt s) Core.SMT.Context.default default with
  | .ok (t, _, _) =>
    match Strata.SMTDDM.termToString t with
    | .ok out => some out
    | .error _ => none
  | .error _ => none

/-- The specification that `escapeSMTStringLit` must satisfy: the SMT-LIB literal
    for `s` holds only printable ASCII. -/
def escapedIsPrintableAscii (s : Strata.SmtStr) : Bool :=
  match emittedLiteral? s with
  | some out => out.toList.all isPrintableAscii
  | none => false

/-- The codepoints in `s` that cause a failure, which are the ones that go into
    the emitted literal without an escape. The list is empty if and only if the
    output for `s` is correct. The harness reports this list on a failure, so that
    the counterexample names the codepoint and not only the string. -/
def offendingCodepoints (s : Strata.SmtStr) : List Nat :=
  match emittedLiteral? s with
  | some out => (out.toList.filter (fun c => !isPrintableAscii c)).map Char.toNat |>.eraseDups
  | none => []

-- ── The property ──────────────────────────────────────────────────────

/-- **Property: each generated string literal goes to SMT-LIB as printable
    ASCII.**

    The property runs over the `string` constants of `genStrOf .smt`, and it checks the text
    `emittedLiteral?` gives for each.

    The result is `(success, passed, attempted, message)` for the `individualIO` or
    `runIOProperty` node of the harness. On a failure, the message names the
    codepoints that cause the first counterexample. It also gives the number of
    sampled strings with the defect. That rate is important, because it measures
    how much of the test surface for strings the defect makes invalid. -/
def escapingAction (numTrials : Nat) : IO (Bool × Nat × Nat × Option String) := do
  let total := max 1 (min numTrials 400)
  let mut passed := 0
  let mut failed := 0
  let mut firstBad : Option (Strata.SmtStr × List Nat) := none
  for _ in List.range total do
    let s ← genStrOf (G := IO) .smt
    if escapedIsPrintableAscii s then
      passed := passed + 1
    else
      failed := failed + 1
      if firstBad.isNone then
        firstBad := some (s, offendingCodepoints s)
  if failed == 0 then
    pure (true, passed, total, none)
  else
    let detail := match firstBad with
      | some (s, cps) =>
        let hex := String.intercalate ", " (cps.map (fun n =>
          s!"U+{(String.ofList (Nat.toDigits 16 n)).toUpper}"))
        s!"first counterexample: code points {s.val} emitted with unescaped {hex}"
      | none => ""
    pure (false, passed, total,
      some s!"the SMT escape function leaves non-ASCII in a string literal. \
{failed} of {total} generated string literals go out as raw UTF-8. cvc5 rejects them, and z3 \
measures them incorrectly, because `str.len` counts bytes and not codepoints. {detail}.")

end StrataGenerators.SmtStringEscaping
