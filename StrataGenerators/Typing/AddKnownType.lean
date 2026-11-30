import Strata.Languages.Core.Typing.Props.NamesWFProps
import StrataGenerators.Typing.KnownTypesLookup

/-!
# Registering a known type in a typing context

What `LContext.addKnownTypeWithError` does to the known types of a context.

These facts mention only `LContext`.
-/

namespace Core
namespace TypeSpec

open Lambda Imperative

/-- Registering a known type adds only that type to the known types, at its arity. Every known
    type of the new context is a known type of the old context at the same arity, or the new
    type. -/
theorem addKnownTypeWithError_knownTypes_inv {C C' : LContext CoreLParams} {k : KnownType}
    {msg : Strata.Message} (h : C.addKnownTypeWithError k msg = .ok C') {j : String} {n : Nat}
    (hj : C'.knownTypes[j]? = some n) :
    C.knownTypes[j]? = some n ∨ (k.name = j ∧ k.metadata = n) := by
  simp only [LContext.addKnownTypeWithError, bind, Except.bind] at h
  split at h
  · simp only [reduceCtorEq] at h
  · rename_i ks hks
    simp only [Except.ok.injEq] at h
    subst h
    exact Identifiers.addWithError_getElem?_inv hks hj

end TypeSpec
end Core
