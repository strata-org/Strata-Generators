import Strata.Languages.Core.Typing.Props.NamesWFProps
import StrataGenerators.Typing.AddKnownType
import StrataGenerators.Typing.AddMutualBlock

/-!
# Known types along typed declarations

How the known types of a context change when declarations are typed: they only grow, and a type
declaration introduces each of its names afresh.

These facts mention only the typing relations and `LContext`.
-/

namespace Core
namespace TypeSpec

open Lambda Imperative

/-- Registering a known type succeeds only when no type of that name is known. -/
theorem addKnownTypeWithError_knownTypes_fresh {C C' : LContext CoreLParams} {k : KnownType}
    {msg : Strata.Message} (h : C.addKnownTypeWithError k msg = .ok C') :
    C.knownTypes[k.name]? = none := by
  simp only [LContext.addKnownTypeWithError, bind, Except.bind] at h
  split at h
  · simp only [reduceCtorEq] at h
  · rename_i ks hks
    simp only [KnownTypes.addWithError, Identifiers.addWithError] at hks
    generalize hgen : C.knownTypes.containsThenInsertIfNew k.name k.arity = p at hks
    cases hb : p.fst with
    | true => simp only [hb, reduceIte, reduceCtorEq] at hks
    | false =>
      have hfst : (C.knownTypes.containsThenInsertIfNew k.name k.arity).1 =
          Std.HashMap.contains C.knownTypes k.name := Std.HashMap.containsThenInsertIfNew_fst
      rw [hgen, hb] at hfst
      have hcont : Std.HashMap.contains C.knownTypes k.name = false := hfst.symm
      simp only [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hcont
      exact hcont

/-- A typed declaration keeps every known type of the context at its arity. -/
theorem declWellTyped_knownTypes_mono {P : Program} {ts : TypeScopes} {d : Decl}
    {C C' : LContext CoreLParams} (h : DeclWellTyped P C ts d C') {k : String} {n : Nat}
    (hk : C.knownTypes[k]? = some n) : C'.knownTypes[k]? = some n := by
  cases h
  case type_con =>
    rename_i hadd
    exact KnownTypesExtends.of_addKnownTypeWithError C C' _ _ hadd _ _ hk
  case type_data => rename_i hadd; exact KnownTypesExtends.of_addMutualBlock C C' _ hadd k n hk
  case func => rename_i hext; rw [hext.knownTypes_eq]; exact hk
  case recFuncBlock => rename_i hrec hfw hext; rw [hext.knownTypes_eq]; exact hk
  all_goals exact hk

/-- A typed list of declarations keeps every known type of the context at its arity. -/
theorem declsWellTyped_knownTypes_mono {P : Program} {ts : TypeScopes} :
    ∀ {ds : List Decl} {C C' : LContext CoreLParams},
      DeclsWellTyped P C ts ds C' → ∀ {k : String} {n : Nat},
        C.knownTypes[k]? = some n → C'.knownTypes[k]? = some n
  | [], _, _, .nil _ _, _, _, hk => hk
  | _ :: _, _, _, .cons _ _ _ _ _ _ hd hrest, _, _, hk =>
    declsWellTyped_knownTypes_mono hrest (declWellTyped_knownTypes_mono hd hk)

/-- A typed type declaration introduces each of its names afresh: no type of that name is known
    to the starting context. -/
theorem declWellTyped_typeNames_fresh {P : Program} {ts : TypeScopes} {d : Decl}
    {C C' : LContext CoreLParams} (h : DeclWellTyped P C ts d C') (hk : d.kind = .type) :
    ∀ n ∈ d.names, C.knownTypes[n.name]? = none := by
  cases h
  case type_con =>
    rename_i hadd
    intro n hn
    simp only [Decl.names, TypeDecl.names, List.mem_singleton] at hn
    subst hn
    exact addKnownTypeWithError_knownTypes_fresh hadd
  case type_syn =>
    rename_i hfresh _
    intro n hn
    simp only [Decl.names, TypeDecl.names, List.mem_singleton] at hn
    subst hn
    simp only [KnownTypes.containsName, Std.HashMap.contains_eq_isSome_getElem?, Bool.not_eq_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hfresh
    exact hfresh
  case type_data =>
    rename_i hadd
    intro n hn
    simp only [Decl.names, TypeDecl.names, List.mem_map] at hn
    obtain ⟨dt, hdt, rfl⟩ := hn
    have hnot := (LContext.addMutualBlock_ok_eq C C' _ hadd).1 dt hdt
    simp only [KnownTypes.containsName, Std.HashMap.contains_eq_isSome_getElem?, Bool.not_eq_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnot
    exact hnot
  all_goals simp only [Decl.kind, reduceCtorEq] at hk

/-- A typed list of declarations, started at `C`, declares each type name that it introduces
    afresh: no type declaration of the list has a name that `C` already knows as a type. -/
theorem declsWellTyped_typeNames_fresh {P : Program} {ts : TypeScopes} :
    ∀ {ds : List Decl} {C C' : LContext CoreLParams},
      DeclsWellTyped P C ts ds C' →
        ∀ d ∈ ds, d.kind = .type → ∀ n ∈ d.names, C.knownTypes[n.name]? = none
  | [], _, _, .nil _ _, d, hd, _ => absurd hd List.not_mem_nil
  | _ :: _, _, _, .cons _ _ _ _ _ _ hd hrest, d, hmem, hk => by
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact declWellTyped_typeNames_fresh hd hk
    · intro n hn
      have hlater := declsWellTyped_typeNames_fresh hrest d htail hk n hn
      cases hC : (_ : LContext CoreLParams).knownTypes[n.name]? with
      | none => rfl
      | some a =>
        have hgrow := declWellTyped_knownTypes_mono hd hC
        rw [hlater] at hgrow
        exact absurd hgrow (by simp only [reduceCtorEq, not_false_eq_true])

end TypeSpec
end Core
