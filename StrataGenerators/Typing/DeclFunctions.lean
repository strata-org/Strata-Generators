import Strata.Languages.Core.Typing.Props.NamesWFProps
import StrataGenerators.Typing.ContextEquiv
import StrataGenerators.Typing.DeclKnownTypes
import StrataGenerators.Typing.AddMutualBlock

/-!
# Functions of a context along typed declarations

Where a function of the context after a typed declaration comes from, and how a typed declaration
keeps the registered datatypes of the context.

These facts mention only the typing relations and `LContext`.
-/

namespace Core
namespace TypeSpec

open Lambda Imperative

/-- A function that the extended context finds under a name is a function of the old context under
    that name or one of the added functions. -/
theorem FactoryExtendedBy.lookup_cases {C C' : LContext CoreLParams}
    {newFuncs : List (LFunc CoreLParams)}
    (hext : FactoryExtendedBy (fun f g => g = f) C C' newFuncs) {nm : String}
    {f : LFunc CoreLParams} (hf : C'.functions[nm]? = some f) :
    C.functions[nm]? = some f ∨ f ∈ newFuncs := by
  have hnmem : nm ∈ C'.functions := Lambda.Factory.getElem?_some_implies_mem hf
  rcases hext.no_other nm hnmem with hold | hnew
  · obtain ⟨g0, hg0⟩ := mem_factory_iff_lookup.mp hold
    have hf0 : C'.functions[nm]? = some g0 := hext.preserves_old nm g0 hg0
    have hgf : g0 = f := Option.some.inj (hf0.symm.trans hf)
    rw [hgf] at hg0
    exact Or.inl hg0
  · obtain ⟨nf, hnf, hnfname⟩ := List.mem_map.mp hnew
    obtain ⟨g, hg, hagree⟩ := hext.contains_new nf hnf
    rw [hnfname] at hg
    have hgf : g = f := Option.some.inj (hg.symm.trans hf)
    rw [← hgf, hagree]
    exact Or.inr hnf

/-- A function that the context after a typed declaration finds under a name is a function of the
    context before it, the function of a function declaration or of a member of a block of
    recursive functions, or the declaration adds a datatype block to the context. -/
theorem DeclWellTyped.functions_cases {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {d : Decl} (hty : DeclWellTyped P C ts d C') {nm : String}
    {f : LFunc CoreLParams} (hf : C'.functions[nm]? = some f) :
    C.functions[nm]? = some f ∨
    (∃ block md, d = .type (.data block) md ∧ C.addMutualBlock block = .ok C') ∨
    (∃ g md, d = .func g md ∧ f = g.toLFunc) ∨
    ∃ fs md g, d = .recFuncBlock fs md ∧ g ∈ fs ∧ f = g.toLFunc := by
  cases hty with
  | type_con =>
    rename_i hadd
    rw [addKnownTypeWithError_functions_eq _ _ _ _ hadd] at hf
    exact Or.inl hf
  | type_syn => exact Or.inl hf
  | type_data =>
    rename_i block md hadd
    exact Or.inr (Or.inl ⟨block, md, rfl, hadd⟩)
  | ax => exact Or.inl hf
  | «lemma» => exact Or.inl hf
  | distinct => exact Or.inl hf
  | proc => exact Or.inl hf
  | func =>
    rename_i fn md _ _ _ hext
    rcases hext.lookup_cases hf with hold | hnew
    · exact Or.inl hold
    · exact Or.inr (Or.inr (Or.inl ⟨fn, md, rfl, List.mem_singleton.mp hnew⟩))
  | recFuncBlock =>
    rename_i _ fs md _ _ _ _ _ _ hfull _ _ _ hext
    subst hfull
    rcases hext.lookup_cases hf with hold | hnew
    · exact Or.inl hold
    · obtain ⟨g, hg, hgf⟩ := List.mem_map.mp hnew
      exact Or.inr (Or.inr (Or.inr ⟨fs, md, g, rfl, hg, hgf.symm⟩))

/-- A typed declaration keeps every function of the context under its name. -/
theorem DeclWellTyped.preserves_functions {P : Program} {C C' : LContext CoreLParams}
    {ts : TypeScopes} {d : Decl} (hty : DeclWellTyped P C ts d C') {nm : String}
    {f : LFunc CoreLParams} (hf : C.functions[nm]? = some f) : C'.functions[nm]? = some f := by
  cases hty with
  | type_con =>
    rename_i hadd
    rw [addKnownTypeWithError_functions_eq _ _ _ _ hadd]
    exact hf
  | type_syn => exact hf
  | type_data =>
    rename_i block md hadd
    obtain ⟨fgen, hfgen, hlist⟩ := LContext.addMutualBlock_functions_toList hadd
    obtain ⟨hmem, hname⟩ := Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mp hf
    have hmemlist : f ∈ C.functions.toArray.toList := Array.mem_toList_iff.mpr hmem
    refine Lambda.Factory.getElem?_eq_some_iff_mem_toArray.mpr ⟨?_, hname⟩
    refine Array.mem_toList_iff.mp ?_
    rw [hlist]
    exact List.mem_append_left _ hmemlist
  | ax => exact hf
  | «lemma» => exact hf
  | distinct => exact hf
  | proc => exact hf
  | func =>
    rename_i fn md _ _ _ hext
    exact hext.preserves_old nm f hf
  | recFuncBlock =>
    rename_i _ fs md _ _ _ _ _ _ hfull _ _ _ hext
    exact hext.preserves_old nm f hf

/-- A typed list of declarations keeps every function of the context under its name. -/
theorem declsWellTyped_preserves_functions {P : Program} {ts : TypeScopes} :
    ∀ {ds : List Decl} {C C' : LContext CoreLParams},
      DeclsWellTyped P C ts ds C' → ∀ {nm : String} {f : LFunc CoreLParams},
        C.functions[nm]? = some f → C'.functions[nm]? = some f
  | [], _, _, .nil _ _, _, _, hf => hf
  | _ :: _, _, _, .cons _ _ _ _ _ _ hd hrest, _, _, hf =>
    declsWellTyped_preserves_functions hrest (hd.preserves_functions hf)

/-- A typed declaration keeps every datatype of the context registered in the known types at its
    number of type parameters. -/
theorem declWellTyped_datatypesKnown {P : Program} {ts : TypeScopes} {d : Decl}
    {C C' : LContext CoreLParams} (h : DeclWellTyped P C ts d C') (hd : C.DatatypesKnown) :
    C'.DatatypesKnown := by
  have hmono : KnownTypesExtends C.knownTypes C'.knownTypes :=
    fun _ _ hk => declWellTyped_knownTypes_mono h hk
  cases h with
  | type_con =>
    rename_i hadd
    exact LContext.DatatypesKnown.of_extends
      (addKnownTypeWithError_datatypes_eq _ _ _ _ hadd) hmono hd
  | type_syn => exact hd
  | type_data =>
    rename_i hadd
    exact datatypesKnown_addMutualBlock hadd hd
  | ax => exact hd
  | «lemma» => exact hd
  | distinct => exact hd
  | proc => exact hd
  | func =>
    rename_i hext
    exact LContext.DatatypesKnown.of_extends hext.datatypes_eq hmono hd
  | recFuncBlock =>
    rename_i hext
    exact LContext.DatatypesKnown.of_extends hext.datatypes_eq hmono hd

/-- A typed list of declarations keeps every datatype of the context registered in the known
    types at its number of type parameters. -/
theorem declsWellTyped_datatypesKnown {P : Program} {ts : TypeScopes} :
    ∀ {ds : List Decl} {C C' : LContext CoreLParams},
      DeclsWellTyped P C ts ds C' → C.DatatypesKnown → C'.DatatypesKnown
  | [], _, _, .nil _ _, hd => hd
  | _ :: _, _, _, .cons _ _ _ _ _ _ hd hrest, hdk =>
    declsWellTyped_datatypesKnown hrest (declWellTyped_datatypesKnown hd hdk)

end TypeSpec
end Core
