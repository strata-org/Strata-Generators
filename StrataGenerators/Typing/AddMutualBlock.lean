import Strata.Languages.Core.Typing.Props.NamesWFProps
import StrataGenerators.Typing.ContextEquiv
import StrataGenerators.Typing.FactoryLookup
import StrataGenerators.Typing.KnownTypesLookup

/-!
# Registering a datatype block in a typing context

What `LContext.addMutualBlock` does to the known types, the functions and the stored datatypes of
a context, and how a program's typing keeps track of the stored datatypes.

These facts mention only the typing relations and `LContext`.
-/

namespace Core
namespace TypeSpec

open Lambda Imperative

/-- Registering a datatype block adds to the known types only the datatypes of the block, each at
    its number of type parameters. Every known type of the new context is a known type of the old
    context at the same arity, or a datatype of the block. -/
theorem addMutualBlock_knownTypes_inv {C C' : LContext CoreLParams} {block : MutualDatatype Unit}
    (h : C.addMutualBlock block = .ok C') {k : String} {n : Nat}
    (hk : C'.knownTypes[k]? = some n) :
    C.knownTypes[k]? = some n ∨ ∃ d ∈ block, d.name = k ∧ d.typeArgs.length = n := by
  obtain ⟨-, ds, fgen, fs, ks, -, -, -, hks, hC'⟩ := LContext.addMutualBlock_ok_eq C C' block h
  rw [hC'] at hk
  exact KnownTypes.foldlM_add_getElem?_inv block hks hk

/-- Registering a datatype block keeps exactly the functions of the context and adds exactly the
    functions that the block generates (eliminators, constructors, testers and destructors). -/
theorem addMutualBlock_mem_functions_iff {C C' : LContext CoreLParams}
    {block : MutualDatatype Unit} (h : C.addMutualBlock block = .ok C') (n : String) :
    n ∈ C'.functions ↔ n ∈ C.functions ∨ n ∈ MutualDatatype.generatedFuncNames block := by
  refine ⟨fun hn => ?_, addMutualBlock_mem_functions h n⟩
  obtain ⟨fgen, hfgen, hlist⟩ := LContext.addMutualBlock_functions_toList h
  rw [Factory.mem_iff_mem_array_names] at hn
  obtain ⟨g, hg, hgn⟩ := Array.mem_map.mp hn
  rw [Array.mem_def, hlist] at hg
  rcases List.mem_append.mp hg with hold | hnew
  · refine Or.inl ?_
    rw [Factory.mem_iff_mem_array_names]
    exact Array.mem_map.mpr ⟨g, Array.mem_def.mpr hold, hgn⟩
  · refine Or.inr ?_
    rw [← genBlockFactory_names hfgen]
    exact List.mem_map.mpr ⟨g, hnew, hgn⟩

/-- A successful `addMutualBlock` generates functions with distinct names, none of which the
    context already holds as a function name. -/
theorem addMutualBlock_generatedFuncNames_fresh {C C' : LContext CoreLParams}
    {block : MutualDatatype Unit} (h : C.addMutualBlock block = .ok C') :
    (∀ n ∈ MutualDatatype.generatedFuncNames block, n ∉ C.functions) ∧
      (MutualDatatype.generatedFuncNames block).Nodup := by
  obtain ⟨-, ds, fgen, fs, ks, -, hfgen, hfs, -, -⟩ := LContext.addMutualBlock_ok_eq C C' block h
  simp only [Lambda.FactoryG.addFactory, Lambda.FactoryG.tryAddAll] at hfs
  rw [← Array.foldlM_toList] at hfs
  obtain ⟨hfresh, hnodup⟩ := Factory.foldlM_tryPush_fresh _ hfs
  have hnames := genBlockFactory_names hfgen
  refine ⟨fun n hn => ?_, by rw [← hnames]; exact hnodup⟩
  rw [← hnames] at hn
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hn
  exact hfresh g hg

/-- Registering a datatype block stores the datatypes of the block after the datatypes that the
    context already stores. -/
theorem addMutualBlock_allDatatypes {C C' : LContext CoreLParams} {block : MutualDatatype Unit}
    (h : C.addMutualBlock block = .ok C') :
    C'.datatypes.allDatatypes = C.datatypes.allDatatypes ++ block := by
  obtain ⟨-, ds, fgen, fs, ks, hds, -, -, -, rfl⟩ := LContext.addMutualBlock_ok_eq C C' block h
  have hpush := TypeFactory.addMutualBlock_ok_eq _ _ _ _ hds
  have hlist : (Array.push C.datatypes block).toList = C.datatypes.toList ++ [block] :=
    Array.toList_push
  rw [hpush]
  simp only [TypeFactory.allDatatypes, hlist, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil]

/-- A typed declaration stores only the datatypes that the starting context stores and, for a data
    declaration, the datatypes of its block. -/
theorem allDatatypes_of_declWellTyped {P : Program} {ts : TypeScopes} {d : Decl}
    {C C' : LContext CoreLParams} (h : DeclWellTyped P C ts d C') :
    ∀ x ∈ C'.datatypes.allDatatypes, x ∈ C.datatypes.allDatatypes ∨
      ∃ block md, d = Decl.type (.data block) md ∧ x ∈ block := by
  cases h
  · rename_i hadd
    intro x hx
    rw [addKnownTypeWithError_datatypes_eq _ _ _ _ hadd] at hx
    exact Or.inl hx
  · exact fun x hx => Or.inl hx
  · rename_i block md hadd
    intro x hx
    rw [addMutualBlock_allDatatypes hadd] at hx
    rcases List.mem_append.mp hx with hold | hnew
    · exact Or.inl hold
    · exact Or.inr ⟨block, md, rfl, hnew⟩
  · exact fun x hx => Or.inl hx
  · exact fun x hx => Or.inl hx
  · exact fun x hx => Or.inl hx
  · exact fun x hx => Or.inl hx
  · rename_i hext
    intro x hx
    rw [hext.datatypes_eq] at hx
    exact Or.inl hx
  · rename_i hext
    intro x hx
    rw [hext.datatypes_eq] at hx
    exact Or.inl hx

/-- A typed list of declarations stores only the datatypes that the starting context stores and
    the datatypes of the data declarations in the list. -/
theorem allDatatypes_of_declsWellTyped {P : Program} {ts : TypeScopes} :
    ∀ {ds : List Decl} {C C' : LContext CoreLParams},
      DeclsWellTyped P C ts ds C' → ∀ d ∈ C'.datatypes.allDatatypes,
        d ∈ C.datatypes.allDatatypes ∨
          ∃ block md, Decl.type (.data block) md ∈ ds ∧ d ∈ block
  | [], _, _, .nil _ _ => fun _ hd => Or.inl hd
  | _ :: _, _, _, .cons _ _ _ _ _ _ hd hrest => by
    intro x hx
    rcases allDatatypes_of_declsWellTyped hrest x hx with hmid | ⟨block, md, hmem, hxb⟩
    · rcases allDatatypes_of_declWellTyped hd x hmid with hold | ⟨block, md, hdecl, hxb⟩
      · exact Or.inl hold
      · exact Or.inr ⟨block, md, by rw [← hdecl]; exact List.mem_cons_self, hxb⟩
    · exact Or.inr ⟨block, md, List.mem_cons_of_mem _ hmem, hxb⟩

end TypeSpec
end Core
