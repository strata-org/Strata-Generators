import StrataGenerators.DatatypeGenProofs
import Strata.Languages.Core.Typing.Props.TypingSpecProps

/-!
# The type vocabulary of the datatype generator

Facts about the names that the datatype generator reserves and about the types that its vocabulary
admits.
-/

open Lambda Core Core.TypeSpec

namespace DatatypeGen

/-- A type constructor of the pool is a reserved name of the datatype generator. -/
theorem mem_initialReserved_of_tyCon {bt : List String} {tc : List KnownTyCon} {ex : List String}
    {kc : KnownTyCon} (h : kc ∈ tc) : kc.1 ∈ initialReserved bt tc ex := by
  simp only [initialReserved, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inr (Or.inl (Or.inr ⟨kc, h, rfl⟩))

/-- A base type of the pool is a reserved name of the datatype generator. -/
theorem mem_initialReserved_of_base {bt : List String} {tc : List KnownTyCon} {ex : List String}
    {b : String} (h : b ∈ bt) : b ∈ initialReserved bt tc ex := by
  simp only [initialReserved, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inr (Or.inl (Or.inl (Or.inr h)))

/-- Each type that Core knows initially has a name that the checker accepts as a user name. -/
theorem coreKnownTypes_allowed {n : String} (h : n ∈ (Core.KnownTypes : Lambda.KnownTypes)) :
    isAllowedName n = true := by
  have hn := Core.mem_knownArities_of_mem_knownTypes h
  have hnames : Core.knownArities.map Prod.fst = ["Set", "Sequence", "Map", "arrow", "bitvec",
      "TriggerGroup", "Triggers", "real", "regex", "u32String", "u8String", "u16String", "cpString",
      "string", "int", "bool"] := by rfl
  rw [hnames] at hn
  have hall : ∀ m ∈ ["Set", "Sequence", "Map", "arrow", "bitvec", "TriggerGroup", "Triggers",
      "real", "regex", "u32String", "u8String", "u16String", "cpString", "string", "int",
      "bool"], isAllowedName m = true := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
      exact isAllowedName_eq_toList ▸ rfl
  exact hall n hn

/-- A known type of a context whose vocabulary holds only accepted names has an accepted name. -/
theorem vocabOk_allowed {C : LContext CoreLParams} {bt : List String} {tc : List KnownTyCon}
    (hv : VocabOk C bt tc) (hb : ∀ b ∈ bt, isAllowedName b = true)
    (htc : ∀ kc ∈ tc, isAllowedName kc.1 = true) {k : String} {n : Nat}
    (hk : C.knownTypes[k]? = some n) : isAllowedName k = true := by
  by_cases hn : n = 0
  · subst hn
    rcases hv.base k hk with h | h
    · exact hb k h
    · exact htc _ h
  · by_cases harrow : k = "arrow"
    · subst harrow
      exact isAllowedName_arrow
    · by_cases hbv : k = "bitvec"
      · subst hbv
        exact isAllowedName_eq_toList ▸ rfl
      · exact htc _ (hv.tyCon k n hk hn harrow hbv)

/-- Each type constructor that a well-kinded type names is a name that the checker accepts, in a
    context whose vocabulary holds only accepted names. -/
theorem mtyAllTyConsNames_of_wellKinded {C : LContext CoreLParams} {bt : List String}
    {tc : List KnownTyCon} (hv : VocabOk C bt tc) (hb : ∀ b ∈ bt, isAllowedName b = true)
    (htc : ∀ kc ∈ tc, isAllowedName kc.1 = true) {ty : LMonoTy}
    (hwk : ∀ ref n, (ref, n) ∈ getTypeConsArities ty → C.knownTypes[ref]? = some n) :
    mtyAllTyConsNames isAllowedName ty = true := by
  unfold mtyAllTyConsNames
  rw [List.all_eq_true]
  intro r hr
  obtain ⟨n, hn⟩ := (mem_getTypeRefs_iff ty r).mp hr
  exact vocabOk_allowed hv hb htc (hwk r n hn)

end DatatypeGen
