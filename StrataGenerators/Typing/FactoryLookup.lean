module
public import Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryProps

/-!
# Function-table lookups when functions are added

Facts about `Lambda.Factory` that its own module keeps private: adding functions to a table
succeeds exactly when the names are free, which depends only on the lookups of the table, and
the lookups after adding functions are the old lookups, then the new functions in order.
-/

namespace Lambda
open Lambda

/-- Adding a list of functions one by one to a table succeeds when it succeeds on a table with
    the same lookups, and the two results have the same lookups. -/
public theorem Factory.foldlM_tryPush_congr {T : LExprParams} [Inhabited T.Metadata]
    [Std.ToFormat T.IDMeta] :
    ∀ (l : List (LFunc T)) {F1 F2 F2' : Factory T}, (∀ n : String, F1[n]? = F2[n]?) →
      (l.foldlM (·.tryPush ·) F2 : Except Strata.Message (Factory T)) = .ok F2' →
      ∃ F1', (l.foldlM (·.tryPush ·) F1 : Except Strata.Message (Factory T)) = .ok F1' ∧
        ∀ n : String, F1'[n]? = F2'[n]?
  | [], F1, _, F2', hlookup, hok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hok
    subst hok
    exact ⟨F1, rfl, hlookup⟩
  | f :: l, F1, F2, F2', hlookup, hok => by
    simp only [List.foldlM_cons, bind, Except.bind] at hok ⊢
    cases hp : F2.tryPush f with
    | error e => rw [hp] at hok; simp only [reduceCtorEq] at hok
    | ok G2 =>
      rw [hp] at hok
      have hfresh2 : f.name.name ∉ F2 := by
        unfold FactoryG.tryPush at hp
        split at hp
        · simp only [reduceCtorEq] at hp
        · assumption
      have hfresh1 : f.name.name ∉ F1 := by
        intro hmem
        apply hfresh2
        have hsome : (F1[f.name.name]?).isSome := (FactoryG.mem_iff_getElem?_isSome F1 _).mp hmem
        exact (FactoryG.mem_iff_getElem?_isSome F2 _).mpr (by rw [← hlookup]; exact hsome)
      have hp1 : F1.tryPush f = .ok (F1.pushIfNew f) := by
        unfold FactoryG.tryPush FactoryG.pushIfNew
        simp only [hfresh1, dite_false]
      rw [hp1]
      have hG2 : G2 = F2.pushIfNew f := FactoryG.tryPush_eq_pushIfNew hp
      subst hG2
      exact Factory.foldlM_tryPush_congr l (FactoryG.lookup_pushIfNew_congr hlookup f) hok

/-- Adding a factory to two tables with the same lookups succeeds in one when it succeeds in the
    other, and the results have the same lookups. -/
public theorem Factory.addFactory_congr {T : LExprParams} [Inhabited T.Metadata]
    [Std.ToFormat T.IDMeta] {F1 F2 F2' G : Factory T} (hlookup : ∀ n : String, F1[n]? = F2[n]?)
    (h : F2.addFactory G = .ok F2') :
    ∃ F1', F1.addFactory G = .ok F1' ∧ ∀ n : String, F1'[n]? = F2'[n]? := by
  unfold FactoryG.addFactory FactoryG.tryAddAll at h ⊢
  rw [← Array.foldlM_toList] at h ⊢
  exact Factory.foldlM_tryPush_congr _ hlookup h

/-- Pushing a list of functions, skipping names already present, finds a name in the table
    first, then in the list. -/
public theorem Factory.getElem?_foldl_pushIfNew_eq {T : LExprParams} (L : List (LFunc T))
    (F : Factory T) (n : String) :
    (L.foldl FactoryG.pushIfNew F)[n]? = (F[n]?).or (L.find? (fun f => f.name.name == n)) :=
  FactoryG.getElem?_foldl_pushIfNew L F n

/-- A table holds a name exactly when some function of its array has that name. -/
public theorem Factory.mem_iff_mem_array_names {T : LExprParams} (F : Factory T) (n : String) :
    n ∈ F ↔ n ∈ F.toArray.map (·.name.name) :=
  FactoryG.mem_iff_mem_names F n

/-- A table finds a function under a name exactly when its array stores that function and the
    function has that name. -/
public theorem Factory.getElem?_eq_some_iff_mem_toArray {T : LExprParams} {F : Factory T}
    {n : String} {g : LFunc T} : F[n]? = some g ↔ g ∈ F.toArray ∧ g.name.name = n :=
  FactoryG.getElem?_eq_some_iff'

/-- A table holds a name exactly when it finds a function under that name. -/
public theorem Factory.mem_iff_getElem?_isSome_of_lookup {T : LExprParams} (F : Factory T)
    (nm : String) : nm ∈ F ↔ (F[nm]?).isSome = true :=
  FactoryG.mem_iff_getElem?_isSome F nm

/-- Adding a list of functions one by one to a table succeeds only when each function has a name
    that the table does not hold and the names of the list are distinct. -/
public theorem Factory.foldlM_tryPush_fresh {T : LExprParams} [Inhabited T.Metadata]
    [Std.ToFormat T.IDMeta] :
    ∀ (l : List (LFunc T)) {F F' : Factory T},
      (l.foldlM (·.tryPush ·) F : Except Strata.Message (Factory T)) = .ok F' →
        (∀ f ∈ l, f.name.name ∉ F) ∧ (l.map (·.name.name)).Nodup
  | [], _, _, _ => ⟨fun _ hf => absurd hf List.not_mem_nil, List.nodup_nil⟩
  | f :: l, F, F', hok => by
    simp only [List.foldlM_cons, bind, Except.bind] at hok
    cases hp : F.tryPush f with
    | error e => rw [hp] at hok; simp only [reduceCtorEq] at hok
    | ok G =>
      rw [hp] at hok
      have hpush : ∃ hf : f.name.name ∉ F, G = F.push f hf := by
        unfold FactoryG.tryPush at hp
        by_cases hmem : f.name.name ∈ F
        · simp only [hmem, dite_true, reduceCtorEq] at hp
        · simp only [hmem, dite_false, Except.ok.injEq] at hp
          exact ⟨hmem, hp.symm⟩
      obtain ⟨hf, rfl⟩ := hpush
      obtain ⟨hrest, hnodup⟩ := Factory.foldlM_tryPush_fresh l hok
      have hnotpush : ∀ g ∈ l, g.name.name ≠ f.name.name ∧ g.name.name ∉ F := by
        intro g hg
        have hgn := hrest g hg
        refine ⟨fun heq => hgn ((FactoryG.push_mem_iff F f hf _).mpr (Or.inl heq)),
          fun hgF => hgn ((FactoryG.push_mem_iff F f hf _).mpr (Or.inr hgF))⟩
      refine ⟨fun g hg => ?_, ?_⟩
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact hf
        · exact (hnotpush g hg).2
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, hnodup⟩
        rintro ⟨g, hg, hgf⟩
        exact (hnotpush g hg).1 hgf

end Lambda
