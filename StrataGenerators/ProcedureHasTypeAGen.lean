import StrataGenerators.ProcedureHasTypeAGen.Core
import StrataGenerators.ProcedureHasTypeAGen.Support
import StrataGenerators.ProcedureHasTypeAGen.MutableVars
import StrataGenerators.ProcedureHasTypeAGen.DeclTyVars
import StrataGenerators.CmdHasTypeAGenSound
import Strata.Languages.Core.Typing.Spec.ProcedureTypeSpec
import Strata.Languages.Core.Typing.Spec.TypingSpec
import Strata.Languages.Core.Typing.Props.TypingSpecProps

open Lambda LExpr RandomChoice Core Imperative TypeSpec
open StrataGenerators.Stmt StrataGenerators.Function
open StrataGenerators.AnnotFacts (genLExpr_exprWellTyped)

/-!
# Soundness and completeness of `genProcedure`

`genProcedure` (in `ProcedureHasTypeAGen/Core.lean`) generates well-typed Strata
Core procedures. This file proves it **sound** and **complete** with respect to
the `ProcHasTypeA` typing relation of `Strata.Languages.Core.Typing.Spec.ProcedureTypeSpec`.

The proof is *compositional*: it reuses `genInputs_support`/`genInputs_complete`
for the output signature, exactly as the generator of a function uses them for its inputs. It also uses
`genStmtChain_sound` and the membership of the body in the support of `genStmtChain`, for the body. The
completeness proof takes that membership as a hypothesis, and `spec_complete_chain_at` discharges it.
It also uses
`genStmtChain_mutableVars`, for the obligation about the rights to modify a variable.

## The context-alignment lemma

The one procedure-specific fact is `procBodyScopes_inout`: the body scopes of a generated
procedure (one new scope binding the inputs, the outputs and the `old` bindings of the in-out
block) agree on every lookup with the single scope the body generator starts from. That lets the
typing of the generated body discharge the procedure rule's body obligation.
-/

namespace StrataGenerators.Procedure

variable {maxStmtSeqLen : Nat} {maxPolyArity : Nat}

/-- `Map.keys` and `ListMap.keys` are word-for-word identical definitions on the
    same underlying `List (α × β)`, but they are *distinct constants*, so a bridge
    is needed to move between the statement generator (which threads `Map.keys`)
    and the procedure typing spec (which uses `proc.header.outputs.keys`, i.e.
    `ListMap.keys`). -/
theorem Map_keys_eq_ListMap_keys {α β} (m : ListMap α β) :
    Map.keys m = ListMap.keys m := by
  induction m with
  | nil => rfl
  | cons p m ih => obtain ⟨a, b⟩ := p; exact congrArg (a :: ·) ih

/-- `ListMap.keys` distributes over the append of two `ListMap` values. -/
theorem ListMap_keys_append (a b : ListMap (Identifier Unit) LMonoTy) :
    ListMap.keys (a ++ b) = ListMap.keys a ++ ListMap.keys b := by
  induction a with
  | nil => rfl
  | cons p a ih => obtain ⟨k, v⟩ := p; exact congrArg (k :: ·) ih

/-- `Map.values` and `ListMap.values` are the same traversal of the same list. -/
theorem Map_values_eq_ListMap_values {α β} (m : ListMap α β) :
    Map.values m = ListMap.values m := by
  induction m with
  | nil => rfl
  | cons p m ih => obtain ⟨a, b⟩ := p; exact congrArg (b :: ·) ih

/-- **In-out parameters.** For the three-block layout `inputs = M ++ I`,
    `outputs = M ++ O` (the shared block `M` leading both) with the three blocks
    mutually disjoint, the in-out parameters (`getInoutParams`, i.e. the inputs
    whose key is also an output key) are exactly the shared block `M`: every
    `M`-entry's key is an output key (`hM`), every `I`-entry's is not (`hI`). -/
theorem getInoutParams_inout (name : String) (tyArgs : List TyIdentifier) {lemmas : List String}
    (M I O : List ((Identifier Unit) × LMonoTy))
    (hI : ∀ p ∈ I, ((ListMap.keys (M ++ O)).contains (Prod.fst p)) = false)
    (hM : ∀ p ∈ M, ((ListMap.keys (M ++ O)).contains (Prod.fst p)) = true) :
    ({ name := ⟨name, ()⟩, typeArgs := tyArgs, inputs := M ++ I, outputs := M ++ O,
       lemmas := lemmas } : Procedure.Header).getInoutParams = M := by
  simp only [Procedure.Header.getInoutParams]
  show List.filter _ (M ++ I) = M
  have hInil : List.filter (fun p => (ListMap.keys (M ++ O)).contains p.1) I = [] :=
    List.filter_eq_nil_iff.mpr (fun p hp hpt => Bool.false_ne_true ((hI p hp).symm.trans hpt))
  rw [List.filter_append, List.filter_eq_self.mpr hM, hInil]
  simp

/-- Rotating a three-way append is a permutation. (Lean core has `perm_append_comm` for
    two; this is the three-block instance the body-scope alignment needs.) -/
theorem perm_append_rotate {α} (a b c : List α) : (a ++ b ++ c).Perm (c ++ b ++ a) := by
  have h1 : (a ++ b ++ c).Perm (c ++ (a ++ b)) := List.perm_append_comm
  have h2 : (c ++ (a ++ b)).Perm (c ++ (b ++ a)) := List.Perm.append_left _ List.perm_append_comm
  have h3 : c ++ (b ++ a) = c ++ b ++ a := by rw [List.append_assoc]
  exact h3 ▸ (h1.trans h2)

/-- Lookups in an `HMap.ofList` depend only on the *set* of bindings, provided the list is
    *functional* (any two bindings for a key agree). Both the declarative body scope
    of the specification, which is `old ++ outputs ++ inputs`, and the one of the generator, which is
    `(inputs ++ outputs ++ old).reverse`, are functional permutations of each other. They hold the same bindings
    in a different order, so a lookup in one gives the same value as a lookup in the other, and that is all that
    `TContext.Equiv` asks for. A structural equality is not available, because a scope is a hash map, and two
    hash maps that different orders of insertion build are different values. -/
theorem find?_ofList_perm_of_functional {α β} [BEq α] [LawfulBEq α] [Hashable α]
    [LawfulHashable α] {L1 L2 : List (α × β)} (hperm : L1.Perm L2)
    (hfun : ∀ (k : α) (v1 v2 : β), (k, v1) ∈ L1 → (k, v2) ∈ L1 → v1 = v2) (k : α) :
    Strata.Util.HMap.find? (Strata.Util.HMap.ofList L1) k
      = Strata.Util.HMap.find? (Strata.Util.HMap.ofList L2) k := by
  -- `find?` on `ofList` is `lookup` on the reversed list.
  have hrev : ∀ (L : List (α × β)),
      Strata.Util.HMap.find? (Strata.Util.HMap.ofList L) k = L.reverse.lookup k := by
    intro L
    have h := Freshening.find?_ofList_reverse L.reverse k
    rwa [List.reverse_reverse] at h
  -- A key that occurs at all has *some* binding.
  have hsome : ∀ (l : List (α × β)) (v : β), (k, v) ∈ l → ∃ w, l.lookup k = some w := by
    intro l v hv
    induction l with
    | nil => cases hv
    | cons p rest ih =>
      obtain ⟨a, b⟩ := p
      by_cases hk : k = a
      · exact ⟨b, by simp [hk]⟩
      · rcases List.mem_cons.mp hv with heq | hv'
        · exact absurd (congrArg Prod.fst heq) hk
        · obtain ⟨w, hw⟩ := ih hv'
          exact ⟨w, by
            simp only [List.lookup_cons, show (k == a) = false from by simp [hk], hw]⟩
  have hmem1 : ∀ v, (k, v) ∈ L2 → (k, v) ∈ L1 := fun v hv => hperm.mem_iff.mpr hv
  have hmem2 : ∀ v, (k, v) ∈ L1 → (k, v) ∈ L2 := fun v hv => hperm.mem_iff.mp hv
  rw [hrev L1, hrev L2]
  rcases h1 : L1.reverse.lookup k with _ | v1
  · rcases h2 : L2.reverse.lookup k with _ | v2
    · rfl
    · exfalso
      have hv2 : (k, v2) ∈ L1 :=
        hmem1 v2 (List.mem_reverse.mp (Freshening.lookup_mem _ _ _ h2))
      obtain ⟨w, hw⟩ := hsome L1.reverse v2 (List.mem_reverse.mpr hv2)
      rw [h1] at hw; exact absurd hw (by simp)
  · have hv1 : (k, v1) ∈ L1 := List.mem_reverse.mp (Freshening.lookup_mem _ _ _ h1)
    obtain ⟨w, hw⟩ := hsome L2.reverse v1 (List.mem_reverse.mpr (hmem2 v1 hv1))
    rw [hw]
    have hvw : (k, w) ∈ L1 :=
      hmem1 w (List.mem_reverse.mp (Freshening.lookup_mem _ _ _ hw))
    exact congrArg some (hfun k v1 w hv1 hvw)

/-- Mapping over an appended `ListMap` maps each part. -/
theorem listMap_map_append {α β γ : Type} (f : α × β → γ) (l₁ l₂ : ListMap α β) :
    List.map f (l₁ ++ l₂) = List.map f l₁ ++ List.map f l₂ :=
  List.map_append

/-- **Context alignment (in-out).** Take a procedure whose inputs are `M ++ I` and whose outputs
    are `M ++ O`, where the keys of `M` are output keys and no key of `I` is, so that `M` is its
    in-out block. Over an empty ambient stack, its body scopes agree on every lookup with the
    single scope `procToTCtx` builds from `inputs ++ outputs ++ old M`, when that list binds each
    key to one type. -/
theorem procBodyScopes_inout (name : String) (tyArgs : List TyIdentifier) {lemmas : List String}
    (M I O : List ((Identifier Unit) × LMonoTy))
    (hI : ∀ p ∈ I, ((ListMap.keys (M ++ O)).contains (Prod.fst p)) = false)
    (hM : ∀ p ∈ M, ((ListMap.keys (M ++ O)).contains (Prod.fst p)) = true)
    (hfun : Map.Functional
      (M ++ I ++ (M ++ O) ++ M.map (fun p => (CoreIdent.mkOld p.1.name, p.2))))
    (pre post : ListMap CoreLabel Procedure.Check) (body : Procedure.Body) :
    Strata.Util.HMaps.Equiv
      (procBodyScopes []
        { header := { name := ⟨name, ()⟩, typeArgs := tyArgs, inputs := M ++ I,
                      outputs := M ++ O, lemmas := lemmas },
          spec := { preconditions := pre, postconditions := post },
          body := body })
      (procToTCtx
        (M ++ I ++ (M ++ O) ++ M.map (fun p => (CoreIdent.mkOld p.1.name, p.2)))).types := by
  have hperm :
      (((M ++ I ++ (M ++ O) ++ M.map (fun p => (CoreIdent.mkOld p.1.name, p.2))).map
          (fun p => (p.1, LTy.forAll [] p.2))).reverse).Perm
      ((M.map (fun p => (CoreIdent.mkOld p.1.name, p.2)) ++ (M ++ O) ++ (M ++ I)).map
          (fun q => (q.1, LTy.forAll [] q.2))) :=
    (List.reverse_perm _).trans ((perm_append_rotate _ _ _).map _)
  have hfun' : ∀ (k : Identifier Unit) (v1 v2 : LTy),
      (k, v1) ∈ (((M ++ I ++ (M ++ O) ++ M.map (fun p => (CoreIdent.mkOld p.1.name, p.2))).map
          (fun p => (p.1, LTy.forAll [] p.2))).reverse) →
      (k, v2) ∈ (((M ++ I ++ (M ++ O) ++ M.map (fun p => (CoreIdent.mkOld p.1.name, p.2))).map
          (fun p => (p.1, LTy.forAll [] p.2))).reverse) → v1 = v2 := by
    intro k v1 v2 h1 h2
    rw [List.mem_reverse] at h1 h2
    obtain ⟨p1, hp1, hpe1⟩ := List.mem_map.mp h1
    obtain ⟨p2, hp2, hpe2⟩ := List.mem_map.mp h2
    simp only [Prod.mk.injEq] at hpe1 hpe2
    obtain ⟨hk1, hv1⟩ := hpe1
    obtain ⟨hk2, hv2⟩ := hpe2
    rw [← hv1, ← hv2,
      hfun k p1.2 p2.2 (by rw [← hk1]; exact hp1) (by rw [← hk2]; exact hp2)]
  rw [show procBodyScopes []
        { header := { name := ⟨name, ()⟩, typeArgs := tyArgs, inputs := M ++ I,
                      outputs := M ++ O, lemmas := lemmas },
          spec := { preconditions := pre, postconditions := post },
          body := body }
      = [Strata.Util.HMap.ofList
          ((M.map (fun p => (CoreIdent.mkOld p.1.name, p.2)) ++ (M ++ O) ++ (M ++ I)).map
            (fun q => (q.1, LTy.forAll [] q.2)))] from by
    simp only [procBodyScopes, Strata.Util.HMaps.push, formalsScope,
      getInoutParams_inout name tyArgs M I O hI hM]
    rfl]
  exact ⟨fun k => (find?_ofList_perm_of_functional hperm hfun' k).symm, True.intro⟩

-- ── Facts about `disjointInputs` ──────────────────────────────────────────

/-- After removing every input whose key collides with an output, no surviving
    input has an output key: filtering `disjointInputs ins outs` by output-key
    membership yields the empty list. This is the disjointness the body-context
    alignment needs (`getInoutParams = []`). -/
theorem disjointInputs_disjoint (ins outs : ListMap (Identifier Unit) LMonoTy) :
    ((disjointInputs ins outs).filter fun p => (ListMap.keys outs).contains p.1) = [] := by
  refine List.filter_eq_nil_iff.mpr fun p hp => ?_
  have hp2 := (List.mem_filter.mp hp).2
  simpa only [Bool.not_eq_true', Bool.not_eq_false, Bool.not_eq_true] using hp2

/-- A surviving key of `disjointInputs ins outs` is never an output key. -/
theorem disjointInputs_key_not_output (ins outs : ListMap (Identifier Unit) LMonoTy)
    (k : Identifier Unit) (hk : k ∈ ListMap.keys (disjointInputs ins outs)) :
    k ∉ ListMap.keys outs := by
  rw [ListMap.keys_eq_map_fst (disjointInputs ins outs)] at hk
  obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hk
  have hp2 := (List.mem_filter.mp hp_mem).2
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hp2
  exact hp2

/-- **Idempotence of `disjointInputs`.** When `X`'s keys are already disjoint from
    `Y`'s, filtering `X` by `Y`-key membership removes nothing: `disjointInputs X Y
    = X`. This is the completeness-side witness that a decomposed procedure's
    input-only / output-only blocks survive the generator's disjointness filters
    unchanged. -/
theorem disjointInputs_eq_self (X Y : ListMap (Identifier Unit) LMonoTy)
    (h : ∀ k ∈ ListMap.keys X, k ∉ ListMap.keys Y) : disjointInputs X Y = X := by
  simp only [disjointInputs]
  apply List.filter_eq_self.mpr
  intro p hp
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
  rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  intro hmem
  exact h p.1 (by rw [ListMap.keys_eq_map_fst]; exact List.mem_map.mpr ⟨p, hp, rfl⟩) hmem

/-- `disjointInputs ins outs` is a *sublist* of `ins`, because it removes an entry only. Therefore each property
    that is closed under a sublist holds for it if it holds for `ins`. Two such properties are that the keys are
    distinct, and that each value is reachable. -/
theorem disjointInputs_sublist (ins outs : ListMap (Identifier Unit) LMonoTy) :
    List.Sublist (disjointInputs ins outs) ins :=
  List.filter_sublist

/-- The keys of `disjointInputs ins outs` are a sublist of `ins`'s keys. -/
theorem disjointInputs_keys_sublist (ins outs : ListMap (Identifier Unit) LMonoTy) :
    List.Sublist (ListMap.keys (disjointInputs ins outs)) (ListMap.keys ins) := by
  rw [ListMap.keys_eq_map_fst, ListMap.keys_eq_map_fst]
  exact (disjointInputs_sublist ins outs).map _

/-- `disjointInputs ins outs`'s keys are `Nodup` whenever `ins`'s keys are. -/
theorem disjointInputs_keys_nodup (ins outs : ListMap (Identifier Unit) LMonoTy)
    (h : (ListMap.keys ins).Nodup) : (ListMap.keys (disjointInputs ins outs)).Nodup :=
  (disjointInputs_keys_sublist ins outs).nodup h

/-- Every value of `disjointInputs ins outs` is a value of `ins`. -/
theorem disjointInputs_values_mem (ins outs : ListMap (Identifier Unit) LMonoTy)
    (ty : LMonoTy) (h : ty ∈ (disjointInputs ins outs).values) : ty ∈ ins.values := by
  rw [ListMap.values_eq_map_snd] at h ⊢
  exact (disjointInputs_sublist ins outs).map _ |>.subset h

/-- `Map.keys` distributes over append. -/
theorem Map_keys_append (m₁ m₂ : Map (Identifier Unit) LMonoTy) :
    Map.keys (m₁ ++ m₂) = Map.keys m₁ ++ Map.keys m₂ :=
  Map.keys_append m₁ m₂

/-- **The write-target containment.** A mutable key of `inputs ++ outputs` under
    the immutable set `inputs.keys` is always an *output* key. (A mutable key is a
    key of `inputs ++ outputs` that is not among `inputs.keys`; since the keys of
    the append split as `inputs.keys ++ outputs.keys`, dropping the input keys
    leaves exactly the output keys. That fact is what turns the invariant of `genStmtChain_mutableVars`, which
    is about the writable part of a context, into the obligation `ProcHasType'.modRights`, and it needs **no**
    hypothesis about disjointness. -/
theorem mem_writable_append_keys (ins outs : Map (Identifier Unit) LMonoTy)
    (immutableVars : List (Identifier Unit)) (hro : immutableVars = Map.keys ins)
    (k : Identifier Unit)
    (hk : k ∈ Map.keys (VarCtx.writable immutableVars (ins ++ outs))) :
    k ∈ Map.keys outs := by
  subst hro
  rw [mem_writable_keys_iff, Map_keys_append] at hk
  obtain ⟨hk_app, hk_ro⟩ := hk
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hk_ro
  rcases List.mem_append.mp hk_app with h | h
  · exact absurd h hk_ro
  · exact h

/-- **The in-out write-target containment.** For the body seed `M ++ I ++ B ++ C` under the
    immutable set `I.keys ++ C.keys`, every mutable key is a key of `B` when every key of `M` is
    one. A mutable key is a key of the seed that is neither a key of `I` nor a key of `C`, so it is
    a key of `M` or of `B`. At the instance where `M` is the in-out block, `I` the input-only
    block, `B` the outputs, which start with `M`, and `C` the old variables, this lemma says that
    each variable that the body modifies is an *output* key, and it therefore discharges
    `modRights`. No disjointness hypothesis is needed. -/
theorem mem_writable_seed_keys (M I B C : Map (Identifier Unit) LMonoTy)
    (immutableVars : List (Identifier Unit))
    (hro : immutableVars = Map.keys I ++ Map.keys C)
    (hMB : ∀ k ∈ Map.keys M, k ∈ Map.keys B)
    (k : Identifier Unit)
    (hk : k ∈ Map.keys (VarCtx.writable immutableVars (M ++ I ++ B ++ C))) :
    k ∈ Map.keys B := by
  subst hro
  rw [mem_writable_keys_iff, Map_keys_append, Map_keys_append, Map_keys_append] at hk
  obtain ⟨hk_app, hk_ro⟩ := hk
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, List.mem_append] at hk_ro
  simp only [List.mem_append] at hk_app
  rcases hk_app with ((hM | hI) | hB) | hC
  · exact hMB k hM
  · exact absurd (Or.inl hI) hk_ro
  · exact hB
  · exact absurd (Or.inr hC) hk_ro

-- ── Functionality of the in-out body seed ─────────────────────────────────

/-- `oldVars` only renames keys, so it has exactly `M`'s types. -/
theorem oldVars_values (M : ListMap (Identifier Unit) LMonoTy) :
    (oldVars M).values = M.values := by
  induction M with
  | nil => rfl
  | cons p M ih =>
    obtain ⟨a, b⟩ := p
    simp only [oldVars, List.map_cons, ListMap.values]
    rw [show ListMap.values (List.map (fun x => (CoreIdent.mkOld x.fst.name, x.snd)) M)
          = ListMap.values M from ih]

/-- The name `CoreIdent.mkOld s` contains a space. -/
theorem mkOld_name_space (s : String) : ' ' ∈ (CoreIdent.mkOld s).name.toList := by
  simp only [CoreIdent.mkOld, CoreIdent.oldStr, String.toList_append]
  exact List.mem_append_left _ (by decide)

/-- Every key of `oldVars M` contains a space (`CoreIdent.mkOld` prefixes
    `"old "`). This is the fact that keeps `oldVars M` key-disjoint from the
    space-free generated parameter names of `M`/`I`/`O`. -/
theorem oldVars_key_space (M : ListMap (Identifier Unit) LMonoTy)
    (k : Identifier Unit) (hk : k ∈ Map.keys (oldVars M)) : ' ' ∈ k.name.toList := by
  rw [Map.keys_eq_map_fst (oldVars M)] at hk
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  exact mkOld_name_space _

/-- The keys of `oldVars M` are `Nodup` whenever `M`'s keys are: `CoreIdent.mkOld`
    composed with `.name` is injective (a `Unit`-tagged identifier is determined by
    its name, and `mkOld` is injective on strings), so mapping over the `Nodup`
    key list preserves `Nodup`. -/
theorem oldVars_keys_nodup (M : ListMap (Identifier Unit) LMonoTy)
    (hM : (Map.keys M).Nodup) : (Map.keys (oldVars M)).Nodup := by
  rw [Map.keys_eq_map_fst (oldVars M)]
  rw [Map.keys_eq_map_fst M] at hM
  -- `(oldVars M).keys = M.map (fun p => mkOld p.1.name)`, which factors through
  -- `M.keys = M.map Prod.fst` by an injective post-map.
  have hmap : ∀ L : List ((Identifier Unit) × LMonoTy), List.map Prod.fst (oldVars L) =
      (List.map Prod.fst L).map (fun id : Identifier Unit => CoreIdent.mkOld id.name) := by
    intro L
    induction L with
    | nil => rfl
    | cons p L ih => obtain ⟨a, b⟩ := p; exact congrArg (CoreIdent.mkOld a.name :: ·) ih
  rw [hmap M]
  apply hM.map
  intro a b hab
  simp only [CoreIdent.mkOld, CoreIdent.oldStr, Identifier.mk.injEq,
    String.append_right_inj] at hab
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  cases a2; cases b2
  simp_all

/-- Two maps whose *keys* come from disjoint classes of characters share no key. One class holds no space, and
    the other holds a space in each name. Therefore the append of the two maps is functional whenever each half
    is functional. That is how the map of the old variables, whose keys hold a space, composes with the
    generated signature, whose keys hold no space. -/
theorem functional_append_of_space_disjoint
    (m₁ m₂ : Map (Identifier Unit) LMonoTy)
    (h₁ : Map.Functional m₁) (h₂ : Map.Functional m₂)
    (hs₁ : ∀ k ∈ Map.keys m₁, ' ' ∉ k.name.toList)
    (hs₂ : ∀ k ∈ Map.keys m₂, ' ' ∈ k.name.toList) :
    Map.Functional (m₁ ++ m₂) :=
  Map.functional_append m₁ m₂ h₁ h₂ (by
    intro x v₁ v₂ hx₁ hx₂
    exact absurd (hs₂ x (Map.mem_keys_of_mem m₂ x v₂ hx₂))
      (hs₁ x (Map.mem_keys_of_mem m₁ x v₁ hx₁)))

/-- **Functionality of the signature.** With distinct keys in `M ++ I` and in `M ++ O`, the shared
    block `M` leading both and `I`, `O` sharing no key with the other side, the inputs followed by
    the outputs bind each key to a single type. -/
theorem sig_functional
    (M I O : ListMap (Identifier Unit) LMonoTy)
    (hMnodup : (Map.keys M).Nodup)
    (hInNodup : (Map.keys (M ++ I)).Nodup)
    (hOutNodup : (Map.keys (M ++ O)).Nodup)
    (hI_notMO : ∀ k ∈ Map.keys I, k ∉ Map.keys (M ++ O))
    (hO_notMI : ∀ k ∈ Map.keys O, k ∉ Map.keys (M ++ I)) :
    Map.Functional (M ++ I ++ (M ++ O)) := by
  have hInFun : Map.Functional (M ++ I) := Map.functional_of_nodup _ hInNodup
  have hOutFun : Map.Functional (M ++ O) := Map.functional_of_nodup _ hOutNodup
  have hMFun : Map.Functional M := Map.functional_of_nodup _ hMnodup
  -- The two signature halves agree on shared keys.
  have hagree : ∀ (x : Identifier Unit) (v₁ v₂ : LMonoTy),
      List.Mem (x, v₁) (M ++ I) → List.Mem (x, v₂) (M ++ O) → v₁ = v₂ := by
    intro x v₁ v₂ hx₁ hx₂
    -- `x` is a key of `M ++ O`, so it is not an `I`-key ⇒ `(x,v₁) ∈ M`.
    have hxMO : x ∈ Map.keys (M ++ O) := Map.mem_keys_of_mem _ x v₂ hx₂
    have hxnI : x ∉ Map.keys I := fun hI => hI_notMO x hI hxMO
    have hm₁ : List.Mem (x, v₁) M := Map.mem_left_of_append_not_mem_keys M I x v₁ hx₁ hxnI
    -- `x` is a key of `M ++ I`, so it is not an `O`-key ⇒ `(x,v₂) ∈ M`.
    have hxMI : x ∈ Map.keys (M ++ I) := Map.mem_keys_of_mem _ x v₁ hx₁
    have hxnO : x ∉ Map.keys O := fun hO => hO_notMI x hO hxMI
    have hm₂ : List.Mem (x, v₂) M := Map.mem_left_of_append_not_mem_keys M O x v₂ hx₂ hxnO
    exact hMFun x v₁ v₂ hm₁ hm₂
  exact Map.functional_append (M ++ I) (M ++ O) hInFun hOutFun hagree

/-- **Functionality of the in-out body seed.** The seed `(M ++ I) ++ (M ++ O) ++
    oldVars M` is functional: the two signature halves `M ++ I` and `M ++ O` each
    have distinct keys, and each of them is therefore functional. They also agree at a shared key.
    A key of both halves is not a key of the input-only block, which is disjoint from the outputs,
    and it is not a key of the output-only block, which is disjoint from the inputs. Therefore
    both entries come from the shared block `M`, where `Nodup` forces equality; and `oldVars M`'s
    space-containing keys are disjoint from the space-free generated names of `M`/`I`/`O`. -/
theorem seed_functional
    (M I O : ListMap (Identifier Unit) LMonoTy)
    (hMnodup : (Map.keys M).Nodup)
    (hInNodup : (Map.keys (M ++ I)).Nodup)
    (hOutNodup : (Map.keys (M ++ O)).Nodup)
    -- `I` shares no key with `M ++ O`, `O` shares no key with `M ++ I`:
    (hI_notMO : ∀ k ∈ Map.keys I, k ∉ Map.keys (M ++ O))
    (hO_notMI : ∀ k ∈ Map.keys O, k ∉ Map.keys (M ++ I))
    -- keys of M, I, O are space-free; keys of oldVars M contain a space:
    (hMs : ∀ k ∈ Map.keys M, ' ' ∉ k.name.toList)
    (hIs : ∀ k ∈ Map.keys I, ' ' ∉ k.name.toList)
    (hOs : ∀ k ∈ Map.keys O, ' ' ∉ k.name.toList) :
    Map.Functional (M ++ I ++ (M ++ O) ++ oldVars M) := by
  have hSigFun : Map.Functional (M ++ I ++ (M ++ O)) :=
    sig_functional M I O hMnodup hInNodup hOutNodup hI_notMO hO_notMI
  -- The signature keys are all space-free.
  have hSigSpace : ∀ k ∈ Map.keys (M ++ I ++ (M ++ O)), ' ' ∉ k.name.toList := by
    intro k hk
    rw [show Map.keys (M ++ I ++ (M ++ O)) = Map.keys (M ++ I) ++ Map.keys (M ++ O)
          from Map.keys_append _ _, List.mem_append] at hk
    rcases hk with h | h
    · rw [show Map.keys (M ++ I) = Map.keys M ++ Map.keys I from Map.keys_append _ _,
          List.mem_append] at h
      rcases h with h | h
      · exact hMs k h
      · exact hIs k h
    · rw [show Map.keys (M ++ O) = Map.keys M ++ Map.keys O from Map.keys_append _ _,
          List.mem_append] at h
      rcases h with h | h
      · exact hMs k h
      · exact hOs k h
  exact functional_append_of_space_disjoint (M ++ I ++ (M ++ O)) (oldVars M)
    hSigFun (Map.functional_of_nodup _ (oldVars_keys_nodup M hMnodup)) hSigSpace
    (oldVars_key_space M)

-- ── Support / completeness of `genChecks` ─────────────────────────────────

/-- The `mapM` inside `genChecks` produces a `ListMap` whose every value's `expr`
    is in the support of `genLExpr … .bool`. -/
theorem mapM_genChecks_values (fctx : FVarCtx) (octx : OpCtx) (tvars : List TyIdentifier) (depth : Nat)
    (labels : List CoreLabel) (m : ListMap CoreLabel Procedure.Check) (pctx : PolyOpCtx := [])
    (hm : m ∈ SPMF.support
      (labels.mapM (m := SPMF) (fun l => do
        let e ← genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) fctx octx pctx tvars []
            depth .bool
        pure (l, ({ expr := e } : Procedure.Check))))) :
    ∀ c ∈ m.values,
      c.expr ∈ SPMF.support (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) fctx octx pctx
          tvars [] depth .bool) := by
  induction labels generalizing m with
  | nil =>
    obtain rfl := SPMF.mem_support_pure_iff.mp hm
    exact nofun
  | cons l ls ih =>
    revert m; show IsSoundFor _ _
    refine IsSoundFor.iff_obs.mpr ?_
    rw [List.mapM_cons]
    walk [IsSoundFor.obs ih,
      (isSoundFor_self_support (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) fctx octx pctx
          tvars [] depth .bool)).obs]
    aesop (add norm simp ListMap.values)

/-- Membership in `genChecks octx tvars depth`: every clause's `expr` is a `bool` expression
    reachable by `genLExpr`. -/
theorem genChecks_support (fctx : FVarCtx) (octx : OpCtx) (tvars : List TyIdentifier) (depth : Nat)
    (m : ListMap CoreLabel Procedure.Check) (pctx : PolyOpCtx := [])
    (hm : m ∈ SPMF.support (genChecks (G := SPMF) (maxPolyArity := maxPolyArity) fctx octx tvars
        depth pctx)) :
    ∀ c ∈ m.values,
      c.expr ∈ SPMF.support (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) fctx octx pctx
          tvars [] depth .bool) := by
  unfold genChecks at hm
  obtain ⟨labels, _, hm⟩ := mem_support_bind_iff.mp hm
  exact mapM_genChecks_values fctx octx tvars depth labels m pctx hm

/-- Reverse of `mapM_genChecks_values`: a `ListMap` of checks whose every `expr`
    is reachable by `genLExpr … .bool` is in the support
    of the `mapM` inside `genChecks`, run over its own keys. -/
theorem mapM_genChecks_complete (fctx : FVarCtx) (octx : OpCtx) (tvars : List TyIdentifier) (depth : Nat) {pctx : PolyOpCtx}
    (m : ListMap CoreLabel Procedure.Check)
    (hattr : ∀ c ∈ m.values, c.attr = .Default)
    (hmd : ∀ c ∈ m.values, c.md = #[])
    (hvals : ∀ c ∈ m.values, c.expr ∈ SPMF.support (genLExpr (G := SPMF)
        (maxPolyArity := maxPolyArity) fctx octx pctx tvars [] depth .bool)) :
    m ∈ SPMF.support
      (m.keys.mapM (m := SPMF) (fun l => do
        let e ← genLExpr (G := SPMF) (maxPolyArity := maxPolyArity) fctx octx pctx tvars []
            depth .bool
        pure (l, ({ expr := e } : Procedure.Check)))) := by
  induction m with
  | nil => exact SPMF.mem_support_pure_iff.mpr rfl
  | cons p rest ih =>
    -- The head check is `{ expr := c.expr }`, which is `c` because its `attr`/`md` are at defaults.
    obtain ⟨l, ⟨e, a, md⟩⟩ := p
    simp only [ListMap.values, List.mem_cons, forall_eq_or_imp] at hattr hmd hvals
    obtain ⟨rfl, hattr⟩ := hattr; obtain ⟨rfl, hmd⟩ := hmd
    rw [ListMap.keys, List.mapM_cons]; refine SPMF.mem_support_iff_may.mpr ?_; walk
    exact ⟨_, hvals.1, _, ih hattr hmd hvals.2, rfl⟩

/-- Completeness of `genChecks`: a check `ListMap` whose labels' names are
    reachable by `genNameList`, whose clauses are all default-`attr`/empty-`md`,
    and whose every `expr` is reachable by `genLExpr … .bool`, is in the support of
    `genChecks`. -/
theorem genChecks_complete (fctx : FVarCtx) (octx : OpCtx) (tvars : List TyIdentifier) (depth : Nat) {pctx : PolyOpCtx}
    (m : ListMap CoreLabel Procedure.Check)
    (hlabels : m.keys ∈ SPMF.support (genNameList (G := SPMF) depth))
    (hattr : ∀ c ∈ m.values, c.attr = .Default)
    (hmd : ∀ c ∈ m.values, c.md = #[])
    (hvals : ∀ c ∈ m.values, c.expr ∈ SPMF.support (genLExpr (G := SPMF)
        (maxPolyArity := maxPolyArity) fctx octx pctx tvars [] depth .bool)) :
    m ∈ SPMF.support (genChecks (G := SPMF) (maxPolyArity := maxPolyArity) fctx octx tvars depth
        pctx) := by
  unfold genChecks
  exact mem_support_bind_iff.mpr
    ⟨m.keys, hlabels, mapM_genChecks_complete fctx octx tvars depth m hattr hmd hvals⟩

-- ── Context irrelevance of function typing ───────────────────────────────

-- ── Formal parameters ────────────────────────────────────────────────────

/-- A signature drawn by `genInputs` has distinct keys, types that `genLMonoTy` reaches, and keys
    without a space. -/
theorem genInputs_block_support (tvars : List TyIdentifier)
    (size : Nat) (raw : ListMap (Identifier Unit) LMonoTy)
    (hraw : raw ∈ SPMF.support
      (genInputs (G := SPMF) (genLMonoTy (G := SPMF) tvars size) size)) :
    (ListMap.keys raw).Nodup ∧
    (∀ ty ∈ raw.values, ty ∈ SPMF.support (genLMonoTy (G := SPMF) tvars size)) ∧
    (∀ k ∈ ListMap.keys raw, ' ' ∉ k.name.toList) := by
  obtain ⟨hnodup, hvals⟩ := genInputs_support _ size raw hraw
  exact ⟨hnodup, hvals, fun k hk => genInputs_key_no_space _ size raw hraw k hk⟩

-- ── Soundness ────────────────────────────────────────────────────────────

/-- The scope of the generator for a signature with distinct keys agrees on every lookup with the
    single scope that binds each entry of the signature at its type. -/
theorem procToTCtx_find_eq_ofList (sig : ListMap (Identifier Unit) LMonoTy)
    (hnd : (Map.keys sig).Nodup) (k : Identifier Unit) :
    (procToTCtx sig).types.find? k =
      Strata.Util.HMaps.find?
        [Strata.Util.HMap.ofList (sig.map (fun p => (p.1, LTy.forAll [] p.2)))] k := by
  have hfun := Map.functional_of_nodup sig hnd
  show Strata.Util.HMaps.find? [_] k = _
  rw [Strata.Util.HMaps.find?_single_scope, Strata.Util.HMaps.find?_single_scope]
  refine find?_ofList_perm_of_functional (List.reverse_perm _) ?_ k
  intro x v1 v2 h1 h2
  obtain ⟨⟨a1, t1⟩, hp1, hpe1⟩ := List.mem_map.mp (List.mem_reverse.mp h1)
  obtain ⟨⟨a2, t2⟩, hp2, hpe2⟩ := List.mem_map.mp (List.mem_reverse.mp h2)
  simp only [Prod.mk.injEq] at hpe1 hpe2
  obtain ⟨rfl, rfl⟩ := hpe1
  obtain ⟨rfl, rfl⟩ := hpe2
  rw [hfun a2 t1 t2 hp1 hp2]

/-- For the generator's three blocks, no input-only key is an output key, and the in-out block is
    exactly the part of the inputs whose key is an output key. -/
theorem blocks_inout_conditions (M I O : ListMap (Identifier Unit) LMonoTy)
    (hIdisj : ∀ k ∈ ListMap.keys I, k ∉ ListMap.keys M)
    (hOdisj : ∀ k ∈ ListMap.keys O, k ∉ ListMap.keys (M ++ I)) :
    (∀ k ∈ Map.keys I, k ∉ Map.keys (M ++ O)) ∧
    (∀ p, List.Mem p I → ((ListMap.keys (M ++ O)).contains (Prod.fst p)) = false) ∧
    (∀ p, List.Mem p M → ((ListMap.keys (M ++ O)).contains (Prod.fst p)) = true) := by
  have hka : ∀ A B : ListMap (Identifier Unit) LMonoTy,
      Map.keys (A ++ B) = Map.keys A ++ Map.keys B := fun A B => Map_keys_append A B
  have hI_notMO : ∀ k ∈ Map.keys I, k ∉ Map.keys (M ++ O) := by
    intro k hk hkMO
    rw [hka] at hkMO
    rcases List.mem_append.mp hkMO with h | h
    · exact hIdisj k (by rwa [← Map_keys_eq_ListMap_keys]) (by rwa [← Map_keys_eq_ListMap_keys])
    · refine hOdisj k (by rwa [← Map_keys_eq_ListMap_keys]) ?_
      rw [← Map_keys_eq_ListMap_keys, hka]
      exact List.mem_append_right _ hk
  refine ⟨hI_notMO, ?_, ?_⟩
  · rintro ⟨a, b⟩ hp
    rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, ← Map_keys_eq_ListMap_keys]
    exact hI_notMO a (Map.mem_keys_of_mem I a b hp)
  · rintro ⟨a, b⟩ hp
    rw [List.contains_iff_mem, ← Map_keys_eq_ListMap_keys, hka]
    exact List.mem_append_left _ (Map.mem_keys_of_mem M a b hp)

/-- For a procedure header whose signature has the generator's three blocks, the in-out
    parameters are the shared block. -/
theorem getInoutParams_of_blocks (h : Procedure.Header) (M I O : ListMap (Identifier Unit) LMonoTy)
    (hIn : h.inputs = M ++ I) (hOut : h.outputs = M ++ O)
    (hIdisj : ∀ k ∈ ListMap.keys I, k ∉ ListMap.keys M)
    (hOdisj : ∀ k ∈ ListMap.keys O, k ∉ ListMap.keys (M ++ I)) :
    h.getInoutParams = M := by
  obtain ⟨_, hI, hM⟩ := blocks_inout_conditions M I O hIdisj hOdisj
  obtain ⟨name, tyArgs, inputs, outputs, lemmas⟩ := h
  simp only at hIn hOut
  subst hIn hOut
  exact getInoutParams_inout name.name tyArgs (lemmas := lemmas) M I O hI hM

/-- For a procedure whose signature has the generator's three blocks, the scope of its
    preconditions agrees with the flat context of its inputs, and the scope of its postconditions
    and body agrees with the flat context of its inputs, its outputs and the saved starting values
    of its in-out block. -/
theorem procScopes_equiv_of_blocks {P : Program} {C : LContext CoreLParams} {proc : Procedure}
    (M I O : ListMap (Identifier Unit) LMonoTy) (hpw : ProcWellTyped P C [] proc)
    (hIn : proc.header.inputs = M ++ I) (hOut : proc.header.outputs = M ++ O)
    (hIdisj : ∀ k ∈ ListMap.keys I, k ∉ ListMap.keys M)
    (hOdisj : ∀ k ∈ ListMap.keys O, k ∉ ListMap.keys (M ++ I)) :
    Strata.Util.HMaps.Equiv (procInputScopes [] proc) (procToTCtx (M ++ I)).types ∧
    Strata.Util.HMaps.Equiv (procBodyScopes [] proc)
      (procToTCtx (M ++ I ++ (M ++ O) ++ oldVars M)).types := by
  obtain ⟨⟨name, tyArgs, inputs, outputs, lemmas⟩, ⟨pre, post⟩, body⟩ := proc
  simp only at hIn hOut
  subst hIn hOut
  have hka : ∀ A B : ListMap (Identifier Unit) LMonoTy,
      Map.keys (A ++ B) = Map.keys A ++ Map.keys B := fun A B => Map_keys_append A B
  have hInNodup : (Map.keys (M ++ I)).Nodup := by
    rw [Map_keys_eq_ListMap_keys]; exact hpw.inputsNodup
  have hOutNodup : (Map.keys (M ++ O)).Nodup := by
    rw [Map_keys_eq_ListMap_keys]; exact hpw.outputsNodup
  have hMnodup : (Map.keys M).Nodup := by
    rw [hka] at hInNodup
    exact (List.nodup_append.mp hInNodup).1
  have hOk : ∀ k ∈ Map.keys O, k ∉ Map.keys (M ++ I) := by
    simpa only [Map_keys_eq_ListMap_keys] using hOdisj
  obtain ⟨hI_notMO, hI, hM⟩ := blocks_inout_conditions M I O hIdisj hOdisj
  have hsig := sig_functional M I O hMnodup hInNodup hOutNodup hI_notMO hOk
  have hinout := getInoutParams_of_blocks
    { name := name, typeArgs := tyArgs, inputs := M ++ I, outputs := M ++ O, lemmas := lemmas }
    M I O rfl rfl hIdisj hOdisj
  have hfresh := hpw.oldNamesFresh.inout
  rw [hinout] at hfresh
  have hfun : Map.Functional (M ++ I ++ (M ++ O) ++ oldVars M) := by
    refine Map.functional_append _ _ hsig
      (Map.functional_of_nodup _ (oldVars_keys_nodup M hMnodup)) ?_
    intro x v₁ v₂ hx₁ hx₂
    exfalso
    have hxo : x ∈ Map.keys (oldVars M) := Map.mem_keys_of_mem _ x v₂ hx₂
    have hxs : x ∈ Map.keys (M ++ I ++ (M ++ O)) := Map.mem_keys_of_mem _ x v₁ hx₁
    rw [Map.keys_eq_map_fst (oldVars M)] at hxo
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxo
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨a, b⟩ := p
    refine hfresh a (by rw [← Map_keys_eq_ListMap_keys]; exact Map.mem_keys_of_mem M a b hp) ?_
    rw [hka, hka, hka] at hxs
    simp only [Map_keys_eq_ListMap_keys, ListMap_keys_append, List.mem_append] at hxs ⊢
    tauto
  have heq := procBodyScopes_inout name.name tyArgs (lemmas := lemmas) M I O hI hM hfun
    pre post body
  refine ⟨⟨fun k => ?_, True.intro⟩, heq⟩
  have hfind := procToTCtx_find_eq_ofList _ hInNodup k
  have hlhs : (procToTCtx (M ++ I)).types.find? k
      = (Strata.Util.HMap.ofList (Map.fmap (fun mty => LTy.forAll [] mty) (M ++ I)).reverse).find?
          k :=
    Strata.Util.HMaps.find?_single_scope _ _
  rw [hlhs, Strata.Util.HMaps.find?_single_scope] at hfind
  exact hfind.symm


/-- The outputs of a procedure that `genProcedure` draws have distinct names: the in-out block and
    the output-only block each have distinct names, and the output-only block avoids the in-out
    names. -/
theorem genProcedure_outputs_nodup {octx : OpCtx} {procs : ProcSigCtx} {C : LContext CoreLParams}
    {Γ : TContext Unit} {size len : Nat} {pctx : PolyOpCtx} {proc : Procedure}
    (hproc : proc ∈ SPMF.support
      (genProcedure (G := SPMF) (maxPolyArity := maxPolyArity) octx procs C Γ size len pctx
          (maxStmtSeqLen := maxStmtSeqLen))) :
    (ListMap.keys proc.header.outputs).Nodup := by
  simp only [genProcedure, genProcedureWith, mem_support_bind_iff, mem_support_pure_iff] at hproc
  obtain ⟨_, _, typeArgs, _, rawM, hrawM, rawIn, _, rawOut, hrawOut, _, _, _, _, _, _, _, _, _, _,
    rfl⟩ := hproc
  show (ListMap.keys (rawM ++ disjointInputs rawOut
    (rawM ++ disjointInputs rawIn rawM))).Nodup
  rw [ListMap_keys_append, List.nodup_append]
  refine ⟨(genInputs_block_support typeArgs size rawM hrawM).1,
    disjointInputs_keys_nodup _ _ (genInputs_block_support typeArgs size rawOut hrawOut).1, ?_⟩
  intro a ha b hb hab
  refine disjointInputs_key_not_output _ _ b hb ?_
  rw [ListMap_keys_append, List.mem_append]
  exact Or.inl (hab ▸ ha)

set_option maxHeartbeats 800000 in
/-- **Soundness of `genProcedure`.** Every procedure in the generator's support is well-typed
    (`ProcWellTyped`) in context `C` with no enclosing variable scope, for any program `P` whose
    callable procedures the call-target context `procs` describes (`ProcSigCorresponds`). This
    holds when the operators and schemes the expressions draw on agree with `C` (`ExprCtxOk`), the
    operator types and the written-to blocks of the callees are well kinded in `C` at every
    list of rigid type variables (`WellKindedAmbient`), and those blocks mention only the type
    parameters of their callee (`hSigsTyVars`).

    The body is typed from the generator's seed of inputs, outputs and `old` bindings, whose
    scope agrees with the procedure's body scopes on every lookup. -/
theorem genProcedure_sound (P : Program) (octx : OpCtx) (procs : ProcSigCtx)
    (hProcs : ProcSigCorresponds procs P)
    (size len : Nat) (C : LContext CoreLParams) (Γ : TContext Unit)
    (hWK : ∀ rv : List TyIdentifier,
      StrataGenerators.Stmt.WellKindedAmbient octx procs { C with rigidTypeVars := rv })
    (hSigsTyVars : ∀ s ∈ procs, ∀ ty ∈ (s.M ++ s.I ++ s.O).values, ∀ v ∈ ty.freeVars,
      v ∈ s.typeArgs)
    (pctx : PolyOpCtx)
    (hpolysClosed : ∀ nm bvs body, (nm, LTy.forAll bvs body) ∈ pctx →
      ∀ v ∈ LMonoTy.freeVars body, v ∈ bvs)
    (hops : StrataGenerators.AnnotFacts.ExprCtxOk C [] [] octx pctx)
    (proc : Procedure)
    (hproc : proc ∈ SPMF.support
      (genProcedure (G := SPMF) (maxPolyArity := maxPolyArity) octx procs C Γ size len pctx
          (maxStmtSeqLen := maxStmtSeqLen))) :
    ProcWellTyped P C [] proc := by
  have hOutputsNodup := genProcedure_outputs_nodup hproc
  simp only [genProcedure, genProcedureWith, mem_support_bind_iff, mem_support_pure_iff] at hproc
  obtain ⟨name, _, typeArgs, htypeArgs, M, hrawM, rawInputOnly, hrawIn,
          rawOutputOnly, hrawOut, pre, hpre, post, hpost,
          ⟨body, ctx'⟩, hbody, opq, _, lemmas, _, rfl⟩ := hproc
  -- The body length `l ≤ len` that the generator drew.
  obtain ⟨⟨⟨l, _⟩⟩, _, hbody⟩ := hbody
  -- The generator draws only the operators of `octx` over the type parameters.
  have hops' : StrataGenerators.AnnotFacts.ExprCtxOk C [] [] (opsOver typeArgs octx) pctx :=
    hops.restrict (fun p hp => absurd hp List.not_mem_nil)
      (fun p hp => (mem_opsOver_iff.mp hp).1) (fun _ hp => hp)
  have hWK' : ∀ rv : List TyIdentifier, StrataGenerators.Stmt.WellKindedAmbient
      (opsOver typeArgs octx) procs { C with rigidTypeVars := rv } :=
    fun rv => { hWK rv with octxWK := fun p hp => (hWK rv).octxWK p (mem_opsOver_iff.mp hp).1 }
  have hsc : OpsScoped typeArgs (opsOver typeArgs octx) pctx :=
    ⟨fun p hp => (mem_opsOver_iff.mp hp).2, hpolysClosed⟩
  generalize opsOver typeArgs octx = octx' at hops' hWK' hsc hpre hpost hbody
  clear hops hWK octx
  rename' octx' => octx, hops' => hops, hWK' => hWK
  -- The three blocks `M` (in-out), `rawInputOnly` and `rawOutputOnly`, before the disjointness
  -- filters.
  obtain ⟨hMKeysNodup, hMVals, hMs0⟩ := genInputs_block_support typeArgs size M hrawM
  obtain ⟨hRawInKeysNodup, hRawInVals, hRawIns⟩ :=
    genInputs_block_support typeArgs size rawInputOnly hrawIn
  obtain ⟨_, hRawOutVals, hRawOuts⟩ :=
    genInputs_block_support typeArgs size rawOutputOnly hrawOut
  -- The derived blocks `I := disjointInputs rawInputOnly M` and
  -- `O := disjointInputs rawOutputOnly (M ++ I)` appear in full below.
  have htyNodup : typeArgs.Nodup := genTypeArgs_nodup size typeArgs htypeArgs
  have hIKeysNodup : (ListMap.keys (disjointInputs rawInputOnly M)).Nodup :=
    disjointInputs_keys_nodup rawInputOnly M hRawInKeysNodup
  -- `inputsNodup`: an append of two disjoint `Nodup` blocks.
  have hInputsNodup : (ListMap.keys (M ++ disjointInputs rawInputOnly M)).Nodup := by
    rw [ListMap_keys_append, List.nodup_append]
    refine ⟨hMKeysNodup, hIKeysNodup, ?_⟩
    intro a ha b hb hab
    exact disjointInputs_key_not_output rawInputOnly M b hb (hab ▸ ha)
  -- Space-freeness of the three blocks' keys (generated names have no space).
  have hMs : ∀ k ∈ Map.keys M, ' ' ∉ k.name.toList := by
    intro k hk; rw [Map_keys_eq_ListMap_keys] at hk
    exact hMs0 k hk
  have hIs : ∀ k ∈ Map.keys (disjointInputs rawInputOnly M), ' ' ∉ k.name.toList := by
    intro k hk; rw [Map_keys_eq_ListMap_keys] at hk
    exact hRawIns k ((disjointInputs_keys_sublist rawInputOnly M).subset hk)
  have hOs : ∀ k ∈ Map.keys (disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)),
      ' ' ∉ k.name.toList := by
    intro k hk; rw [Map_keys_eq_ListMap_keys] at hk
    exact hRawOuts k
      ((disjointInputs_keys_sublist rawOutputOnly (M ++ disjointInputs rawInputOnly M)).subset hk)
  -- Cross-block disjointness (`Map.keys` form) for `seed_functional`.
  have hI_notMO : ∀ k ∈ Map.keys (disjointInputs rawInputOnly M),
      k ∉ Map.keys (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) := by
    intro k hk; rw [Map_keys_eq_ListMap_keys] at hk
    rw [Map_keys_eq_ListMap_keys, ListMap_keys_append, List.mem_append]
    rintro (hMk | hOk)
    · exact disjointInputs_key_not_output rawInputOnly M k hk hMk
    · refine disjointInputs_key_not_output rawOutputOnly (M ++ disjointInputs rawInputOnly M) k hOk ?_
      rw [ListMap_keys_append, List.mem_append]; exact Or.inr hk
  have hO_notMI : ∀ k ∈ Map.keys (disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)),
      k ∉ Map.keys (M ++ disjointInputs rawInputOnly M) := by
    intro k hk; rw [Map_keys_eq_ListMap_keys] at hk; rw [Map_keys_eq_ListMap_keys]
    exact disjointInputs_key_not_output rawOutputOnly (M ++ disjointInputs rawInputOnly M) k hk
  -- `Map.keys`-form `Nodup`s (bridge from the `ListMap.keys` forms above).
  have hMKeysNodup' : (Map.keys M).Nodup := by rw [Map_keys_eq_ListMap_keys]; exact hMKeysNodup
  have hInNodup' : (Map.keys (M ++ disjointInputs rawInputOnly M)).Nodup := by
    rw [Map_keys_eq_ListMap_keys]; exact hInputsNodup
  have hOutNodup' :
      (Map.keys (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M))).Nodup := by
    rw [Map_keys_eq_ListMap_keys]; exact hOutputsNodup
  -- The threaded soundness invariant: the in-out body seed is `Functional`.
  have hseedFun : Map.Functional
      (M ++ disjointInputs rawInputOnly M ++
        (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) ++ oldVars M) :=
    seed_functional M (disjointInputs rawInputOnly M)
      (disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M))
      hMKeysNodup' hInNodup' hOutNodup' hI_notMO hO_notMI hMs hIs hOs
  -- `contains`-forms of the block-membership facts (`getInoutParams = M`,
  -- body-scope alignment): every `M`-key is a `(M ++ O)`-key; no `I`-key is.
  have hIc : ∀ p, List.Mem p (disjointInputs rawInputOnly M) →
      ((ListMap.keys (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M))).contains
        (Prod.fst p)) = false := by
    intro p hp
    have hpI : p.1 ∈ ListMap.keys (disjointInputs rawInputOnly M) := by
      rw [ListMap.keys_eq_map_fst]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, ListMap_keys_append, List.mem_append]
    rintro (hMk | hOk)
    · exact disjointInputs_key_not_output rawInputOnly M p.1 hpI hMk
    · refine disjointInputs_key_not_output rawOutputOnly (M ++ disjointInputs rawInputOnly M) p.1 hOk ?_
      rw [ListMap_keys_append, List.mem_append]; exact Or.inr hpI
  have hMc : ∀ p, List.Mem p M →
      ((ListMap.keys (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M))).contains
        (Prod.fst p)) = true := by
    intro p hp
    rw [List.contains_iff_mem, ListMap_keys_append, List.mem_append]
    exact Or.inl (by rw [ListMap.keys_eq_map_fst]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
  -- `genLMonoTy` can reach every declared input and output type.
  have key : ∀ (ty : LMonoTy),
      (ty ∈ (M ++ disjointInputs rawInputOnly M).values ∨
       ty ∈ (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)).values) →
      ty ∈ SPMF.support (genLMonoTy (G := SPMF) typeArgs size) := by
    intro ty hty
    rcases hty with h | h
    · rw [ListMap.values_append, List.mem_append] at h
      rcases h with h | h
      · exact hMVals ty h
      · exact hRawInVals ty (disjointInputs_values_mem rawInputOnly M ty h)
    · rw [ListMap.values_append, List.mem_append] at h
      rcases h with h | h
      · exact hMVals ty h
      · exact hRawOutVals ty
          (disjointInputs_values_mem rawOutputOnly (M ++ disjointInputs rawInputOnly M) ty h)
  -- The body seed's scope holds nothing but generated signature types.
  have hseedVals : ∀ ty ∈ Map.values
      (M ++ disjointInputs rawInputOnly M ++
        (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) ++ oldVars M),
      ty ∈ SPMF.support (genLMonoTy (G := SPMF) typeArgs size) := by
    intro ty hty
    refine key ty ?_
    rw [Map_values_eq_ListMap_values, ListMap.values_append, ListMap.values_append,
      oldVars_values, List.mem_append, List.mem_append] at hty
    rcases hty with (hMI | hMO) | hM
    · exact Or.inl hMI
    · exact Or.inr hMO
    · exact Or.inl (by rw [ListMap.values_append, List.mem_append]; exact Or.inl hM)
  have hseedTyWK : ∀ ty ∈ Map.values
      (M ++ disjointInputs rawInputOnly M ++
        (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) ++ oldVars M),
      C.WellKindedTy ty :=
    fun ty hty =>
      genLMonoTy_mem_wellKindedTy (tvars := typeArgs) hops.arities ⟨size, hseedVals ty hty⟩
  -- So every seed type is well-kinded in `C`: the scope-local half of `WellKindedOk`.
  have hseedWK : StrataGenerators.Stmt.WellKindedOk octx procs
      { C with rigidTypeVars := C.rigidTypeVars ++ typeArgs }
      (M ++ disjointInputs rawInputOnly M ++
        (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) ++ oldVars M) :=
    { hWK (C.rigidTypeVars ++ typeArgs) with ctxWK := hseedTyWK }
  -- Body soundness, seeded at `inputs ++ outputs ++ oldVars M`, with the keys of the input-only
  -- block and of the old variables immutable.
  have hbodyTyped : StatementsWellTyped P { C with rigidTypeVars := C.rigidTypeVars ++ typeArgs }
      (procToTCtx
        (M ++ disjointInputs rawInputOnly M ++
          (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) ++
            oldVars M)).types []
      body (procToTCtx ctx').types :=
    genStmtChain_sound P (procStmtEnv maxPolyArity octx typeArgs pctx)
      (ListMap.keys (disjointInputs rawInputOnly M) ++ ListMap.keys (oldVars M)) procs
      hProcs []
      { C with rigidTypeVars := C.rigidTypeVars ++ typeArgs }
      (M ++ disjointInputs rawInputOnly M ++
        (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) ++ oldVars M)
      hseedWK (hops.mono rfl (fun _ _ hv => hv)) size l hseedFun (body, ctx') hbody
  -- modRights from the sequence invariant (write targets are mutable keys).
  have hmod := genStmtChain_mutableVars octx pctx typeArgs
      (ListMap.keys (disjointInputs rawInputOnly M) ++ ListMap.keys (oldVars M)) procs []
      { C with rigidTypeVars := C.rigidTypeVars ++ typeArgs }
      (M ++ disjointInputs rawInputOnly M ++
        (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) ++ oldVars M)
      size l (body, ctx') hbody
  -- The body scopes of the procedure agree with the scope of the seed on every lookup.
  have heq := procBodyScopes_inout name typeArgs (lemmas := lemmas) M
    (disjointInputs rawInputOnly M)
    (disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) hIc hMc hseedFun
    pre post (.structured body opq)
  -- A contract clause drawn over a scope `ctx` is well-typed at `bool` in every variable
  -- scopes that bind each name of `ctx` at its type.
  have hcheck : ∀ (ctx : VarCtx) (ts : TypeScopes) (m : ListMap CoreLabel Procedure.Check),
      Map.Functional ctx → (∀ ty ∈ ctx.values, C.WellKindedTy ty) →
      (∀ x v, (procToTCtx ctx).types.find? x = some v → ts.find? x = some v) →
      m ∈ SPMF.support (genChecks (G := SPMF) (maxPolyArity := maxPolyArity) (sigFctx ctx) octx
          typeArgs size pctx) →
      ∀ c ∈ m.values, ExprWellTyped C ts c.expr .bool := by
    intro ctx ts m hfun hwk hts hm c hc
    have he := genChecks_support (sigFctx ctx) octx typeArgs size m pctx hm c hc
    exact exprWellTyped_mono
      (genLExpr_exprWellTyped (exprCtxOk_of_corresponds hops (procToTCtx_corr ctx) hfun hwk)
        (knownInstance_bool hops.arities) he) hts
  -- No formal key holds a space, and the saved starting value of an in-out parameter `g` is
  -- named `"old " ++ g`, which does.
  have hOldFresh : ∀ g : Identifier Unit, CoreIdent.mkOld g.name ∉
      ListMap.keys (M ++ disjointInputs rawInputOnly M) ++
        ListMap.keys (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) := by
    intro g hmem
    have hspace := mkOld_name_space g.name
    rcases List.mem_append.mp hmem with h | h <;> rw [ListMap_keys_append] at h <;>
      rcases List.mem_append.mp h with h' | h'
    · exact hMs _ (by rw [Map_keys_eq_ListMap_keys]; exact h') hspace
    · exact hIs _ (by rw [Map_keys_eq_ListMap_keys]; exact h') hspace
    · exact hMs _ (by rw [Map_keys_eq_ListMap_keys]; exact h') hspace
    · exact hOs _ (by rw [Map_keys_eq_ListMap_keys]; exact h') hspace
  -- Inputs and outputs both lie in the functional seed, so an in-out parameter has one type.
  have hInoutTypes : ∀ x ty ty',
      (x, ty) ∈ (M ++ disjointInputs rawInputOnly M).toList →
      (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)).find? x =
        some ty' → ty' = ty := by
    intro x ty ty' hin hfind
    have hout := ListMap.mem_toList_of_find? hfind
    exact hseedFun x ty' ty (List.mem_append_left _ (List.mem_append_right _ hout))
      (List.mem_append_left _ (List.mem_append_left _ hin))
  refine {
    inputsNodup := hInputsNodup,
    outputsNodup := hOutputsNodup,
    oldNamesFresh := fun g _ => hOldFresh g,
    inoutTypesEqual := hInoutTypes,
    typeArgsNodup := htyNodup,
    noUndeclaredVars := ?_,
    annotTyVarsBound := ?_,
    signatureWellKinded := ?_,
    modRights := ?_,
    preconditionsTyped := ?_,
    postconditionsTyped := ?_,
    bodyTyped := ?_ }
  · -- noUndeclaredVars: every input/output type's ftvars lie in `typeArgs`.
    intro v hv
    have hpiece : ∃ ty, (ty ∈ (M ++ disjointInputs rawInputOnly M).values ∨
          ty ∈ (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)).values)
        ∧ v ∈ LMonoTy.freeVars ty := by
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨ty, hty, hvty⟩ := Freshening.exists_of_freeVars_mem h; exact ⟨ty, Or.inl hty, hvty⟩
      · obtain ⟨ty, hty, hvty⟩ := Freshening.exists_of_freeVars_mem h; exact ⟨ty, Or.inr hty, hvty⟩
    obtain ⟨ty, hty_mem, hv_ty⟩ := hpiece
    have hftv : allFtvarsIn typeArgs ty := genLMonoTy_mem_ftvars (key ty hty_mem)
    exact allFtvarsIn_freeVars hftv v hv_ty
  · -- annotTyVarsBound: the contracts and the body draw only over the type parameters.
    have hannotChk : ∀ (cctx : ListMap (Identifier Unit) LMonoTy),
        (∀ ty ∈ cctx.values, ty ∈ SPMF.support (genLMonoTy (G := SPMF) typeArgs size)) →
        ∀ m, m ∈ SPMF.support (genChecks (G := SPMF) (maxPolyArity := maxPolyArity) (sigFctx cctx)
            octx typeArgs size pctx) →
        ∀ c ∈ m.values, ∀ v ∈ annotTyVars c.expr, v ∈ typeArgs := by
      intro cctx hcty m hm c hc
      have he := genChecks_support (sigFctx cctx) octx typeArgs size m pctx hm c hc
      refine StrataGenerators.AnnotFacts.genLExpr_annotTyVars ?_ (fun v hv => ?_) he
      · refine ⟨?_, hsc.ops, hsc.polys⟩
        intro p hp v hv
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hqv : q.2 ∈ cctx.values := by
          rw [ListMap.values_eq_map_snd]
          exact List.mem_map_of_mem hq
        exact allFtvarsIn_freeVars (genLMonoTy_mem_ftvars (hcty q.2 hqv)) v hv
      · simp [LMonoTy.freeVars, LMonoTys.freeVars] at hv
    intro v hv
    simp only [procCollect, bodyCollect, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
      refine hannotChk (M ++ disjointInputs rawInputOnly M) (fun ty hty => key ty (Or.inl hty))
        pre hpre c hc v hvc
    · obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
      have hpostVals : ∀ (m : ListMap (Identifier Unit) LMonoTy) (ty : LMonoTy),
          ty ∈ ListMap.values m → ty ∈ Map.values m := by
        intro m ty hty
        rw [Map_values_eq_ListMap_values]
        exact hty
      refine hannotChk (M ++ disjointInputs rawInputOnly M ++
        (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) ++ oldVars M)
        (fun ty hty => hseedVals ty (hpostVals _ ty hty)) post hpost c hc v hvc
    · exact (genStmtChain_tyVars hsc procs []
        { C with rigidTypeVars := C.rigidTypeVars ++ typeArgs }
        (M ++ disjointInputs rawInputOnly M ++
          (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) ++ oldVars M)
        size l (fun ty hty => tyVarsWithin_of_genLMonoTy (hseedVals ty hty)) hSigsTyVars
        (body, ctx') hbody).1 v hv
  · -- signatureWellKinded: the generator makes every declared type.
    intro ty hty
    refine genLMonoTy_mem_wellKindedTy (tvars := typeArgs) hops.arities ⟨size, key ty ?_⟩
    rcases List.mem_append.mp hty with h | h
    · exact Or.inl h
    · exact Or.inr h
  · -- A modified variable is a mutable key of the seed, which is the in-out block, the
    -- input-only block, the outputs and the old variables, with the input-only block and the old
    -- variables immutable. Therefore `mem_writable_seed_keys` makes it an *output* key, or the
    -- body defines it.
    intro v hv
    show v ∈ ListMap.keys (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M))
        ++ HasVarsImp.definedVars (P := Expression) body false
    rcases List.mem_append.mp (hmod.1 v hv) with h | h
    · refine List.mem_append_left _ ?_
      rw [← Map_keys_eq_ListMap_keys]
      refine mem_writable_seed_keys M (disjointInputs rawInputOnly M)
        (M ++ disjointInputs rawOutputOnly (M ++ disjointInputs rawInputOnly M)) (oldVars M)
        (ListMap.keys (disjointInputs rawInputOnly M) ++ ListMap.keys (oldVars M)) ?_ ?_ v h
      · rw [Map_keys_eq_ListMap_keys, Map_keys_eq_ListMap_keys]
      · intro k hk
        rw [Map_keys_eq_ListMap_keys] at hk ⊢
        rw [ListMap_keys_append]
        exact List.mem_append_left _ hk
    · exact List.mem_append_right _ h
  · -- preconditions: drawn over the inputs, whose scope agrees with the input scopes.
    refine hcheck _ _ pre (Map.functional_of_nodup _ hInNodup') ?_ ?_ hpre
    · intro ty hty
      refine genLMonoTy_mem_wellKindedTy (tvars := typeArgs) hops.arities ⟨size, key ty ?_⟩
      rw [Map_values_eq_ListMap_values] at hty
      exact Or.inl hty
    · intro x v hx
      rw [procToTCtx_find_eq_ofList _ hInNodup' x] at hx
      exact hx
  · -- postconditions: drawn over the seed, whose scope agrees with the body scopes.
    exact hcheck _ _ post hseedFun hseedTyWK
      (fun x _ hx => (Strata.Util.HMaps.Equiv.find? heq x).trans hx) hpost
  · -- The body is generated with the type parameters rigid; its typing ignores rigid variables.
    exact (ProcBodyWellTyped.structured body _ opq
      (statementsWellTyped_equiv_congr hbodyTyped heq)).withRigid C.rigidTypeVars

/-- **Soundness of `genProcedure` at the ambient context.** Every procedure that `genProcedure`
    makes in a context `C` is well-typed (`ProcWellTyped`) at that same `C` with no enclosing
    variable scope, when every callable procedure resolves in `P`, the operator types and the callee
    signature types are well kinded in `C`, the operators and schemes agree with `C`, and the in-out
    and out-only types of each callee mention only its own type parameters. -/
theorem genProcedure_sound_ambient (P : Program) (octx : OpCtx) (procs : ProcSigCtx)
    (hProcs : ProcSigCorresponds procs P)
    (size len : Nat) (C : LContext CoreLParams) (Γ : TContext Unit)
    (hWK : ∀ rv : List TyIdentifier,
      StrataGenerators.Stmt.WellKindedAmbient octx procs { C with rigidTypeVars := rv })
    (hSigsTyVars : ∀ s ∈ procs, ∀ ty ∈ (s.M ++ s.I ++ s.O).values, ∀ v ∈ ty.freeVars,
      v ∈ s.typeArgs)
    (pctx : PolyOpCtx)
    (hpolysClosed : ∀ nm bvs body, (nm, LTy.forAll bvs body) ∈ pctx →
      ∀ v ∈ LMonoTy.freeVars body, v ∈ bvs)
    (hops : StrataGenerators.AnnotFacts.ExprCtxOk C [] [] octx pctx)
    (proc : Procedure)
    (hproc : proc ∈ SPMF.support
      (genProcedure (G := SPMF) (maxPolyArity := maxPolyArity) octx procs C Γ size len pctx
          (maxStmtSeqLen := maxStmtSeqLen))) :
    ProcWellTyped P C [] proc :=
  genProcedure_sound P octx procs hProcs size len C Γ hWK hSigsTyVars pctx
    hpolysClosed hops proc hproc

-- ── Completeness ─────────────────────────────────────────────────────────

set_option maxHeartbeats 800000 in
/-- **The completeness of `genProcedure`.** Take a procedure whose signature admits the decomposition of the
    generator into three blocks. The inputs are the shared in-out block and then the input-only block, and the
    outputs are the shared block and then the output-only block. The shared block comes first in both. The keys
    of the input-only block are disjoint from the keys of the shared block, and the keys of the output-only
    block are disjoint from the keys of the other two. If the procedure also has a *structured*
    body, opaque or not, and the sub-generators reach its name, type arguments, three signature
    blocks, lemma names, contract and body, it is in `genProcedure`'s support.

    The three-block disjointness hypotheses (`hIdisjM`, `hOdisjMI`) are the
    completeness-only side-conditions witnessing that the generator's
    `disjointInputs` filters reproduce `I` and `O` unchanged (idempotence, via
    `disjointInputs_eq_self`). The `procs : ProcSigCtx` here is the same call-target
    context `genProcedure` threads into the body; `hBodyReach` is stated against it,
    and `genProcedure_sound`'s only side-condition is the matching
    `ProcSigCorresponds procs P` that certifies those targets against `P`.

    The premises are these:

    - `hInputsEq` and `hOutputsEq` give the decomposition of the signature into three blocks, with the shared
      block first in both the inputs and the outputs.
    - `hName` says that the name of the procedure is a reachable identifier.
    - `hTyArgsLen` and `hTyArgsReach` say that the type arguments, whose names are already distinct, are not more
      than `size` in number, and that `genIdentName` reaches each of them.
    - The premises for each of the three blocks say that its keys are distinct, that its length is inside the
      bound, that `genIdentName` reaches each of its key names, and that `genLMonoTy` reaches each of its values.
    - The premises for each contract clause say that its attribute field and its metadata field hold their
      default values, that `genNameList` reaches its list of labels, and that `genLExpr … .bool`
      reaches its expression.
    - `hBodyReach` says that the statement list of the body is in the support of `genStmtChain` at a
      body length `bodyLen ≤ len` (the generator draws it uniformly from `[0, len]`), at exactly the
      seed that the generator uses, which is the three blocks and then the old variables, with the
      keys of the input-only block and of the old variables as the immutable names, at an empty
      context of the labels and of the free variables, type-variable list `typeArgs`, and the
      ambient `C` with `typeArgs` added to its rigid type variables. (A caller can obtain this
      membership from `spec_complete_chain_at`.)
    - `hLemmasLen` and `hLemmasReach` say that the lemma names are not more than `size` in number
      and that `genIdentName` reaches each of them.

    The block name-length / reachability conditions are stated concretely via
    `mem_support_genNameList_iff`. -/
theorem genProcedure_complete (octx : OpCtx) (procs : ProcSigCtx)
    (C : LContext CoreLParams) (Γ : TContext Unit) (size len : Nat) {pctx : PolyOpCtx}
    (proc : Procedure)
    (M I O : ListMap (Identifier Unit) LMonoTy)
    (bodyss : List Statement) (ctx' : VarCtx)
    -- the generator makes only a structured body, opaque or not:
    {opq : Bool} (hBodyEq : proc.body = .structured bodyss opq)
    -- three-block decomposition (shared block `M` leading both):
    (hInputsEq : proc.header.inputs = M ++ I)
    (hOutputsEq : proc.header.outputs = M ++ O)
    (hIdisjM : ∀ k ∈ ListMap.keys I, k ∉ ListMap.keys M)
    (hOdisjMI : ∀ k ∈ ListMap.keys O, k ∉ ListMap.keys (M ++ I))
    -- name / typeArgs reachability:
    (hName : proc.header.name.name ∈ SPMF.support (genIdentName (G := SPMF)))
    (hTyArgsNodup : proc.header.typeArgs.Nodup)
    (hTyArgsLen : proc.header.typeArgs.length ≤ size)
    (hTyArgsReach : ∀ s ∈ proc.header.typeArgs, s ∈ SPMF.support (genIdentName (G := SPMF)))
    -- in-out block `M` reachability:
    (hMNodup : M.keys.Nodup)
    (hMNamesLen : (M.keys.map (·.name)).length ≤ size)
    (hMNamesReach : ∀ s ∈ M.keys.map (·.name), s ∈ SPMF.support (genIdentName (G := SPMF)))
    (hMTyReach : ∀ ty ∈ M.values,
      ty ∈ SPMF.support (genLMonoTy (G := SPMF) proc.header.typeArgs size))
    -- input-only block `I` reachability:
    (hINodup : I.keys.Nodup)
    (hINamesLen : (I.keys.map (·.name)).length ≤ size)
    (hINamesReach : ∀ s ∈ I.keys.map (·.name), s ∈ SPMF.support (genIdentName (G := SPMF)))
    (hITyReach : ∀ ty ∈ I.values,
      ty ∈ SPMF.support (genLMonoTy (G := SPMF) proc.header.typeArgs size))
    -- output-only block `O` reachability:
    (hONodup : O.keys.Nodup)
    (hONamesLen : (O.keys.map (·.name)).length ≤ size)
    (hONamesReach : ∀ s ∈ O.keys.map (·.name), s ∈ SPMF.support (genIdentName (G := SPMF)))
    (hOTyReach : ∀ ty ∈ O.values,
      ty ∈ SPMF.support (genLMonoTy (G := SPMF) proc.header.typeArgs size))
    -- preconditions:
    (hPreLabels : proc.spec.preconditions.keys ∈ SPMF.support (genNameList (G := SPMF) size))
    (hPreAttr : ∀ c ∈ proc.spec.preconditions.values, c.attr = .Default)
    (hPreMd : ∀ c ∈ proc.spec.preconditions.values, c.md = #[])
    (hPreExpr : ∀ c ∈ proc.spec.preconditions.values,
      c.expr ∈ SPMF.support (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity)
        (sigFctx (M ++ I)) (opsOver proc.header.typeArgs octx) pctx proc.header.typeArgs [] size
        .bool))
    -- postconditions:
    (hPostLabels : proc.spec.postconditions.keys ∈ SPMF.support (genNameList (G := SPMF) size))
    (hPostAttr : ∀ c ∈ proc.spec.postconditions.values, c.attr = .Default)
    (hPostMd : ∀ c ∈ proc.spec.postconditions.values, c.md = #[])
    (hPostExpr : ∀ c ∈ proc.spec.postconditions.values,
      c.expr ∈ SPMF.support (genLExpr (G := SPMF) (maxPolyArity := maxPolyArity)
        (sigFctx (M ++ I ++ (M ++ O) ++ oldVars M)) (opsOver proc.header.typeArgs octx) pctx
        proc.header.typeArgs [] size .bool))
    (bodyLen : Nat) (hBodyLen : bodyLen ≤ len)
    (hBodyReach : (bodyss, ctx') ∈ SPMF.support
      (genStmtChain (G := SPMF) (maxPolyArity := maxPolyArity) (opsOver proc.header.typeArgs octx)
        proc.header.typeArgs (ListMap.keys I ++ ListMap.keys (oldVars M)) procs []
        { C with rigidTypeVars := C.rigidTypeVars ++ proc.header.typeArgs }
        (M ++ I ++ (M ++ O) ++ oldVars M) pctx size bodyLen maxStmtSeqLen))
    (hLemmasLen : proc.header.lemmas.length ≤ size)
    (hLemmasReach : ∀ s ∈ proc.header.lemmas, s ∈ SPMF.support (genIdentName (G := SPMF))) :
    proc ∈ SPMF.support (genProcedure (G := SPMF) (maxPolyArity := maxPolyArity) octx procs C Γ
        size len pctx (maxStmtSeqLen := maxStmtSeqLen)) := by
  simp only [genProcedure, genProcedureWith, mem_support_bind_iff, mem_support_pure_iff]
  -- The generator's `disjointInputs` filters reproduce `I` and `O` unchanged.
  have hI_eq : disjointInputs I M = I := disjointInputs_eq_self I M hIdisjM
  have hO_eq : disjointInputs O (M ++ I) = O := disjointInputs_eq_self O (M ++ I) hOdisjMI
  -- Witnesses: name, type args, the three blocks `M`/`I`/`O`, contracts, body triple.
  refine ⟨proc.header.name.name, hName,
          proc.header.typeArgs, ?_,
          M, ?_,
          I, ?_,
          O, ?_,
          proc.spec.preconditions, ?_,
          proc.spec.postconditions, ?_,
          (bodyss, ctx'), ?_,
          opq, ?_,
          proc.header.lemmas, mem_support_genNameList_iff size _ |>.mpr ⟨hLemmasLen, hLemmasReach⟩,
          ?_⟩
  · exact genTypeArgs_complete size proc.header.typeArgs hTyArgsNodup
      (mem_support_genNameList_iff size _ |>.mpr ⟨hTyArgsLen, hTyArgsReach⟩)
  · exact genInputs_complete _ size M hMNodup
      (mem_support_genNameList_iff size _ |>.mpr ⟨hMNamesLen, hMNamesReach⟩) hMTyReach
  · exact genInputs_complete _ size I hINodup
      (mem_support_genNameList_iff size _ |>.mpr ⟨hINamesLen, hINamesReach⟩) hITyReach
  · exact genInputs_complete _ size O hONodup
      (mem_support_genNameList_iff size _ |>.mpr ⟨hONamesLen, hONamesReach⟩) hOTyReach
  · rw [hI_eq]
    exact genChecks_complete (sigFctx (M ++ I))
      (opsOver proc.header.typeArgs octx) proc.header.typeArgs size proc.spec.preconditions
      hPreLabels hPreAttr hPreMd hPreExpr
  · rw [hI_eq, hO_eq]
    exact genChecks_complete (sigFctx (M ++ I ++ (M ++ O) ++ oldVars M))
      (opsOver proc.header.typeArgs octx) proc.header.typeArgs size proc.spec.postconditions
      hPostLabels hPostAttr hPostMd hPostExpr
  · -- body reachable: the generator's filtered blocks equal `M`/`I`/`O`; `hBodyReach`
    -- is the body's `genStmtChain` support membership directly.
    rw [hI_eq, hO_eq]
    exact ⟨⟨⟨bodyLen, Nat.zero_le _, hBodyLen⟩⟩, by simp, hBodyReach⟩
  · -- the opacity flag is one of the two values the generator draws.
    exact (mem_support_elements_iff (by simp)).mpr (by cases opq <;> simp)
  · -- the reassembled record equals `proc`.
    rw [hI_eq, hO_eq]
    obtain ⟨⟨pname, ptyArgs, pinputs, poutputs, plemmas⟩, ⟨ppre, ppost⟩, pbody⟩ := proc
    obtain ⟨nm, nmeta⟩ := pname
    simp only at hInputsEq hOutputsEq hBodyEq ⊢
    subst hBodyEq hInputsEq hOutputsEq
    rfl

/-- A name with a type in a signature is a key of it, with that type as an entry. -/
theorem mem_toList_of_mem_keys {m : ListMap (Identifier Unit) LMonoTy} {x : Identifier Unit}
    (hx : x ∈ m.keys) : ∃ τ, (x, τ) ∈ m.toList := by
  induction m with
  | nil => exact absurd hx List.not_mem_nil
  | cons p rest ih =>
    obtain ⟨y, τ⟩ := p
    simp only [ListMap.keys, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨τ, List.mem_cons_self⟩
    · obtain ⟨τ', hτ'⟩ := ih hx
      exact ⟨τ', List.mem_cons_of_mem _ hτ'⟩

/-- A variable of the scope that is not immutable has the same type in the writable part of the
    scope. -/
theorem find?_writable {imm : List (Identifier Unit)} {x : Identifier Unit} {ty : LMonoTy} :
    ∀ ctx : VarCtx, Map.find? ctx x = some ty → x ∉ imm →
    Map.find? (VarCtx.writable imm ctx) x = some ty
  | [], h, _ => by simp only [Map.find?] at h; exact absurd h (by simp)
  | (a, b) :: rest, h, hx => by
    by_cases hax : a = x
    · subst hax
      have hkeep : (!imm.contains a) = true := by
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
        exact hx
      simp only [Map.find?, ite_true] at h
      simp only [VarCtx.writable, List.filter_cons, hkeep, ite_true, Map.find?]
      simp only [h]
    · simp only [Map.find?, hax, ite_false] at h
      have ih := find?_writable rest h hx
      simp only [VarCtx.writable, List.filter_cons] at ih ⊢
      split
      · simp only [Map.find?, hax, ite_false]
        exact ih
      · exact ih

/-- Instantiating the type parameters by the images of a substitution agrees with that substitution
    on every type over the parameters, when the parameters are distinct. -/
theorem subst_zip_map_eq {typeArgs : List TyIdentifier} (S : Lambda.Subst)
    (hnd : typeArgs.Nodup) {ty : LMonoTy} (hty : ∀ v ∈ ty.freeVars, v ∈ typeArgs) :
    LMonoTy.subst (Strata.Util.HMaps.ofScopes
      [typeArgs.zip (typeArgs.map fun a => LMonoTy.subst S (.ftvar a))]) ty =
      LMonoTy.subst S ty := by
  refine agree_on_freeVars_implies_subst_eq (fun v hv => ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hty v hv)
  have hfind : Strata.Util.HMaps.find? (Strata.Util.HMaps.ofScopes
      [typeArgs.zip (typeArgs.map fun a => LMonoTy.subst S (.ftvar a))]) typeArgs[i] =
      some (LMonoTy.subst S (.ftvar typeArgs[i])) := by
    refine Subst.find?_ofZip_of_mem_zip hnd ?_
    exact List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp [List.getElem_zip]⟩
  exact LMonoTy.subst_ftvar_of_some hfind

/-- A list of call arguments in which an in-out argument never follows another kind of argument
    is a run of in-out arguments followed by arguments that are not in-out. -/
theorem inout_split : ∀ args : List (CallArg Expression),
    args.Pairwise (fun a b => (∃ v, b = CallArg.inoutArg v) → ∃ v, a = CallArg.inoutArg v) →
    ∃ (ids : List (Identifier Unit)) (rest : List (CallArg Expression)),
      args = ids.map CallArg.inoutArg ++ rest ∧ ∀ a ∈ rest, ∀ v, a ≠ CallArg.inoutArg v
  | [], _ => ⟨[], [], rfl, fun _ ha => absurd ha List.not_mem_nil⟩
  | a :: tl, hpw => by
    obtain ⟨hhead, htl⟩ := List.pairwise_cons.mp hpw
    by_cases hin : ∃ v, a = CallArg.inoutArg v
    · obtain ⟨v, rfl⟩ := hin
      obtain ⟨ids, rest, heq, hrest⟩ := inout_split tl htl
      exact ⟨v :: ids, rest, by rw [heq]; rfl, hrest⟩
    · refine ⟨[], a :: tl, rfl, fun b hb v hbv => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hin ⟨v, hbv⟩
      · exact hin (hhead b hb' ⟨v, hbv⟩)

/-- The number of arguments that a call passes for its callee's inputs is the number of its input
    expressions. -/
theorem length_inputArgs (args : List (CallArg Expression)) :
    (CallArg.inputArgs args).length = (CallArg.getInputExprs args).length := by
  induction args with
  | nil => rfl
  | cons a tl ih =>
    cases a <;> simp only [CallArg.inputArgs, CallArg.getInputExprs, Calls.getInputExprs,
      List.filter_cons, List.filterMap_cons] at ih ⊢ <;> simp_all

/-- The number of arguments that a call passes for its callee's outputs is the number of its
    result variables. -/
theorem length_resultArgs (args : List (CallArg Expression)) :
    (CallArg.resultArgs args).length = (CallArg.getLhs args).length := by
  induction args with
  | nil => rfl
  | cons a tl ih =>
    cases a <;> simp only [CallArg.resultArgs, CallArg.getLhs,
      List.filter_cons, List.filterMap_cons] at ih ⊢ <;> simp_all

/-- The in-out arguments of a list of in-out arguments are their identifiers. -/
theorem getInoutArgs_map_inoutArg (ids : List (Identifier Unit)) :
    CallArg.getInoutArgs (ids.map (CallArg.inoutArg (P := Expression))) = ids := by
  induction ids with
  | nil => rfl
  | cons i tl ih =>
    simp only [CallArg.getInoutArgs, List.map_cons, List.filterMap_cons] at ih ⊢
    rw [ih]

/-- A list with no in-out argument has no in-out argument. -/
theorem getInoutArgs_of_no_inout : ∀ rest : List (CallArg Expression),
    (∀ a ∈ rest, ∀ v, a ≠ CallArg.inoutArg v) → CallArg.getInoutArgs rest = []
  | [], _ => rfl
  | a :: tl, h => by
    have ih := getInoutArgs_of_no_inout tl (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases a with
    | inoutArg v => exact absurd rfl (h _ List.mem_cons_self v)
    | inArg e => simpa only [CallArg.getInoutArgs, List.filterMap_cons] using ih
    | outArg v => simpa only [CallArg.getInoutArgs, List.filterMap_cons] using ih

/-- The in-out arguments for the keys of a block name each entry of the block. -/
theorem keys_map_inoutArg (M : @LMonoTySignature Unit) :
    (ListMap.keys M).map (CallArg.inoutArg (P := Expression)) =
      M.map (fun p => CallArg.inoutArg p.1) := by
  induction M with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    simp only [ListMap.keys, List.map_cons, ih]

/-- A name that a signature gives a type is a key with that type as an entry. -/
theorem mem_toList_of_find?_some {m : ListMap (Identifier Unit) LMonoTy} {x : Identifier Unit}
    {τ : LMonoTy} (h : m.find? x = some τ) : (x, τ) ∈ m.toList := by
  induction m with
  | nil => simp only [ListMap.find?, reduceCtorEq] at h
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    have h' : (if a = x then some b else ListMap.find? rest x) = some τ := h
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, Option.some.injEq] at h'
      rw [h']
      exact List.mem_cons_self
    · simp only [hax, ↓reduceIte] at h'
      exact List.mem_cons_of_mem _ (ih h')

end StrataGenerators.Procedure
