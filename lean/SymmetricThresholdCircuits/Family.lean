import SymmetricThresholdCircuits.Basic

/-!
# Parity facts for the hard family `hard n t`

All four facts are reduced to arithmetic on vertex labels (`HA`) and closed by `omega`.
-/

namespace SymmetricThresholdCircuits

open Finset

/-- Adjacency in `hard n t` as plain arithmetic on vertex labels. -/
def HA (n t x y : ℕ) : Prop :=
  x ≠ y ∧
    ((x < 4 * (n / 4) ∧ y < 4 * (n / 4) ∧ x / 4 = y / 4 ∧
        ((x / 4 < t ∧ x % 4 < 3 ∧ y % 4 < 3) ∨ (t ≤ x / 4 ∧ (x % 4 = 0 ∨ y % 4 = 0)))) ∨
      (4 * (n / 4) ≤ x ∧ 4 * (n / 4) ≤ y ∧ (x + 1 = y ∨ y + 1 = x)))

theorem blockAdj_decide (p : Prop) [Decidable p] (a b : ℕ) :
    blockAdj (decide p) a b ↔ (p ∧ a < 3 ∧ b < 3) ∨ (¬ p ∧ (a = 0 ∨ b = 0)) := by
  by_cases hp : p <;> simp [hp, blockAdj]

theorem hard_adj {n t : ℕ} (u v : Fin n) : (hard n t).Adj u v ↔ HA n t u.val v.val := by
  change hardAdj n t u v ↔ _
  unfold hardAdj HA
  rw [Fin.ne_iff_vne, blockAdj_decide]
  constructor <;> intro h <;> omega

/-- Close an arithmetic goal about `HA`. -/
macro "harith" : tactic =>
  `(tactic| ((try dsimp only [HA, Fin.val_mk] at *); omega))

/-- Cards of a filter over `Fin n` by a property of the label. -/
theorem card_filter_fin {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (q : ℕ → Prop)
    [DecidablePred q] (h : ∀ v : Fin n, p v ↔ q v.val) :
    (univ.filter p).card = ((range n).filter q).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.isLt, (h v).mp hv⟩
  · rintro ⟨hx, hq⟩
    exact ⟨⟨x, hx⟩, (h ⟨x, hx⟩).mpr hq, rfl⟩

/-! ### Edge count -/

theorem hard_succ_of_le {n t : ℕ} (ht : n / 4 ≤ t) : hard n (t + 1) = hard n t := by
  ext u v
  rw [hard_adj, hard_adj]
  unfold HA
  omega

/-- The two edges that change between `G_t` and `G_{t+1}` (block `t`). -/
def eOut {n t : ℕ} (ht : t < n / 4) : Edge n :=
  ⟨s(⟨4 * t, by omega⟩, ⟨4 * t + 3, by omega⟩), by simp [Fin.ext_iff]⟩

def eIn {n t : ℕ} (ht : t < n / 4) : Edge n :=
  ⟨s(⟨4 * t + 1, by omega⟩, ⟨4 * t + 2, by omega⟩), by simp [Fin.ext_iff]⟩

theorem mem_edge_iff {n t : ℕ} (e : Edge n) :
    e.1 ∈ (hard n t).edgeSet ↔ ∀ u v : Fin n, e.1 = s(u, v) → HA n t u.val v.val := by
  obtain ⟨e, he⟩ := e
  revert he
  refine Sym2.ind (fun a b => ?_) e
  intro _
  simp only [SimpleGraph.mem_edgeSet, hard_adj]
  constructor
  · intro h u v huv
    rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · unfold HA at h ⊢; omega
  · intro h
    exact h a b rfl

theorem hard_ecount_succ {n t : ℕ} (ht : t < n / 4) :
    ecount (hard n (t + 1)) = ecount (hard n t) := by
  classical
  have key : ∀ e : Edge n, e.1 ∈ (hard n (t + 1)).edgeSet ↔
      (Equiv.swap (eOut ht) (eIn ht) e).1 ∈ (hard n t).edgeSet := by
    intro e
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1
      simp only [eOut, eIn, SimpleGraph.mem_edgeSet, hard_adj]
      unfold HA; omega
    · subst h2
      simp only [eOut, eIn, SimpleGraph.mem_edgeSet, hard_adj]
      unfold HA; omega
    · obtain ⟨e, he⟩ := e
      revert he h1 h2
      refine Sym2.ind (fun a b => ?_) e
      intro _ h1 h2
      simp only [eOut, eIn, ne_eq, Subtype.mk.injEq, Sym2.eq_iff, Fin.ext_iff] at h1 h2
      simp only [SimpleGraph.mem_edgeSet, hard_adj]
      unfold HA; omega
  unfold ecount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((Equiv.swap (eOut ht) (eIn ht)).subtypeEquiv key)

/-- 4.1: the edge count of `G_t` does not depend on `t`. -/
theorem hard_ecount (n t : ℕ) : ecount (hard n t) = ecount (hard n 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases lt_or_ge t (n / 4) with h | h
    · rw [hard_ecount_succ h, ih]
    · rw [hard_succ_of_le h, ih]

/-! ### Isolated vertices -/

/-- 4.1: `#isolated(G_t) = t + [ρ = 1]`. -/
theorem hard_iso (n : ℕ) : ∃ κ : ℕ, ∀ t ≤ n / 4, isoCount (hard n t) = t + κ := by
  classical
  refine ⟨if n % 4 = 1 then 1 else 0, fun t ht => ?_⟩
  have hv : ∀ v : Fin n, (∀ u, ¬ (hard n t).Adj v u) ↔
      ((v.val < 4 * (n / 4) ∧ v.val / 4 < t ∧ v.val % 4 = 3) ∨
        (n % 4 = 1 ∧ v.val = 4 * (n / 4))) := by
    intro v
    simp only [hard_adj]
    constructor
    · intro h
      by_contra hc
      have hlt := v.isLt
      by_cases h1 : v.val < 4 * (n / 4)
      · by_cases h2 : v.val / 4 < t
        · by_cases h3 : v.val % 4 = 2
          · exact h ⟨v.val - 2, by omega⟩ (by harith)
          · exact h ⟨v.val + 1, by omega⟩ (by harith)
        · by_cases h3 : v.val % 4 = 0
          · exact h ⟨v.val + 1, by omega⟩ (by harith)
          · exact h ⟨v.val - v.val % 4, by omega⟩ (by harith)
      · by_cases h3 : v.val + 1 < n
        · exact h ⟨v.val + 1, h3⟩ (by harith)
        · exact h ⟨v.val - 1, by omega⟩ (by harith)
    · intro h u
      have := u.isLt
      unfold HA; omega
  have hcard : isoCount (hard n t) = ((range n).filter fun x =>
      (x < 4 * (n / 4) ∧ x / 4 < t ∧ x % 4 = 3) ∨ (n % 4 = 1 ∧ x = 4 * (n / 4))).card := by
    unfold isoCount
    exact card_filter_fin _ _ hv
  rw [hcard]
  have hset : ((range n).filter fun x =>
      (x < 4 * (n / 4) ∧ x / 4 < t ∧ x % 4 = 3) ∨ (n % 4 = 1 ∧ x = 4 * (n / 4))) =
      (range t).image (fun b => 4 * b + 3) ∪
        (if n % 4 = 1 then {4 * (n / 4)} else ∅) := by
    ext x
    simp only [mem_filter, mem_range, mem_union, mem_image]
    split_ifs with hn
    · simp only [mem_singleton]
      constructor
      · rintro ⟨hx, (h | h)⟩
        · exact Or.inl ⟨x / 4, by omega, by omega⟩
        · exact Or.inr h.2
      · rintro (⟨b, hb, rfl⟩ | rfl)
        · exact ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
        · exact ⟨by omega, Or.inr ⟨hn, rfl⟩⟩
    · simp only [Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨hx, (h | h)⟩
        · exact ⟨x / 4, by omega, by omega⟩
        · exact absurd h.1 hn
      · rintro ⟨b, hb, rfl⟩
        exact ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
  rw [hset, card_union_of_disjoint, card_image_of_injective _ (fun a b h => by omega),
    card_range]
  · split_ifs <;> simp
  · split_ifs
    · rw [disjoint_singleton_right, mem_image]
      rintro ⟨b, hb, h⟩
      rw [mem_range] at hb
      omega
    · exact disjoint_empty_right _

/-! ### Triangles -/

/-- 4.1: `#triangles(G_t) = t`. -/
theorem hard_tri (n : ℕ) : ∃ κ : ℕ, ∀ t ≤ n / 4, triCount (hard n t) = t + κ := by
  classical
  refine ⟨0, fun t ht => ?_⟩
  unfold triCount
  rw [add_zero, ← card_map (mapEmbedding (Fin.valEmbedding (n := n))).toEmbedding]
  have hset : (((hard n t).cliqueFinset 3).map (mapEmbedding Fin.valEmbedding).toEmbedding) =
      (range t).image (fun b => ({4 * b, 4 * b + 1, 4 * b + 2} : Finset ℕ)) := by
    ext S
    simp only [mem_map, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff,
      RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_image, mem_range]
    constructor
    · rintro ⟨s, ⟨a, b, c, hab, hac, hbc, rfl⟩, rfl⟩
      rw [hard_adj] at hab hac hbc
      unfold HA at hab hac hbc
      refine ⟨a.val / 4, by omega, ?_⟩
      ext x
      simp only [mem_insert, mem_singleton, map_insert, map_singleton, Fin.valEmbedding_apply]
      omega
    · rintro ⟨b, hb, rfl⟩
      refine ⟨{⟨4 * b, by omega⟩, ⟨4 * b + 1, by omega⟩, ⟨4 * b + 2, by omega⟩},
        ⟨_, _, _, ?_, ?_, ?_, rfl⟩, ?_⟩
      · rw [hard_adj]; harith
      · rw [hard_adj]; harith
      · rw [hard_adj]; harith
      · simp [map_insert]
  rw [hset, card_image_of_injective, card_range]
  intro b b' h
  have h' : ({4 * b, 4 * b + 1, 4 * b + 2} : Finset ℕ) = {4 * b', 4 * b' + 1, 4 * b' + 2} := h
  have : 4 * b ∈ ({4 * b', 4 * b' + 1, 4 * b' + 2} : Finset ℕ) := by
    rw [← h']; simp
  simp only [mem_insert, mem_singleton] at this
  omega

/-! ### Connected components -/

theorem reach_const {V β : Type*} {G : SimpleGraph V} (f : V → β)
    (hf : ∀ u v, G.Adj u v → f u = f v) {u v : V} (h : G.Reachable u v) : f u = f v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hf _ _ hbc)

/-- Component label: block index, `n + b` for the isolated vertex of a `K₃+K₁` block, and
`n/4` for the path. -/
def compLabel (n t x : ℕ) : ℕ :=
  if x < 4 * (n / 4) then (if x / 4 < t ∧ x % 4 = 3 then n + x / 4 else x / 4) else n / 4

theorem compLabel_adj {n t : ℕ} (ht : t ≤ n / 4) (x y : ℕ) (h : HA n t x y) :
    compLabel n t x = compLabel n t y := by
  unfold compLabel HA at *
  split_ifs <;> omega

theorem reach_of_label {n t : ℕ} (ht : t ≤ n / 4) (u v : Fin n)
    (h : compLabel n t u.val = compLabel n t v.val) : (hard n t).Reachable u v := by
  have hu := u.isLt
  have hv := v.isLt
  by_cases he : u = v
  · rw [he]
  by_cases ha : (hard n t).Adj u v
  · exact ha.reachable
  rw [Fin.ext_iff] at he
  rw [hard_adj] at ha
  by_cases h1 : u.val < 4 * (n / 4)
  · let w : Fin n := ⟨4 * (u.val / 4), by omega⟩
    have h2 : (hard n t).Adj u w := by
      rw [hard_adj]; unfold compLabel HA at *; dsimp only [w]; split_ifs at h <;> omega
    have h3 : (hard n t).Adj w v := by
      rw [hard_adj]; unfold compLabel HA at *; dsimp only [w]; split_ifs at h <;> omega
    exact h2.reachable.trans h3.reachable
  · let w : Fin n := ⟨(u.val + v.val) / 2, by omega⟩
    have h2 : (hard n t).Adj u w := by
      rw [hard_adj]; unfold compLabel HA at *; dsimp only [w]; split_ifs at h <;> omega
    have h3 : (hard n t).Adj w v := by
      rw [hard_adj]; unfold compLabel HA at *; dsimp only [w]; split_ifs at h <;> omega
    exact h2.reachable.trans h3.reachable

/-- 4.1: `#components(G_t) = t + (T + [ρ > 0])`. -/
theorem hard_comp (n : ℕ) : ∃ κ : ℕ, ∀ t ≤ n / 4, compCount (hard n t) = t + κ := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (n % 4 = 0 ∧ k = 0) ∨ (n % 4 ≠ 0 ∧ k = 1) := by
    by_cases h : n % 4 = 0
    · exact ⟨0, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨h, rfl⟩⟩
  refine ⟨n / 4 + k, fun t ht => ?_⟩
  set G := hard n t
  let f : Fin n → ℕ := fun v => compLabel n t v.val
  have hf : ∀ u v, G.Adj u v → f u = f v := fun u v h =>
    compLabel_adj ht _ _ ((hard_adj u v).mp h)
  let φ : G.ConnectedComponent → ℕ :=
    SimpleGraph.ConnectedComponent.lift f (fun _ _ p _ => reach_const f hf p.reachable)
  have hinj : Function.Injective φ := by
    intro c c'
    induction c using SimpleGraph.ConnectedComponent.ind with | h u => ?_
    induction c' using SimpleGraph.ConnectedComponent.ind with | h v => ?_
    intro h
    exact SimpleGraph.ConnectedComponent.sound (reach_of_label ht u v h)
  have hrange : Set.range φ = ↑(univ.image f) := by
    ext x
    simp only [Set.mem_range, coe_image, coe_univ, Set.image_univ]
    constructor
    · rintro ⟨c, rfl⟩
      induction c using SimpleGraph.ConnectedComponent.ind with | h u => exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨G.connectedComponentMk u, rfl⟩
  unfold compCount
  rw [← Nat.card_range_of_injective hinj, hrange, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hset : univ.image f = range (n / 4 + k) ∪ (range t).image (fun b => n + b) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_union, mem_range, f]
    constructor
    · rintro ⟨v, rfl⟩
      have := v.isLt
      unfold compLabel
      by_cases h1 : v.val < 4 * (n / 4)
      · by_cases h2 : v.val / 4 < t ∧ v.val % 4 = 3
        · rw [if_pos h1, if_pos h2]
          exact Or.inr ⟨v.val / 4, by omega, rfl⟩
        · rw [if_pos h1, if_neg h2]
          left; omega
      · rw [if_neg h1]
        left; omega
    · rintro (hx | ⟨b, hb, rfl⟩)
      · by_cases hx' : x < n / 4
        · refine ⟨⟨4 * x, by omega⟩, ?_⟩
          unfold compLabel
          rw [if_pos (by simp only [Fin.val_mk]; omega), if_neg (by simp only [Fin.val_mk]; omega)]
          simp only [Fin.val_mk]; omega
        · refine ⟨⟨4 * (n / 4), by omega⟩, ?_⟩
          unfold compLabel
          rw [if_neg (by simp only [Fin.val_mk]; omega)]
          omega
      · refine ⟨⟨4 * b + 3, by omega⟩, ?_⟩
        unfold compLabel
        rw [if_pos (by simp only [Fin.val_mk]; omega), if_pos (by simp only [Fin.val_mk]; omega)]
        simp only [Fin.val_mk]; omega
  rw [hset, card_union_of_disjoint, card_range, card_image_of_injective _ (fun a b h => by omega),
    card_range, add_comm]
  rw [disjoint_left]
  intro x hx hx'
  rw [mem_range] at hx
  rw [mem_image] at hx'
  obtain ⟨b, _, rfl⟩ := hx'
  omega

end SymmetricThresholdCircuits
