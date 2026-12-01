import SymmetricThresholdCircuits.IsolatedVertexParityBound
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Disjoint unions add levels (Lemma `lem:P`), and padding by an isolated vertex

`dsum G₁ G₂` is the disjoint union on `Fin (n₁ + n₂)` (vertices of `G₁` first). The core fact
(`orth_dsum`): a local sum on `G₁ ⊔ G₂` reading the vertex set `α` splits over the set `A ⊆ α`
of positions landing in `G₁` into a local sum on `G₁` reading `A` and one on `G₂` reading
`α ∖ A`, so orthogonality of `ρ₁` at `|A|` or of `ρ₂` at `|α ∖ A|` kills the `A`-part. This is
steps P.2–P.3 of the paper in local form. `lemmaP_parity` is Lemma P for a statistic that adds
over disjoint unions; `pad_parity` is the padding step (adding `K₁`), used in E3.2.
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n₁ n₂ : ℕ}

/-! ## The disjoint union -/

def dsum (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
    SimpleGraph (Fin (n₁ + n₂)) :=
  (SimpleGraph.sum G₁ G₂).comap finSumFinEquiv.symm

variable (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))

@[simp] theorem dsum_adj_cc (a b : Fin n₁) :
    (dsum G₁ G₂).Adj (Fin.castAdd n₂ a) (Fin.castAdd n₂ b) ↔ G₁.Adj a b := by
  simp [dsum, finSumFinEquiv_symm_apply_castAdd]

@[simp] theorem dsum_adj_nn (a b : Fin n₂) :
    (dsum G₁ G₂).Adj (Fin.natAdd n₁ a) (Fin.natAdd n₁ b) ↔ G₂.Adj a b := by
  simp [dsum, finSumFinEquiv_symm_apply_natAdd]

@[simp] theorem dsum_adj_cn (a : Fin n₁) (b : Fin n₂) :
    ¬ (dsum G₁ G₂).Adj (Fin.castAdd n₂ a) (Fin.natAdd n₁ b) := by
  simp [dsum, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

@[simp] theorem dsum_adj_nc (a : Fin n₂) (b : Fin n₁) :
    ¬ (dsum G₁ G₂).Adj (Fin.natAdd n₁ a) (Fin.castAdd n₂ b) := by
  simp [dsum, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

theorem deg_dsum_cast (a : Fin n₁) : deg (dsum G₁ G₂) (Fin.castAdd n₂ a) = deg G₁ a := by
  classical
  unfold deg
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  let f : {b // G₁.Adj a b} → {y // (dsum G₁ G₂).Adj (Fin.castAdd n₂ a) y} :=
    fun b => ⟨Fin.castAdd n₂ b.1, (dsum_adj_cc G₁ G₂ a b.1).mpr b.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun b b' h => Subtype.ext ?_, fun y => ?_⟩
    · have := congrArg Subtype.val h
      simpa [f] using this
    · obtain ⟨y, hy⟩ := y
      induction y using Fin.addCases with
      | left b => exact ⟨⟨b, (dsum_adj_cc G₁ G₂ a b).mp hy⟩, rfl⟩
      | right b => exact absurd hy (dsum_adj_cn G₁ G₂ a b)
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm

theorem deg_dsum_nat (a : Fin n₂) : deg (dsum G₁ G₂) (Fin.natAdd n₁ a) = deg G₂ a := by
  classical
  unfold deg
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  let f : {b // G₂.Adj a b} → {y // (dsum G₁ G₂).Adj (Fin.natAdd n₁ a) y} :=
    fun b => ⟨Fin.natAdd n₁ b.1, (dsum_adj_nn G₁ G₂ a b.1).mpr b.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun b b' h => Subtype.ext ?_, fun y => ?_⟩
    · have := congrArg Subtype.val h
      simpa [f] using this
    · obtain ⟨y, hy⟩ := y
      induction y using Fin.addCases with
      | left b => exact absurd hy (dsum_adj_nc G₁ G₂ a b)
      | right b => exact ⟨⟨b, (dsum_adj_nn G₁ G₂ a b).mp hy⟩, rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm

theorem ecount_dsum : ecount (dsum G₁ G₂) = ecount G₁ + ecount G₂ := by
  have h := sum_deg (dsum G₁ G₂)
  rw [Fin.sum_univ_add] at h
  simp only [deg_dsum_cast, deg_dsum_nat] at h
  rw [sum_deg G₁, sum_deg G₂] at h
  omega

/-! ### Triangles add -/

def cEmb : Fin n₁ ↪ Fin (n₁ + n₂) := ⟨Fin.castAdd n₂, fun a b h => by simpa using h⟩
def nEmb : Fin n₂ ↪ Fin (n₁ + n₂) := ⟨Fin.natAdd n₁, fun a b h => by simpa using h⟩

theorem triCount_dsum : triCount (dsum G₁ G₂) = triCount G₁ + triCount G₂ := by
  classical
  unfold triCount
  have hset : (dsum G₁ G₂).cliqueFinset 3 =
      (G₁.cliqueFinset 3).map ⟨fun s => s.map (cEmb (n₂ := n₂)), map_injective _⟩ ∪
        (G₂.cliqueFinset 3).map ⟨fun s => s.map (nEmb (n₁ := n₁)), map_injective _⟩ := by
    ext t
    simp only [SimpleGraph.mem_cliqueFinset_iff, mem_union, mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro ht
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
      induction a using Fin.addCases with
      | left a =>
        induction b using Fin.addCases with
        | left b =>
          induction c using Fin.addCases with
          | left c =>
            left
            refine ⟨{a, b, c}, SimpleGraph.is3Clique_iff.mpr
              ⟨a, b, c, by simpa using hab, by simpa using hac, by simpa using hbc, rfl⟩, ?_⟩
            simp only [map_insert, map_singleton]; rfl
          | right c => exact absurd hac (dsum_adj_cn G₁ G₂ _ _)
        | right b => exact absurd hab (dsum_adj_cn G₁ G₂ _ _)
      | right a =>
        induction b using Fin.addCases with
        | left b => exact absurd hab (dsum_adj_nc G₁ G₂ _ _)
        | right b =>
          induction c using Fin.addCases with
          | left c => exact absurd hac (dsum_adj_nc G₁ G₂ _ _)
          | right c =>
            right
            refine ⟨{a, b, c}, SimpleGraph.is3Clique_iff.mpr
              ⟨a, b, c, by simpa using hab, by simpa using hac, by simpa using hbc, rfl⟩, ?_⟩
            simp only [map_insert, map_singleton]; rfl
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
        refine SimpleGraph.is3Clique_iff.mpr ⟨Fin.castAdd n₂ a, Fin.castAdd n₂ b,
          Fin.castAdd n₂ c, by simpa using hab, by simpa using hac, by simpa using hbc, ?_⟩
        simp only [map_insert, map_singleton]; rfl
      · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
        refine SimpleGraph.is3Clique_iff.mpr ⟨Fin.natAdd n₁ a, Fin.natAdd n₁ b,
          Fin.natAdd n₁ c, by simpa using hab, by simpa using hac, by simpa using hbc, ?_⟩
        simp only [map_insert, map_singleton]; rfl
  rw [hset, card_union_of_disjoint, card_map, card_map]
  rw [disjoint_left]
  rintro t ht1 ht2
  simp only [mem_map, Function.Embedding.coeFn_mk] at ht1 ht2
  obtain ⟨s1, hs1, rfl⟩ := ht1
  obtain ⟨s2, hs2, he⟩ := ht2
  have hne : s1.Nonempty := by
    have := (SimpleGraph.mem_cliqueFinset_iff.mp hs1).card_eq
    exact card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have : Fin.castAdd n₂ x ∈ s2.map (nEmb (n₁ := n₁)) := by
    rw [he]; exact mem_map_of_mem _ hx
  obtain ⟨y, -, hy⟩ := mem_map.mp this
  have := congrArg Fin.val hy
  have hxl := x.isLt
  change n₁ + (y : ℕ) = (x : ℕ) at this
  omega

theorem triCount_fin_one (G : SimpleGraph (Fin 1)) : triCount G = 0 := by
  classical
  unfold triCount
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro t ht
  have h3 := (SimpleGraph.mem_cliqueFinset_iff.mp ht).card_eq
  have := card_le_univ t
  simp at this
  omega

theorem ecount_fin_one (G : SimpleGraph (Fin 1)) : ecount G = 0 := by
  classical
  have : ecount G ≤ Fintype.card (Edge 1) := by unfold ecount; exact card_filter_le _ _
  rw [card_edge] at this
  simpa using this

/-! ## Local sums on a disjoint union -/

section glue

variable {α : Type} [Fintype α] [DecidableEq α] (A : Finset α)

/-- Glue an injection of `A` into `G₁` and one of `α ∖ A` into `G₂`. -/
def glue (ι₁ : {a // a ∈ A} ↪ Fin n₁) (ι₂ : {a // a ∉ A} ↪ Fin n₂) : α ↪ Fin (n₁ + n₂) where
  toFun a := if h : a ∈ A then Fin.castAdd n₂ (ι₁ ⟨a, h⟩) else Fin.natAdd n₁ (ι₂ ⟨a, h⟩)
  inj' := by
    intro a b hab
    simp only at hab
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · rw [dif_pos ha, dif_pos hb] at hab
      have h' : ι₁ ⟨a, ha⟩ = ι₁ ⟨b, hb⟩ := by simpa using hab
      exact congrArg Subtype.val (ι₁.injective h')
    · rw [dif_pos ha, dif_neg hb] at hab
      have h1 := congrArg Fin.val hab
      have h2 := (ι₁ ⟨a, ha⟩).isLt
      simp at h1
      omega
    · rw [dif_neg ha, dif_pos hb] at hab
      have h1 := congrArg Fin.val hab
      have h2 := (ι₁ ⟨b, hb⟩).isLt
      simp at h1
      omega
    · rw [dif_neg ha, dif_neg hb] at hab
      have h' : ι₂ ⟨a, ha⟩ = ι₂ ⟨b, hb⟩ := by simpa using hab
      exact congrArg Subtype.val (ι₂.injective h')

theorem glue_pos (ι₁ : {a // a ∈ A} ↪ Fin n₁) (ι₂ : {a // a ∉ A} ↪ Fin n₂) {a : α}
    (h : a ∈ A) : glue A ι₁ ι₂ a = Fin.castAdd n₂ (ι₁ ⟨a, h⟩) := by
  show (if h : a ∈ A then Fin.castAdd n₂ (ι₁ ⟨a, h⟩) else Fin.natAdd n₁ (ι₂ ⟨a, h⟩)) = _
  rw [dif_pos h]

theorem glue_neg (ι₁ : {a // a ∈ A} ↪ Fin n₁) (ι₂ : {a // a ∉ A} ↪ Fin n₂) {a : α}
    (h : a ∉ A) : glue A ι₁ ι₂ a = Fin.natAdd n₁ (ι₂ ⟨a, h⟩) := by
  show (if h : a ∈ A then Fin.castAdd n₂ (ι₁ ⟨a, h⟩) else Fin.natAdd n₁ (ι₂ ⟨a, h⟩)) = _
  rw [dif_neg h]

/-- The graph read through `glue`. -/
def combG (H₁ : SimpleGraph {a // a ∈ A}) (H₂ : SimpleGraph {a // a ∉ A}) : SimpleGraph α where
  Adj x y := (∃ hx : x ∈ A, ∃ hy : y ∈ A, H₁.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
    (∃ hx : x ∉ A, ∃ hy : y ∉ A, H₂.Adj ⟨x, hx⟩ ⟨y, hy⟩)
  symm := ⟨by
    rintro x y (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
    · exact Or.inl ⟨hy, hx, h.symm⟩
    · exact Or.inr ⟨hy, hx, h.symm⟩⟩
  loopless := ⟨by
    rintro x (⟨hx, _, h⟩ | ⟨hx, _, h⟩)
    · exact H₁.loopless.irrefl _ h
    · exact H₂.loopless.irrefl _ h⟩

/-- The degrees read through `glue`. -/
def combD (d₁ : {a // a ∈ A} → ℕ) (d₂ : {a // a ∉ A} → ℕ) : α → ℕ :=
  fun x => if h : x ∈ A then d₁ ⟨x, h⟩ else d₂ ⟨x, h⟩

theorem comap_glue (ι₁ : {a // a ∈ A} ↪ Fin n₁) (ι₂ : {a // a ∉ A} ↪ Fin n₂) :
    (dsum G₁ G₂).comap ⇑(glue A ι₁ ι₂) = combG A (G₁.comap ⇑ι₁) (G₂.comap ⇑ι₂) := by
  ext x y
  simp only [SimpleGraph.comap_adj, combG]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp [glue_pos, glue_neg, hx, hy]
  · simp [glue_pos, glue_neg, hx, hy]
  · simp [glue_pos, glue_neg, hx, hy]
  · simp [glue_pos, glue_neg, hx, hy]

theorem deg_glue (ι₁ : {a // a ∈ A} ↪ Fin n₁) (ι₂ : {a // a ∉ A} ↪ Fin n₂) :
    (fun a => deg (dsum G₁ G₂) (glue A ι₁ ι₂ a)) =
      combD A (fun a => deg G₁ (ι₁ a)) (fun a => deg G₂ (ι₂ a)) := by
  funext x
  by_cases hx : x ∈ A
  · simp [glue_pos, combD, hx, deg_dsum_cast]
  · simp [glue_neg, combD, hx, deg_dsum_nat]

/-- The part of a local sum on `G₁ ⊔ G₂` whose positions in `A` land in `G₁`. -/
noncomputable def partSum (F : SimpleGraph α → (α → ℕ) → ℝ) : ℝ :=
  ∑ ι₁ : {a // a ∈ A} ↪ Fin n₁, ∑ ι₂ : {a // a ∉ A} ↪ Fin n₂,
    F (combG A (G₁.comap ⇑ι₁) (G₂.comap ⇑ι₂))
      (combD A (fun a => deg G₁ (ι₁ a)) (fun a => deg G₂ (ι₂ a)))

theorem fiber_sum (F : SimpleGraph α → (α → ℕ) → ℝ) :
    ∑ ι ∈ (univ.filter fun ι : α ↪ Fin (n₁ + n₂) =>
        (univ.filter fun a => (ι a).val < n₁) = A),
      F ((dsum G₁ G₂).comap ⇑ι) (fun a => deg (dsum G₁ G₂) (ι a)) = partSum G₁ G₂ A F := by
  classical
  unfold partSum
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij (fun p _ => glue A p.1 p.2) ?_ ?_ ?_ ?_
  · intro p _
    simp only [mem_filter, mem_univ, true_and]
    ext a
    simp only [mem_filter, mem_univ, true_and]
    by_cases ha : a ∈ A
    · simp [glue_pos, glue_neg, ha]
    · simp [glue_pos, glue_neg, ha]
  · intro p _ p' _ h
    have h1 : ∀ x : {a // a ∈ A}, p.1 x = p'.1 x := by
      intro x
      have := congrArg (fun ι => ι x.1) h
      simpa [glue_pos, glue_neg, x.2] using this
    have h2 : ∀ x : {a // a ∉ A}, p.2 x = p'.2 x := by
      intro x
      have := congrArg (fun ι => ι x.1) h
      simpa [glue_pos, glue_neg, x.2] using this
    exact Prod.ext (DFunLike.ext _ _ h1) (DFunLike.ext _ _ h2)
  · intro ι hι
    simp only [mem_filter, mem_univ, true_and] at hι
    have hmem : ∀ a, a ∈ A ↔ (ι a).val < n₁ := by
      intro a
      rw [← hι]
      simp
    let ι₁ : {a // a ∈ A} ↪ Fin n₁ :=
      ⟨fun x => ⟨(ι x.1).val, (hmem x.1).mp x.2⟩, fun x y h => by
        have := congrArg Fin.val h
        simp only at this
        exact Subtype.ext (ι.injective (Fin.ext this))⟩
    let ι₂ : {a // a ∉ A} ↪ Fin n₂ :=
      ⟨fun x => ⟨(ι x.1).val - n₁, by
          have h1 := (ι x.1).isLt
          have h2 := (hmem x.1).not.mp x.2
          omega⟩, fun x y h => by
        have := congrArg Fin.val h
        simp only at this
        have h1 := (hmem x.1).not.mp x.2
        have h2 := (hmem y.1).not.mp y.2
        exact Subtype.ext (ι.injective (Fin.ext (by omega)))⟩
    refine ⟨(ι₁, ι₂), mem_univ _, ?_⟩
    ext a
    by_cases ha : a ∈ A
    · rw [glue_pos _ _ _ ha]; rfl
    · have h1 := (hmem a).not.mp ha
      rw [glue_neg _ _ _ ha]
      show n₁ + ((ι a : ℕ) - n₁) = (ι a : ℕ)
      omega
  · intro p _
    rw [comap_glue, deg_glue]

theorem localSum_dsum (F : SimpleGraph α → (α → ℕ) → ℝ) :
    localSum α F (dsum G₁ G₂) = ∑ A : Finset α, partSum G₁ G₂ A F := by
  classical
  unfold localSum
  rw [← Finset.sum_fiberwise univ (fun ι : α ↪ Fin (n₁ + n₂) =>
    univ.filter fun a => (ι a).val < n₁)]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  exact fiber_sum G₁ G₂ A F

end glue

/-- **Steps P.2–P.3, local form.** If for every split `A ⊆ α` either `ρ₁` is orthogonal at
`|A|` or `ρ₂` at `|α ∖ A|`, the product measure pushed to `G₁ ⊔ G₂` is orthogonal to every
local sum reading `α`. -/
theorem orth_dsum (ρ₁ : SimpleGraph (Fin n₁) → ℝ) (ρ₂ : SimpleGraph (Fin n₂) → ℝ)
    (α : Type) [Fintype α] [DecidableEq α] (F : SimpleGraph α → (α → ℕ) → ℝ)
    (h : ∀ A : Finset α, OrthAt n₁ A.card ρ₁ ∨ OrthAt n₂ (Fintype.card α - A.card) ρ₂) :
    ∑ G₁, ∑ G₂, ρ₁ G₁ * ρ₂ G₂ * localSum α F (dsum G₁ G₂) = 0 := by
  classical
  simp_rw [localSum_dsum, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun G₁ _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_eq_zero (fun A _ => ?_)
  rcases h A with hA | hA
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun G₂ _ => ?_)
    have := hA {a // a ∈ A} (by simp)
      (fun H d => ∑ ι₂ : {a // a ∉ A} ↪ Fin n₂,
        F (combG A H (G₂.comap ⇑ι₂)) (combD A d (fun a => deg G₂ (ι₂ a))))
    calc ∑ G₁, ρ₁ G₁ * ρ₂ G₂ * partSum G₁ G₂ A F
        = ρ₂ G₂ * ∑ G₁, ρ₁ G₁ * localSum {a // a ∈ A} (fun H d => ∑ ι₂ : {a // a ∉ A} ↪ Fin n₂,
            F (combG A H (G₂.comap ⇑ι₂)) (combD A d (fun a => deg G₂ (ι₂ a)))) G₁ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun G₁ _ => ?_)
          unfold partSum localSum
          ring
      _ = 0 := by rw [this, mul_zero]
  · refine Finset.sum_eq_zero (fun G₁ _ => ?_)
    have := hA {a // a ∉ A} (by rw [Fintype.card_subtype_compl, Fintype.card_coe])
      (fun H d => ∑ ι₁ : {a // a ∈ A} ↪ Fin n₁,
        F (combG A (G₁.comap ⇑ι₁) H) (combD A (fun a => deg G₁ (ι₁ a)) d))
    calc ∑ G₂, ρ₁ G₁ * ρ₂ G₂ * partSum G₁ G₂ A F
        = ρ₁ G₁ * ∑ G₂, ρ₂ G₂ * localSum {a // a ∉ A} (fun H d => ∑ ι₁ : {a // a ∈ A} ↪ Fin n₁,
            F (combG A (G₁.comap ⇑ι₁) H) (combD A (fun a => deg G₁ (ι₁ a)) d)) G₂ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun G₂ _ => ?_)
          unfold partSum localSum
          rw [Finset.sum_comm]
          ring
      _ = 0 := by rw [this, mul_zero]

/-! ## Pushing a weight on pairs to a fooling pair on disjoint unions -/

theorem exists_pos_of_sum_pos {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : 0 < ∑ i ∈ s, f i) :
    ∃ i ∈ s, 0 < f i := by
  by_contra hc
  push Not at hc
  have := Finset.sum_nonpos hc
  linarith

theorem push_fooling (f : SimpleGraph (Fin (n₁ + n₂)) → Prop) (c : ℕ)
    (w : SimpleGraph (Fin n₁) → SimpleGraph (Fin n₂) → ℝ)
    (hne : ∃ G₁ G₂, w G₁ G₂ ≠ 0)
    (hslice : ∃ m, ∀ G₁ G₂, w G₁ G₂ ≠ 0 → ecount (dsum G₁ G₂) = m)
    (hpos : ∀ G₁ G₂, 0 < w G₁ G₂ → f (dsum G₁ G₂))
    (hneg : ∀ G₁ G₂, w G₁ G₂ < 0 → ¬ f (dsum G₁ G₂))
    (horth : ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α ≤ c →
      ∀ F : SimpleGraph α → (α → ℕ) → ℝ,
        ∑ G₁, ∑ G₂, w G₁ G₂ * localSum α F (dsum G₁ G₂) = 0) :
    ∃ ρ, IsFooling f c ρ := by
  classical
  let ρ : SimpleGraph (Fin (n₁ + n₂)) → ℝ :=
    fun G => ∑ G₁, ∑ G₂, if dsum G₁ G₂ = G then w G₁ G₂ else 0
  -- every nonzero term for `G` has the sign `f G` dictates
  have hsign_pos : ∀ G, f G → ∀ G₁ G₂, 0 ≤ (if dsum G₁ G₂ = G then w G₁ G₂ else 0) := by
    intro G hf G₁ G₂
    split_ifs with h
    · by_contra hlt
      push Not at hlt
      exact hneg G₁ G₂ hlt (h ▸ hf)
    · exact le_rfl
  have hsign_neg : ∀ G, ¬ f G → ∀ G₁ G₂, (if dsum G₁ G₂ = G then w G₁ G₂ else 0) ≤ 0 := by
    intro G hf G₁ G₂
    split_ifs with h
    · by_contra hlt
      push Not at hlt
      exact hf (h ▸ hpos G₁ G₂ hlt)
    · exact le_rfl
  refine ⟨ρ, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨G₁, G₂, hw⟩ := hne
    refine ⟨dsum G₁ G₂, fun hz => hw ?_⟩
    by_cases hf : f (dsum G₁ G₂)
    · have hin : ∀ H₁, 0 ≤ ∑ H₂, (if dsum H₁ H₂ = dsum G₁ G₂ then w H₁ H₂ else 0) :=
        fun H₁ => Finset.sum_nonneg (fun H₂ _ => hsign_pos _ hf H₁ H₂)
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun H₁ _ => hin H₁)).mp hz G₁ (mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun H₂ _ => hsign_pos _ hf G₁ H₂)).mp h1 G₂ (mem_univ _)
      simpa using h2
    · have hin : ∀ H₁, ∑ H₂, (if dsum H₁ H₂ = dsum G₁ G₂ then w H₁ H₂ else 0) ≤ 0 :=
        fun H₁ => Finset.sum_nonpos (fun H₂ _ => hsign_neg _ hf H₁ H₂)
      have hz' : ∑ H₁, -(∑ H₂, (if dsum H₁ H₂ = dsum G₁ G₂ then w H₁ H₂ else 0)) = 0 := by
        rw [Finset.sum_neg_distrib]; simp only [ρ] at hz; rw [hz, neg_zero]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun H₁ _ => neg_nonneg.mpr (hin H₁))).mp hz' G₁ (mem_univ _)
      have h1' : ∑ H₂, -(if dsum G₁ H₂ = dsum G₁ G₂ then w G₁ H₂ else 0) = 0 := by
        rw [Finset.sum_neg_distrib]; linarith
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun H₂ _ => neg_nonneg.mpr (hsign_neg _ hf G₁ H₂))).mp h1' G₂ (mem_univ _)
      simpa using h2
  · obtain ⟨m, hm⟩ := hslice
    refine ⟨m, fun G hG => ?_⟩
    obtain ⟨G₁, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hG
    obtain ⟨G₂, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    split_ifs at h2 with h
    · rw [← h]; exact hm G₁ G₂ h2
    · exact absurd rfl h2
  · intro G hG
    obtain ⟨G₁, -, h1⟩ := exists_pos_of_sum_pos hG
    obtain ⟨G₂, -, h2⟩ := exists_pos_of_sum_pos h1
    split_ifs at h2 with h
    · rw [← h]; exact hpos G₁ G₂ h2
    · exact absurd h2 (lt_irrefl _)
  · intro G hG hf
    have := Finset.sum_nonneg (fun G₁ (_ : G₁ ∈ univ) =>
      Finset.sum_nonneg (fun G₂ (_ : G₂ ∈ univ) => hsign_pos G hf G₁ G₂))
    simp only [ρ] at hG
    linarith
  · intro k hk α _ _ hα F
    have e : ∀ G, ρ G * localSum α F G =
        ∑ G₁, ∑ G₂, if dsum G₁ G₂ = G then w G₁ G₂ * localSum α F (dsum G₁ G₂) else 0 := by
      intro G
      simp only [ρ, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun G₁ _ => Finset.sum_congr rfl (fun G₂ _ => ?_))
      split_ifs with h
      · rw [h]
      · simp
    rw [Finset.sum_congr rfl (fun G _ => e G), Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun G₁ _ => Finset.sum_comm)]
    simp only [Finset.sum_ite_eq, mem_univ, ite_true]
    exact horth α (hα ▸ hk) F

/-! ## Lemma P and padding for statistics that add over disjoint unions -/

/-- **Lemma `lem:P`**: fooling pairs at levels `c₁` (on `n₁` vertices) and `c₂` (on `n₂`) for
the parity of an additive statistic give one at level `c₁ + c₂ + 1` on `n₁ + n₂` vertices. -/
theorem lemmaP_parity (s₁ : SimpleGraph (Fin n₁) → ℕ) (s₂ : SimpleGraph (Fin n₂) → ℕ)
    (s : SimpleGraph (Fin (n₁ + n₂)) → ℕ) (hs : ∀ G₁ G₂, s (dsum G₁ G₂) = s₁ G₁ + s₂ G₂)
    {c₁ c₂ : ℕ} {ρ₁ : SimpleGraph (Fin n₁) → ℝ} {ρ₂ : SimpleGraph (Fin n₂) → ℝ}
    (h₁ : IsFooling (fun G => Odd (s₁ G)) c₁ ρ₁) (h₂ : IsFooling (fun G => Odd (s₂ G)) c₂ ρ₂) :
    ∃ ρ, IsFooling (fun G => Odd (s G)) (c₁ + c₂ + 1) ρ := by
  obtain ⟨m₁, hm₁⟩ := h₁.slice
  obtain ⟨m₂, hm₂⟩ := h₂.slice
  refine push_fooling _ _ (fun G₁ G₂ => -(ρ₁ G₁ * ρ₂ G₂)) ?_ ⟨m₁ + m₂, ?_⟩ ?_ ?_ ?_
  · obtain ⟨G₁, h1⟩ := h₁.ne
    obtain ⟨G₂, h2⟩ := h₂.ne
    exact ⟨G₁, G₂, neg_ne_zero.mpr (mul_ne_zero h1 h2)⟩
  · intro G₁ G₂ hw
    have hw' : ρ₁ G₁ * ρ₂ G₂ ≠ 0 := fun h => hw (by rw [h, neg_zero])
    rw [ecount_dsum, hm₁ G₁ (left_ne_zero_of_mul hw'), hm₂ G₂ (right_ne_zero_of_mul hw')]
  · intro G₁ G₂ hw
    have hw' : ρ₁ G₁ * ρ₂ G₂ < 0 := by linarith
    simp only [hs, Nat.odd_iff]
    rcases mul_neg_iff.mp hw' with ⟨a, b⟩ | ⟨a, b⟩
    · have := Nat.odd_iff.mp (h₁.pos G₁ a)
      have := h₂.neg G₂ b
      rw [Nat.odd_iff] at this
      omega
    · have := h₁.neg G₁ a
      rw [Nat.odd_iff] at this
      have := Nat.odd_iff.mp (h₂.pos G₂ b)
      omega
  · intro G₁ G₂ hw
    have hw' : 0 < ρ₁ G₁ * ρ₂ G₂ := by linarith
    simp only [hs, Nat.odd_iff]
    rcases mul_pos_iff.mp hw' with ⟨a, b⟩ | ⟨a, b⟩
    · have := Nat.odd_iff.mp (h₁.pos G₁ a)
      have := Nat.odd_iff.mp (h₂.pos G₂ b)
      omega
    · have := h₁.neg G₁ a
      rw [Nat.odd_iff] at this
      have := h₂.neg G₂ b
      rw [Nat.odd_iff] at this
      omega
  · intro α _ _ hα F
    have := orth_dsum ρ₁ ρ₂ α F (fun A => by
      by_cases hA : A.card ≤ c₁
      · exact Or.inl (h₁.orth _ hA)
      · exact Or.inr (h₂.orth _ (by omega)))
    simp only [neg_mul, Finset.sum_neg_distrib, this, neg_zero]

/-- **Padding** (step E3.2): a fooling pair at level `c` on `n` vertices, for a statistic that an
isolated vertex does not change, gives one at level `c` on `n + 1` vertices. -/
theorem pad_parity {n : ℕ} (s₁ : SimpleGraph (Fin n) → ℕ) (s : SimpleGraph (Fin (n + 1)) → ℕ)
    (hs : ∀ G₁ (G₂ : SimpleGraph (Fin 1)), s (dsum G₁ G₂) = s₁ G₁)
    {c : ℕ} {ρ₁ : SimpleGraph (Fin n) → ℝ} (h₁ : IsFooling (fun G => Odd (s₁ G)) c ρ₁) :
    ∃ ρ, IsFooling (fun G => Odd (s G)) c ρ := by
  obtain ⟨m₁, hm₁⟩ := h₁.slice
  refine push_fooling (n₂ := 1) _ _ (fun G₁ _ => ρ₁ G₁) ?_ ⟨m₁, ?_⟩ ?_ ?_ ?_
  · obtain ⟨G₁, h1⟩ := h₁.ne
    exact ⟨G₁, ⊥, h1⟩
  · intro G₁ G₂ hw
    rw [ecount_dsum, hm₁ G₁ hw, ecount_fin_one, add_zero]
  · intro G₁ G₂ hw
    simp only [hs]
    exact h₁.pos G₁ hw
  · intro G₁ G₂ hw
    simp only [hs]
    exact h₁.neg G₁ hw
  · intro α _ _ hα F
    have := orth_dsum (n₂ := 1) ρ₁ (fun _ => 1) α F (fun A => Or.inl (h₁.orth _
      ((card_le_univ A).trans hα)))
    simpa using this

end SymmetricThresholdCircuits
