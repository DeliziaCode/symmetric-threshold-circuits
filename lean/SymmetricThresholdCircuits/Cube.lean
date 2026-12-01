import SymmetricThresholdCircuits.LeastSupport
import SymmetricThresholdCircuits.ExplicitIsolatedCircuit

/-!
# The splitting cube (Lemma `lem:S` and Corollary `cor:cube`), in local form

The paper's Lemma S splits vertices of a graph `H`; what its proof uses is that flipping one
coordinate `i` of the cube changes the graph only at the vertices of "unit `i`" (the vertex `t`
and its copy), leaving every other vertex's adjacencies among non-unit vertices and its degree
unchanged. `cube_orth` states exactly that abstract form: a family `Gs S` (`S ⊆ {0,…,r−1}`)
whose flips are local in this sense has `Σ_S (−1)^{|S|} localSum α F (Gs S) = 0` whenever
`|α| < r`. `cube_fooling` is Corollary `cor:cube`: if moreover the edge count is constant and
`f(Gs S) = [|S| + κ odd]`, there is a fooling pair at level `r − 1`.

`Move` packages the one graph edit every split flip performs: one edge `{p,a}` has its end `p`
moved to a vertex `q` that was isolated. Its consequences (degrees off `{p,q}` and adjacency off
`{p,q}` unchanged, edge count unchanged, one fewer isolated vertex) are proved once here.
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n : ℕ}

/-! ## Local equality and reads -/

/-- `G` and `G'` agree on adjacency between vertices in `X` and on the degrees of `X`. -/
def LocEq (G G' : SimpleGraph (Fin n)) (X : Fin n → Prop) : Prop :=
  (∀ x y, X x → X y → (G.Adj x y ↔ G'.Adj x y)) ∧ (∀ v, X v → deg G v = deg G' v)

theorem read_eq_of_locEq {α : Type} {G G' : SimpleGraph (Fin n)} {X : Fin n → Prop}
    (h : LocEq G G' X) (ι : α ↪ Fin n) (hι : ∀ a, X (ι a))
    (F : SimpleGraph α → (α → ℕ) → ℝ) :
    F (G.comap ⇑ι) (fun i => deg G (ι i)) = F (G'.comap ⇑ι) (fun i => deg G' (ι i)) := by
  have h1 : G.comap ⇑ι = G'.comap ⇑ι := by
    ext a b
    simp only [SimpleGraph.comap_adj]
    exact h.1 _ _ (hι a) (hι b)
  have h2 : (fun i => deg G (ι i)) = (fun i => deg G' (ι i)) := funext fun i => h.2 _ (hι i)
  rw [h1, h2]

/-- Equal degree from a bijection of neighbourhoods. -/
theorem deg_eq_of_row {G G' : SimpleGraph (Fin n)} (v : Fin n) (τ : Equiv.Perm (Fin n))
    (h : ∀ w, G.Adj v w ↔ G'.Adj v (τ w)) : deg G v = deg G' v := by
  classical
  unfold deg
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (τ.subtypeEquiv h)

/-! ## Moving one end of one edge onto an isolated vertex -/

/-- `G'` is `G` with the edge `{p,a}` replaced by `{q,a}`, `q` isolated in `G`, and `p` keeping
another neighbour. -/
structure Move (G G' : SimpleGraph (Fin n)) (p q a : Fin n) : Prop where
  hpq : p ≠ q
  hap : a ≠ p
  haq : a ≠ q
  hGpa : G.Adj p a
  hGq : ∀ w, ¬ G.Adj q w
  hp2 : ∃ w, w ≠ a ∧ G.Adj p w
  adj : ∀ x y, G'.Adj x y ↔ (G.Adj x y ∧ ¬ s(x, y) = s(p, a)) ∨ s(x, y) = s(q, a)

namespace Move

variable {G G' : SimpleGraph (Fin n)} {p q a : Fin n}

theorem adj_off (hM : Move G G' p q a) {x y : Fin n} (hxp : x ≠ p) (hxq : x ≠ q)
    (hyp : y ≠ p) (hyq : y ≠ q) : G.Adj x y ↔ G'.Adj x y := by
  rw [hM.adj, Sym2.eq_iff, Sym2.eq_iff]
  tauto

theorem row (hM : Move G G' p q a) {v : Fin n} (hvp : v ≠ p) (hvq : v ≠ q) (hva : v ≠ a)
    (w : Fin n) : G.Adj v w ↔ G'.Adj v w := by
  rw [hM.adj, Sym2.eq_iff, Sym2.eq_iff]
  tauto

theorem deg_eq (hM : Move G G' p q a) {v : Fin n} (hvp : v ≠ p) (hvq : v ≠ q) :
    deg G v = deg G' v := by
  by_cases hva : v = a
  · subst hva
    refine deg_eq_of_row v (Equiv.swap p q) (fun w => ?_)
    rw [hM.adj, Sym2.eq_iff, Sym2.eq_iff, Equiv.swap_apply_def]
    have h1 := hM.hGpa.symm
    have h2 : ¬ G.Adj v q := fun h => hM.hGq v h.symm
    have hpq := hM.hpq
    split_ifs with hwp hwq
    · subst hwp
      constructor
      · intro _; right; right; exact ⟨rfl, rfl⟩
      · intro _; exact h1
    · subst hwq
      constructor
      · intro h; exact absurd h h2
      · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd (Or.inr ⟨rfl, rfl⟩) h
        · exact absurd h hvq
        · exact absurd h hpq
    · constructor
      · intro h
        left
        refine ⟨h, ?_⟩
        rintro (⟨h3, -⟩ | ⟨-, h3⟩)
        · exact hvp h3
        · exact hwp h3
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
        · exact h
        · exact absurd h hvq
        · exact absurd h hwq
  · exact deg_eq_of_row v (Equiv.refl _) (fun w => hM.row hvp hvq hva w)

theorem ecount_eq (hM : Move G G' p q a) : ecount G' = ecount G := by
  classical
  have hqa : ¬ (s(q, a)).IsDiag := by simpa using hM.haq.symm
  have hpa : ¬ (s(p, a)).IsDiag := by simpa using hM.hap.symm
  have key : ∀ e : Edge n, e.1 ∈ G'.edgeSet ↔
      (Equiv.swap (⟨s(q, a), hqa⟩ : Edge n) ⟨s(p, a), hpa⟩ e).1 ∈ G.edgeSet := by
    intro e
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]
      show G'.Adj q a ↔ G.Adj p a
      rw [hM.adj]
      exact ⟨fun _ => hM.hGpa, fun _ => Or.inr rfl⟩
    · rw [h2]
      show G'.Adj p a ↔ G.Adj q a
      rw [hM.adj, Sym2.eq_iff]
      constructor
      · rintro (⟨-, h⟩ | h)
        · exact absurd (Or.inl ⟨rfl, rfl⟩) h
        · rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd h hM.hpq
          · exact absurd h hM.hap.symm
      · intro h; exact absurd h (hM.hGq a)
    · obtain ⟨z, hz⟩ := e
      revert hz h1 h2
      refine Sym2.ind (fun x y => ?_) z
      intro _ h1 h2
      have h1' : ¬ s(x, y) = s(q, a) := fun h => h1 (Subtype.ext h)
      have h2' : ¬ s(x, y) = s(p, a) := fun h => h2 (Subtype.ext h)
      show G'.Adj x y ↔ G.Adj x y
      rw [hM.adj]
      tauto
  unfold ecount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((Equiv.swap _ _).subtypeEquiv key)

theorem isoCount_add_one (hM : Move G G' p q a) : isoCount G' + 1 = isoCount G := by
  classical
  have hGqa' : G'.Adj q a := (hM.adj q a).mpr (Or.inr rfl)
  have hv : ∀ v, (∀ u, ¬ G'.Adj v u) ↔ ((∀ u, ¬ G.Adj v u) ∧ v ≠ q) := by
    intro v
    by_cases hvq : v = q
    · subst hvq
      exact ⟨fun h => absurd hGqa' (h a), fun h => absurd rfl h.2⟩
    by_cases hvp : v = p
    · subst hvp
      obtain ⟨w, hwa, hw⟩ := hM.hp2
      have : G'.Adj v w := by
        rw [hM.adj, Sym2.eq_iff]
        left
        refine ⟨hw, ?_⟩
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hwa h
        · exact hM.hap h.symm
      exact ⟨fun h => absurd this (h w), fun h => absurd hw (h.1 w)⟩
    by_cases hva : v = a
    · subst hva
      exact ⟨fun h => absurd hGqa'.symm (h q), fun h => absurd hM.hGpa.symm (h.1 p)⟩
    constructor
    · intro h
      exact ⟨fun u hu => h u ((hM.row hvp hvq hva u).mp hu), hvq⟩
    · intro h u hu
      exact h.1 u ((hM.row hvp hvq hva u).mpr hu)
  have hset : isoSet G' = (isoSet G).erase q := by
    ext v
    simp only [isoSet, mem_filter, mem_univ, true_and, mem_erase]
    rw [hv]
    tauto
  have hq : q ∈ isoSet G := by
    simp only [isoSet, mem_filter, mem_univ, true_and]
    exact hM.hGq
  rw [isoCount_eq_card, isoCount_eq_card, hset, card_erase_of_mem hq]
  have := card_pos.mpr ⟨q, hq⟩
  omega

/-- Every vertex outside `{p, q}` sees the same picture before and after the move. -/
theorem locEq (hM : Move G G' p q a) : LocEq G G' (fun v => v ≠ p ∧ v ≠ q) :=
  ⟨fun _ _ hx hy => hM.adj_off hx.1 hx.2 hy.1 hy.2, fun _ hv => hM.deg_eq hv.1 hv.2⟩

end Move

/-! ## The cube -/

theorem sum_cube_eq_zero (r i0 : ℕ) (hi0 : i0 ∈ range r) (g : Finset ℕ → ℝ)
    (pair : ∀ S ⊆ range r, i0 ∉ S → g S + g (insert i0 S) = 0) :
    ∑ S ∈ (range r).powerset, g S = 0 := by
  classical
  refine Finset.sum_involution (fun S _ => if i0 ∈ S then S.erase i0 else insert i0 S)
    ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_powerset] at hS
    split_ifs with h
    · have := pair (S.erase i0) ((erase_subset _ _).trans hS) (notMem_erase _ _)
      rw [insert_erase h] at this
      linarith
    · exact pair S hS h
  · intro S _ _
    split_ifs with h
    · intro he
      have : i0 ∈ S.erase i0 := by rw [he]; exact h
      exact notMem_erase _ _ this
    · intro he
      apply h
      rw [← he]
      exact mem_insert_self _ _
  · intro S hS
    rw [mem_powerset] at hS ⊢
    split_ifs with h
    · exact (erase_subset _ _).trans hS
    · exact insert_subset hi0 hS
  · intro S _
    by_cases h : i0 ∈ S
    · simp [h, insert_erase h]
    · simp [h, erase_insert h]

/-- **Lemma S, abstract form.** A cube of graphs whose coordinate flips are local (flipping `i`
changes nothing seen from vertices whose unit `u v` is not `i`) is orthogonal to every local
sum reading fewer than `r` vertices. -/
theorem cube_orth (r : ℕ) (Gs : Finset ℕ → SimpleGraph (Fin n)) (u : Fin n → ℕ)
    (hflip : ∀ S ⊆ range r, ∀ i ∈ range r, i ∉ S →
      LocEq (Gs S) (Gs (insert i S)) (fun v => u v ≠ i))
    (α : Type) [Fintype α] [DecidableEq α] (hα : Fintype.card α < r)
    (F : SimpleGraph α → (α → ℕ) → ℝ) :
    ∑ S ∈ (range r).powerset, (-1 : ℝ) ^ S.card * localSum α F (Gs S) = 0 := by
  classical
  unfold localSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun ι _ => ?_)
  obtain ⟨i0, hi0r, hi0⟩ : ∃ i0 ∈ range r, ∀ a, u (ι a) ≠ i0 := by
    by_contra h
    push Not at h
    have hsub : range r ⊆ univ.image (fun a => u (ι a)) := by
      intro i hi
      obtain ⟨a, ha⟩ := h i hi
      exact mem_image.mpr ⟨a, mem_univ _, ha⟩
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := (univ : Finset α)) (f := fun a => u (ι a))
    rw [card_range] at h1
    rw [card_univ] at h2
    omega
  refine sum_cube_eq_zero r i0 hi0r
    (fun S => (-1 : ℝ) ^ S.card * F ((Gs S).comap ⇑ι) (fun i => deg (Gs S) (ι i))) ?_
  intro S hS hi
  have hr := read_eq_of_locEq (hflip S hS i0 hi0r hi) ι hi0 F
  simp only [card_insert_of_notMem hi, pow_succ, hr]
  ring

/-- **Corollary `cor:cube`, abstract form.** A local cube on one edge-count slice whose target
value is `[|S| + κ odd]` gives a fooling pair at level `r − 1`. -/
theorem cube_fooling (f : SimpleGraph (Fin n) → Prop) (r : ℕ) (hr : 1 ≤ r)
    (Gs : Finset ℕ → SimpleGraph (Fin n)) (u : Fin n → ℕ)
    (hflip : ∀ S ⊆ range r, ∀ i ∈ range r, i ∉ S →
      LocEq (Gs S) (Gs (insert i S)) (fun v => u v ≠ i))
    (m : ℕ) (hm : ∀ S ⊆ range r, ecount (Gs S) = m) (κ : ℕ)
    (hf : ∀ S ⊆ range r, f (Gs S) ↔ Odd (S.card + κ)) :
    ∃ ρ, IsFooling f (r - 1) ρ := by
  classical
  let P : Finset (Finset ℕ) := (range r).powerset
  let sg : SimpleGraph (Fin n) → ℝ := fun G => if f G then 1 else -1
  let cnt : SimpleGraph (Fin n) → ℝ := fun G => ((P.filter fun S => Gs S = G).card : ℝ)
  have hcnt0 : ∀ G, 0 ≤ cnt G := fun G => Nat.cast_nonneg _
  refine ⟨fun G => cnt G * sg G, ⟨⟨Gs ∅, ?_⟩, ⟨m, ?_⟩, ?_, ?_, ?_⟩⟩
  · have hc : 0 < (P.filter fun S => Gs S = Gs ∅).card :=
      card_pos.mpr ⟨∅, by simp [P]⟩
    have hc' : (0 : ℝ) < cnt (Gs ∅) := by simp only [cnt]; exact_mod_cast hc
    have hs : sg (Gs ∅) ≠ 0 := by
      simp only [sg]
      split_ifs <;> norm_num
    exact mul_ne_zero hc'.ne' hs
  · intro G hG
    have hc : (P.filter fun S => Gs S = G).card ≠ 0 := by
      intro h
      apply hG
      simp [cnt, h]
    obtain ⟨S, hS⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
    rw [mem_filter, mem_powerset] at hS
    rw [← hS.2]
    exact hm S hS.1
  · intro G hpos
    by_contra h
    have : cnt G * sg G = -cnt G := by simp [sg, h]
    have := hcnt0 G
    linarith
  · intro G hneg h
    have : cnt G * sg G = cnt G := by simp [sg, h]
    have := hcnt0 G
    linarith
  · intro k hk α _ _ hα F
    have e1 : ∀ G, cnt G * sg G * localSum α F G =
        ∑ S ∈ P, if Gs S = G then sg G * localSum α F G else 0 := by
      intro G
      simp only [cnt, card_filter]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun G _ => e1 G), Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, ite_true]
    have e2 : ∀ S ∈ P, sg (Gs S) * localSum α F (Gs S) =
        -(-1 : ℝ) ^ κ * ((-1 : ℝ) ^ S.card * localSum α F (Gs S)) := by
      intro S hS
      have hfS := hf S (mem_powerset.mp hS)
      simp only [sg]
      rcases Nat.even_or_odd (S.card + κ) with he | ho
      · have hnf : ¬ f (Gs S) := fun h => (Nat.not_odd_iff_even.mpr he) (hfS.mp h)
        rw [ite_eq_right hnf]
        have := he.neg_one_pow (α := ℝ)
        rw [pow_add] at this
        linear_combination (localSum α F (Gs S)) * this
      · rw [ite_eq_left (hfS.mpr ho)]
        have := ho.neg_one_pow (α := ℝ)
        rw [pow_add] at this
        linear_combination (localSum α F (Gs S)) * this
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum,
      cube_orth r Gs u hflip α (by omega) F, mul_zero]

end SymmetricThresholdCircuits
