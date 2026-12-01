import SymmetricThresholdCircuits.Lemma2
import SymmetricThresholdCircuits.Family

/-!
# Injection sums on the hard family are low-degree polynomials in `t`

Proof route (not the paper's pattern count): the injection sum `N_F(G)` is invariant under
relabelling vertices, so it depends only on how many blocks are `K₃+K₁`. On a window of
`c + 1` consecutive blocks, the alternating sum over which of them are `K₃+K₁` vanishes,
because each injection `Fin c ↪ Fin n` misses one block of the window and its term does not
see that block's type. That alternating sum is `±` the `(c+1)`-th forward difference of
`t ↦ N_F(G_t)`, so all forward differences of order `> c` vanish on `0..T`, and the
Gregory–Newton formula writes `N_F(G_t)` as a polynomial of degree `≤ c` in `t`.
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n : ℕ}

/-! ### The injection sum and its relabelling invariance -/

/-- `N_F(G) = Σ_{ι : [c] ↪ V} F(G[ι], d_G ∘ ι)`. -/
noncomputable def NF (c : ℕ) (F : SimpleGraph (Fin c) → (Fin c → ℕ) → ℝ)
    (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ ι : Fin c ↪ Fin n, F (G.comap ⇑ι) (fun i => deg G (ι i))

theorem NF_smul (c : ℕ) (F : SimpleGraph (Fin c) → (Fin c → ℕ) → ℝ)
    (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) : NF c F (π • G) = NF c F G := by
  unfold NF
  have h : ∀ ι : Fin c ↪ Fin n, F ((π • G).comap ⇑ι) (fun i => deg (π • G) (ι i)) =
      F (G.comap ⇑(Equiv.embeddingCongr (Equiv.refl _) π⁻¹ ι))
        (fun i => deg G ((Equiv.embeddingCongr (Equiv.refl _) π⁻¹ ι) i)) := by
    intro ι
    simp only [deg_smul]
    rfl
  rw [sum_congr rfl (fun ι _ => h ι)]
  exact Equiv.sum_comp (Equiv.embeddingCongr (Equiv.refl _) π⁻¹)
    (fun ι => F (G.comap ⇑ι) (fun i => deg G (ι i)))

/-! ### The family with an arbitrary set `A` of `K₃+K₁` blocks -/

/-- Adjacency of `hardR n A`: blocks `b ∈ A` are `K₃+K₁`, the other blocks `K_{1,3}`. -/
def HR (n : ℕ) (A : Finset ℕ) (x y : ℕ) : Prop :=
  x ≠ y ∧
    ((x < 4 * (n / 4) ∧ y < 4 * (n / 4) ∧ x / 4 = y / 4 ∧
        ((x / 4 ∈ A ∧ x % 4 < 3 ∧ y % 4 < 3) ∨ (x / 4 ∉ A ∧ (x % 4 = 0 ∨ y % 4 = 0)))) ∨
      (4 * (n / 4) ≤ x ∧ 4 * (n / 4) ≤ y ∧ (x + 1 = y ∨ y + 1 = x)))

def hardR (n : ℕ) (A : Finset ℕ) : SimpleGraph (Fin n) where
  Adj u v := HR n A u.val v.val
  symm := ⟨fun u v h => by
    obtain ⟨hne, h⟩ := h
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨h2, h1, h3.symm, ?_⟩
      rw [← h3]
      rcases h4 with ⟨a, b, c⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, c, b⟩
      · exact Or.inr ⟨a, b.symm⟩
    · exact Or.inr ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem hard_eq_hardR (n t : ℕ) : hard n t = hardR n (range t) := by
  ext u v
  rw [hard_adj]
  show HA n t u.val v.val ↔ HR n (range t) u.val v.val
  unfold HA HR
  simp only [mem_range]
  constructor <;> intro h <;> omega

/-- Changing `A` away from block `j` does not change adjacency at a vertex outside block `j`. -/
theorem hardR_adj_local {A A' : Finset ℕ} {j : ℕ} (hA : ∀ b, b ≠ j → (b ∈ A ↔ b ∈ A'))
    {u : Fin n} (hu : u.val / 4 ≠ j) (v : Fin n) :
    (hardR n A).Adj u v ↔ (hardR n A').Adj u v := by
  show HR n A u.val v.val ↔ HR n A' u.val v.val
  unfold HR
  rw [hA _ hu]

/-! ### Block permutations -/

/-- A permutation of the blocks `Fin T`, acting on `ℕ` (identity from `T` on). -/
def permN {T : ℕ} (β : Equiv.Perm (Fin T)) (b : ℕ) : ℕ :=
  if h : b < T then (β ⟨b, h⟩).val else b

theorem permN_lt {T : ℕ} (β : Equiv.Perm (Fin T)) {b : ℕ} (h : b < T) : permN β b < T := by
  unfold permN; rw [dif_pos h]; exact (β _).isLt

theorem permN_inv {T : ℕ} (β : Equiv.Perm (Fin T)) (b : ℕ) : permN β⁻¹ (permN β b) = b := by
  by_cases h : b < T
  · have h' := permN_lt β h
    unfold permN at h' ⊢
    rw [dif_pos h] at h' ⊢
    rw [dif_pos h']
    simp
  · unfold permN
    rw [dif_neg h, dif_neg h]

theorem permN_inj {T : ℕ} (β : Equiv.Perm (Fin T)) {b b' : ℕ} (h : permN β b = permN β b') :
    b = b' := by
  rw [← permN_inv β b, h, permN_inv]

theorem permN_mem {T : ℕ} {A A' : Finset ℕ} (β : Equiv.Perm (Fin T))
    (hβ : ∀ x : Fin T, (x.val ∈ A ↔ (β x).val ∈ A')) {b : ℕ} (h : b < T) :
    b ∈ A ↔ permN β b ∈ A' := by
  unfold permN; rw [dif_pos h]; exact hβ ⟨b, h⟩

/-- The vertex map of a block permutation. -/
def vN (n : ℕ) (β : Equiv.Perm (Fin (n / 4))) (x : ℕ) : ℕ :=
  if x < 4 * (n / 4) then 4 * permN β (x / 4) + x % 4 else x

theorem vN_of_lt (β : Equiv.Perm (Fin (n / 4))) {x : ℕ} (h : x < 4 * (n / 4)) :
    vN n β x = 4 * permN β (x / 4) + x % 4 := by
  unfold vN; rw [if_pos h]

theorem vN_of_ge (β : Equiv.Perm (Fin (n / 4))) {x : ℕ} (h : ¬ x < 4 * (n / 4)) :
    vN n β x = x := by
  unfold vN; rw [if_neg h]

theorem vN_lt (β : Equiv.Perm (Fin (n / 4))) {x : ℕ} (hx : x < n) : vN n β x < n := by
  by_cases h : x < 4 * (n / 4)
  · rw [vN_of_lt β h]
    have := permN_lt β (show x / 4 < n / 4 by omega)
    omega
  · rw [vN_of_ge β h]; exact hx

theorem vN_inv (β : Equiv.Perm (Fin (n / 4))) (x : ℕ) : vN n β⁻¹ (vN n β x) = x := by
  by_cases h : x < 4 * (n / 4)
  · have hp := permN_lt β (show x / 4 < n / 4 by omega)
    rw [vN_of_lt β h, vN_of_lt β⁻¹ (by omega)]
    have e1 : (4 * permN β (x / 4) + x % 4) / 4 = permN β (x / 4) := by omega
    have e2 : (4 * permN β (x / 4) + x % 4) % 4 = x % 4 := by omega
    rw [e1, e2, permN_inv]
    omega
  · rw [vN_of_ge β h, vN_of_ge β⁻¹ h]

/-- The vertex permutation induced by a block permutation. -/
def blockPerm (β : Equiv.Perm (Fin (n / 4))) : Equiv.Perm (Fin n) where
  toFun v := ⟨vN n β v.val, vN_lt β v.isLt⟩
  invFun v := ⟨vN n β⁻¹ v.val, vN_lt β⁻¹ v.isLt⟩
  left_inv v := Fin.ext (vN_inv β v.val)
  right_inv v := Fin.ext (by simpa using vN_inv β⁻¹ v.val)

theorem HR_of_vN {A A' : Finset ℕ} (β : Equiv.Perm (Fin (n / 4)))
    (hβ : ∀ b : Fin (n / 4), (b.val ∈ A ↔ (β b).val ∈ A')) (x y : ℕ)
    (h : HR n A' (vN n β x) (vN n β y)) : HR n A x y := by
  obtain ⟨hne, h⟩ := h
  have hne' : x ≠ y := by rintro rfl; exact hne rfl
  refine ⟨hne', ?_⟩
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have hx : x < 4 * (n / 4) := by
      by_contra hx; rw [vN_of_ge β hx] at h1; exact hx h1
    have hy : y < 4 * (n / 4) := by
      by_contra hy; rw [vN_of_ge β hy] at h2; exact hy h2
    have hp := permN_lt β (show x / 4 < n / 4 by omega)
    have hq := permN_lt β (show y / 4 < n / 4 by omega)
    rw [vN_of_lt β hx, vN_of_lt β hy] at h3 h4
    have e1 : (4 * permN β (x / 4) + x % 4) / 4 = permN β (x / 4) := by omega
    have e2 : (4 * permN β (x / 4) + x % 4) % 4 = x % 4 := by omega
    have e3 : (4 * permN β (y / 4) + y % 4) / 4 = permN β (y / 4) := by omega
    have e4 : (4 * permN β (y / 4) + y % 4) % 4 = y % 4 := by omega
    rw [e1, e3] at h3
    rw [e1, e2, e4, ← permN_mem β hβ (show x / 4 < n / 4 by omega)] at h4
    exact Or.inl ⟨hx, hy, permN_inj β h3, h4⟩
  · have hx : ¬ x < 4 * (n / 4) := by
      intro hx
      have := permN_lt β (show x / 4 < n / 4 by omega)
      rw [vN_of_lt β hx] at h1; omega
    have hy : ¬ y < 4 * (n / 4) := by
      intro hy
      have := permN_lt β (show y / 4 < n / 4 by omega)
      rw [vN_of_lt β hy] at h2; omega
    simp only [vN_of_ge β hx, vN_of_ge β hy] at h1 h2 h3
    exact Or.inr ⟨h1, h2, h3⟩

theorem HR_vN_iff {A A' : Finset ℕ} (β : Equiv.Perm (Fin (n / 4)))
    (hβ : ∀ b : Fin (n / 4), (b.val ∈ A ↔ (β b).val ∈ A')) (x y : ℕ) :
    HR n A' (vN n β x) (vN n β y) ↔ HR n A x y := by
  refine ⟨HR_of_vN β hβ x y, fun h => ?_⟩
  have hβ' : ∀ b : Fin (n / 4), (b.val ∈ A' ↔ (β⁻¹ b).val ∈ A) := by
    intro b
    have := hβ (β⁻¹ b)
    rw [show β (β⁻¹ b) = b by simp] at this
    exact this.symm
  apply HR_of_vN β⁻¹ hβ'
  rw [vN_inv, vN_inv]
  exact h

theorem vN_inv' (β : Equiv.Perm (Fin (n / 4))) (x : ℕ) : vN n β (vN n β⁻¹ x) = x := by
  simpa using vN_inv β⁻¹ x

theorem blockPerm_smul {A A' : Finset ℕ} (β : Equiv.Perm (Fin (n / 4)))
    (hβ : ∀ b : Fin (n / 4), (b.val ∈ A ↔ (β b).val ∈ A')) :
    blockPerm β • hardR n A = hardR n A' := by
  ext u v
  show HR n A (vN n β⁻¹ u.val) (vN n β⁻¹ v.val) ↔ HR n A' u.val v.val
  rw [← HR_vN_iff β hβ, vN_inv' β, vN_inv' β]

theorem exists_blockPerm {T : ℕ} {A A' : Finset ℕ}
    (h : ((range T).filter (· ∈ A)).card = ((range T).filter (· ∈ A')).card) :
    ∃ β : Equiv.Perm (Fin T), ∀ b : Fin T, (b.val ∈ A ↔ (β b).val ∈ A') := by
  classical
  have hc : Fintype.card {b : Fin T // b.val ∈ A} = Fintype.card {b : Fin T // b.val ∈ A'} := by
    rw [Fintype.card_subtype, Fintype.card_subtype,
      card_filter_fin (fun b : Fin T => b.val ∈ A) (· ∈ A) (fun _ => Iff.rfl),
      card_filter_fin (fun b : Fin T => b.val ∈ A') (· ∈ A') (fun _ => Iff.rfl), h]
  let e := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · exact Equiv.extendSubtype_mem e b hb
  · by_contra hb'
    exact Equiv.extendSubtype_not_mem e b hb' hb

/-- Injection sums on `hardR n A` depend only on the number of `K₃+K₁` blocks. -/
theorem NF_hardR_eq (c : ℕ) (F : SimpleGraph (Fin c) → (Fin c → ℕ) → ℝ) {A A' : Finset ℕ}
    (h : ((range (n / 4)).filter (· ∈ A)).card = ((range (n / 4)).filter (· ∈ A')).card) :
    NF c F (hardR n A) = NF c F (hardR n A') := by
  obtain ⟨β, hβ⟩ := exists_blockPerm h
  rw [← blockPerm_smul β hβ, NF_smul]

/-! ### The alternating sum over a window of `c + 1` blocks vanishes -/

theorem window_cancel (c : ℕ) (F : SimpleGraph (Fin c) → (Fin c → ℕ) → ℝ) (s : ℕ) :
    ∑ X ∈ (Ico s (s + c + 1)).powerset,
      (-1 : ℝ) ^ X.card * NF c F (hardR n (range s ∪ X)) = 0 := by
  classical
  unfold NF
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro ι _
  set W := Ico s (s + c + 1)
  let K := univ.image (fun i => (ι i).val / 4)
  have hK : K.card < W.card := by
    have : K.card ≤ c := (card_image_le).trans (by simp)
    simp only [W, Nat.card_Ico]
    omega
  obtain ⟨j, hjW, hjK⟩ := exists_mem_notMem_of_card_lt_card hK
  have hjι : ∀ i, (ι i).val / 4 ≠ j := fun i h => hjK (mem_image.mpr ⟨i, mem_univ _, h⟩)
  let term : Finset ℕ → ℝ := fun X =>
    F ((hardR n (range s ∪ X)).comap ⇑ι) (fun i => deg (hardR n (range s ∪ X)) (ι i))
  have hloc : ∀ X, term (insert j X) = term X := by
    intro X
    have hA : ∀ b, b ≠ j → (b ∈ range s ∪ insert j X ↔ b ∈ range s ∪ X) := by
      intro b hb; simp [hb]
    have hadj : ∀ i v, (hardR n (range s ∪ insert j X)).Adj (ι i) v ↔
        (hardR n (range s ∪ X)).Adj (ι i) v := fun i v => hardR_adj_local hA (hjι i) v
    have hcomap : (hardR n (range s ∪ insert j X)).comap ⇑ι = (hardR n (range s ∪ X)).comap ⇑ι := by
      ext i i'
      simp only [SimpleGraph.comap_adj]
      exact hadj i (ι i')
    have hdeg : ∀ i, deg (hardR n (range s ∪ insert j X)) (ι i) = deg (hardR n (range s ∪ X)) (ι i) := by
      intro i
      unfold deg
      congr 1
      ext v
      simp only [mem_filter, mem_univ, true_and]
      exact hadj i v
    simp only [term, hcomap, hdeg]
  show ∑ X ∈ W.powerset, (-1 : ℝ) ^ X.card * term X = 0
  rw [← insert_erase hjW, sum_powerset_insert (notMem_erase j W), ← sum_add_distrib]
  apply sum_eq_zero
  intro X hX
  have hjX : j ∉ X := fun h => notMem_erase j W (mem_powerset.mp hX h)
  rw [card_insert_of_notMem hjX, hloc X, pow_succ]
  ring

/-! ### From vanishing differences to a polynomial -/

theorem poly_of_fwdDiff (M : ℕ → ℝ) (c T : ℕ)
    (hM : ∀ s, s + c + 1 ≤ T → (fwdDiff 1)^[c + 1] M s = 0) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ c ∧ ∀ t ≤ T, P.eval (t : ℝ) = M t := by
  classical
  have hz : ∀ k, c < k → k ≤ T → (fwdDiff 1)^[k] M 0 = 0 := by
    intro k hck hkT
    obtain ⟨j, rfl⟩ : ∃ j, k = j + (c + 1) := ⟨k - (c + 1), by omega⟩
    rw [Function.iterate_add_apply, fwdDiff_iter_eq_sum_shift]
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [zero_add, smul_eq_mul, mul_one, hM i (by omega), smul_zero]
  refine ⟨∑ k ∈ range (c + 1),
    Polynomial.C ((fwdDiff 1)^[k] M 0 / (k.factorial : ℝ)) * descPochhammer ℝ k, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    exact Nat.lt_succ_iff.mp (mem_range.mp hk)
  · intro t ht
    have newton := shift_eq_sum_fwdDiff_iter (1 : ℕ) M t 0
    rw [zero_add, smul_eq_mul, mul_one] at newton
    rw [newton, Polynomial.eval_finsetSum]
    have hterm : ∀ k, (Polynomial.C ((fwdDiff 1)^[k] M 0 / (k.factorial : ℝ)) *
        descPochhammer ℝ k).eval (t : ℝ) = t.choose k • (fwdDiff 1)^[k] M 0 := by
      intro k
      rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul]
      push_cast
      have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      field_simp
    simp only [hterm]
    have h1 : ∑ k ∈ range (t + 1), t.choose k • (fwdDiff 1)^[k] M 0 =
        ∑ k ∈ range (t + c + 1), t.choose k • (fwdDiff 1)^[k] M 0 := by
      refine sum_subset (by intro k; simp only [mem_range]; omega) (fun k _ hk => ?_)
      rw [mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
    have h2 : ∑ k ∈ range (c + 1), t.choose k • (fwdDiff 1)^[k] M 0 =
        ∑ k ∈ range (t + c + 1), t.choose k • (fwdDiff 1)^[k] M 0 := by
      refine sum_subset (by intro k; simp only [mem_range]; omega) (fun k _ hk => ?_)
      rw [mem_range] at hk
      by_cases hkt : k ≤ t
      · rw [hz k (by omega) (by omega), smul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
    rw [h1, h2]

/-! ### Lemma 4 -/

theorem fwdDiff_hard_eq_zero (c : ℕ) (F : SimpleGraph (Fin c) → (Fin c → ℕ) → ℝ) (s : ℕ)
    (hs : s + c + 1 ≤ n / 4) :
    (fwdDiff 1)^[c + 1] (fun t => NF c F (hard n t)) s = 0 := by
  classical
  have hW : (Ico s (s + c + 1)).card = c + 1 := by rw [Nat.card_Ico]; omega
  have hcount : ∀ X ∈ (Ico s (s + c + 1)).powerset,
      NF c F (hardR n (range s ∪ X)) = NF c F (hard n (s + X.card)) := by
    intro X hX
    have hXW := mem_powerset.mp hX
    have hdisj : Disjoint (range s) X := by
      rw [disjoint_left]
      intro b hb hbX
      have := mem_Ico.mp (hXW hbX)
      rw [mem_range] at hb
      omega
    rw [hard_eq_hardR]
    apply NF_hardR_eq
    have hsub : range s ∪ X ⊆ range (n / 4) := by
      intro b hb
      rcases mem_union.mp hb with hb | hb
      · rw [mem_range] at hb ⊢; omega
      · have := mem_Ico.mp (hXW hb); rw [mem_range]; omega
    have hsub' : range (s + X.card) ⊆ range (n / 4) := by
      have := card_le_card hXW
      rw [hW] at this
      intro b hb; rw [mem_range] at hb ⊢; omega
    rw [filter_mem_eq_inter, filter_mem_eq_inter, inter_eq_right.mpr hsub,
      inter_eq_right.mpr hsub', card_union_of_disjoint hdisj, card_range, card_range]
  have hsum := window_cancel (n := n) c F s
  have hsum' : ∑ X ∈ (Ico s (s + c + 1)).powerset,
      (-1 : ℝ) ^ X.card * NF c F (hard n (s + X.card)) = 0 := by
    rw [← hsum]
    exact sum_congr rfl (fun X hX => by rw [hcount X hX])
  have happ := sum_powerset_apply_card (fun k => (-1 : ℝ) ^ k * NF c F (hard n (s + k)))
    (x := Ico s (s + c + 1))
  rw [happ, hW] at hsum'
  rw [fwdDiff_iter_eq_sum_shift]
  have hterm : ∀ k ∈ range (c + 1 + 1),
      (((-1 : ℤ) ^ (c + 1 - k) * ((c + 1).choose k : ℤ)) •
          (fun t => NF c F (hard n t)) (s + k • 1)) =
        (-1 : ℝ) ^ (c + 1) *
          ((c + 1).choose k • ((-1 : ℝ) ^ k * NF c F (hard n (s + k)))) := by
    intro k hk
    have hk' : k ≤ c + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsign : (-1 : ℝ) ^ (c + 1 - k) = (-1) ^ (c + 1) * (-1) ^ k := by
      have : (-1 : ℝ) ^ (c + 1) = (-1) ^ (c + 1 - k) * (-1) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk']
      rw [this, mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
    simp only [zsmul_eq_mul, nsmul_eq_mul, smul_eq_mul, mul_one, Nat.cast_id]
    push_cast
    rw [hsign]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, hsum', mul_zero]

/-- **Lemma 4.** -/
theorem lemma4 (n c : ℕ) (F : SimpleGraph (Fin c) → (Fin c → ℕ) → ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ c ∧ ∀ t ≤ n / 4,
      P.eval (t : ℝ) =
        ∑ ι : Fin c ↪ Fin n, F ((hard n t).comap ⇑ι) (fun i => deg (hard n t) (ι i)) :=
  poly_of_fwdDiff (fun t => NF c F (hard n t)) c (n / 4)
    (fun s hs => fwdDiff_hard_eq_zero c F s hs)

end SymmetricThresholdCircuits
