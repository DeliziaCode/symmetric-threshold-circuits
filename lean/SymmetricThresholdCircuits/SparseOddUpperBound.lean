import SymmetricThresholdCircuits.SparseOdd

/-!
# `SPARSE-ODD`: the upper bound `c*(SPO_{n,K}) ≤ K` (`thm:X1`, step X1.2)

**Route differs from the paper's.** The paper interpolates a function of `m`-profiles and then
uses Lemma E (ii) ⇒ (i) slice by slice; Lemma E (ii) ⇒ (i) is not in Lean. Here an explicit
symmetric circuit is built, with three gate families, every bottom vector supported on at
most `K` vertices:

1. for `q < K` and `f : Fin K → V`: the gate `[f({0,…,q−1}) ⊆ Iso(G)]` (support
   `f({0,…,q−1})`, at most `q` vertices). Summed over `f`, these give `I^q · n^{K−q}`
   (`I` = number of isolated vertices), so with suitable top weights the family contributes
   `P(I)` for any real polynomial `P` of degree `< K`. The chosen `P` is
   `(−1)^K ∏_{t<K−1} (2(I − n + 2K) − 2t − 1)`, a product of odd integers on integer `I`, which
   has the sign `(−1)^{ν+1}` and absolute value `≥ 1` whenever `K + 1 ≤ ν ≤ 2K`
   (`ν = n − I`).
2. for `j ≤ K` and `f : Fin K → V`: the gate `[Act(G) ⊆ f({0,…,j−1})]` (support
   `f({0,…,j−1})`). Summed over `f`, this count `φ_j` is `0` when `ν > j`, at least `1` when
   `ν = j`, and at most `n^K`. Top weights `(−1)^{j+1} M^{K+1−j}` with `M` large make the
   `j = ν` term dominate whenever `ν ≤ K`.
3. the gate `[m(G) ≥ K + 1]` (support `∅`), top weight `−W` with `W` larger than every other
   partial sum.

So for `m(G) ≤ K` (hence `ν ≤ 2m ≤ 2K`) the top sum has the sign `(−1)^{ν+1}` and absolute value
`≥ 1`, and for `m(G) ≥ K + 1` it is `≤ −1`. This holds for every `n ≥ 1` and `K ≥ 1`.
-/

namespace SymmetricThresholdCircuits

open Finset Polynomial

variable {n : ℕ}

/-! ## A symmetric circuit from an equivariant gate family -/

/-- One bottom gate per element of the finite index type `ι`. -/
noncomputable def famCircuit {ι : Type} [Fintype ι] (A : ι → Wt n) (Θ W : ι → ℝ) (t : ℝ) :
    Circuit n where
  s := Fintype.card ι
  a j := A ((Fintype.equivFin ι).symm j)
  θ j := Θ ((Fintype.equivFin ι).symm j)
  w j := W ((Fintype.equivFin ι).symm j)
  θtop := t

theorem famCircuit_L {ι : Type} [Fintype ι] (A : ι → Wt n) (Θ W : ι → ℝ) (t : ℝ)
    (G : SimpleGraph (Fin n)) :
    (famCircuit A Θ W t).L G = ∑ i, W i * gate (A i) (Θ i) G :=
  Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => W i * gate (A i) (Θ i) G)

theorem famCircuit_symmetric {ι : Type} [Fintype ι] (A : ι → Wt n) (Θ W : ι → ℝ) (t : ℝ)
    (act : Equiv.Perm (Fin n) → Equiv.Perm ι) (hA : ∀ π i, A (act π i) = π • A i)
    (hΘ : ∀ π i, Θ (act π i) = Θ i) (hW : ∀ π i, W (act π i) = W i) :
    (famCircuit A Θ W t).Symmetric := by
  intro π
  let e : ι ≃ Fin (famCircuit A Θ W t).s := Fintype.equivFin ι
  refine ⟨e.symm.trans ((act π).trans e), fun j => ?_⟩
  have hj : e.symm ((e.symm.trans ((act π).trans e)) j) = act π (e.symm j) := by
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  show A (e.symm _) = π • A (e.symm j) ∧ Θ (e.symm _) = Θ (e.symm j) ∧ W (e.symm _) = W (e.symm j)
  rw [hj]
  exact ⟨hA π _, hΘ π _, hW π _⟩

/-! ## Restricted images -/

/-- `{0, …, j−1}` inside `Fin K`. -/
def lowF (K j : ℕ) : Finset (Fin K) := univ.filter fun i : Fin K => i.val < j

theorem card_lowF {K j : ℕ} (hj : j ≤ K) : (lowF K j).card = j := by
  unfold lowF
  rw [Fin.card_filter_val_lt]
  omega

theorem card_lowF_not {K j : ℕ} (hj : j ≤ K) :
    (univ.filter fun i : Fin K => ¬ i.val < j).card = K - j := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin K))) (fun i => i.val < j)
  rw [card_univ, Fintype.card_fin] at h
  have := card_lowF hj
  unfold lowF at this
  omega

/-- `f({0, …, j−1})`. -/
def rimg {K : ℕ} (j : ℕ) (f : Fin K → Fin n) : Finset (Fin n) := (lowF K j).image f

theorem card_rimg_le {K : ℕ} (j : ℕ) (f : Fin K → Fin n) : (rimg j f).card ≤ j := by
  unfold rimg
  refine card_image_le.trans ?_
  unfold lowF
  rw [Fin.card_filter_val_lt]
  omega

theorem rimg_comp {K : ℕ} (j : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin K → Fin n) :
    rimg j (π ∘ f) = (rimg j f).map π.toEmbedding := by
  unfold rimg
  rw [map_eq_image, image_image]
  rfl

theorem rimg_subset_iff {K j : ℕ} (f : Fin K → Fin n) (A : Finset (Fin n)) :
    rimg j f ⊆ A ↔ ∀ i : Fin K, i.val < j → f i ∈ A := by
  unfold rimg lowF
  simp [image_subset_iff]

theorem compl_map_perm (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
    (U.map π.toEmbedding)ᶜ = Uᶜ.map π.toEmbedding := by
  ext x
  simp only [mem_compl, mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h
    exact ⟨π⁻¹ x, fun hu => h ⟨π⁻¹ x, hu, by simp⟩, by simp⟩
  · rintro ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    exact hu (π.injective he ▸ hv)

/-- `#{f : Fin K → V : f({0,…,j−1}) ⊆ A} = |A|^j · n^{K−j}`. -/
theorem count_rimg {K j : ℕ} (hj : j ≤ K) (A : Finset (Fin n)) :
    (univ.filter fun f : Fin K → Fin n => rimg j f ⊆ A).card = A.card ^ j * n ^ (K - j) := by
  classical
  have e : (univ.filter fun f : Fin K → Fin n => rimg j f ⊆ A) =
      Fintype.piFinset (fun i : Fin K => if i.val < j then A else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, rimg_subset_iff, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · exact h i hi
      · exact mem_univ _
    · intro h i hi
      have := h i
      rwa [if_pos hi] at this
  rw [e, Fintype.card_piFinset]
  have hc : ∀ i : Fin K, (if i.val < j then A else univ).card = if i.val < j then A.card else n := by
    intro i
    split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun i _ => hc i), Finset.prod_ite, prod_const, prod_const]
  rw [show (univ.filter fun i : Fin K => i.val < j) = lowF K j from rfl, card_lowF hj,
    card_lowF_not hj]

/-! ## The sign polynomial -/

/-- `∏_{t<D} (2y − 2t − 1)`. -/
noncomputable def Qr (D : ℕ) (y : ℝ) : ℝ := ∏ t ∈ range D, (2 * y - 2 * (t : ℝ) - 1)

theorem Qr_ge_one_of_le {D y : ℕ} (h : D ≤ y) : 1 ≤ Qr D y := by
  induction D with
  | zero => simp [Qr]
  | succ D ih =>
    have ih' := ih (by omega)
    simp only [Qr, prod_range_succ] at ih' ⊢
    have hy : (D : ℝ) + 1 ≤ y := by exact_mod_cast h
    exact one_le_mul_of_one_le_of_one_le ih' (by linarith)

theorem Qr_sign {D y : ℕ} (h : y ≤ D) : 1 ≤ (-1 : ℝ) ^ (D - y) * Qr D y := by
  induction D with
  | zero =>
    have : y = 0 := by omega
    subst this; simp [Qr]
  | succ D ih =>
    rcases Nat.lt_or_ge y (D + 1) with hy | hy
    · have ih' := ih (by omega)
      rw [show D + 1 - y = (D - y) + 1 by omega, pow_succ]
      simp only [Qr, prod_range_succ] at ih' ⊢
      have hy' : (y : ℝ) ≤ D := by exact_mod_cast (show y ≤ D by omega)
      have h2 : (1 : ℝ) ≤ -(2 * (y : ℝ) - 2 * (D : ℝ) - 1) := by linarith
      calc (1 : ℝ) ≤ ((-1) ^ (D - y) * ∏ t ∈ range D, (2 * (y : ℝ) - 2 * (t : ℝ) - 1)) *
            (-(2 * (y : ℝ) - 2 * (D : ℝ) - 1)) := one_le_mul_of_one_le_of_one_le ih' h2
        _ = _ := by ring
    · have : y = D + 1 := by omega
      subst this
      simp only [Nat.sub_self, pow_zero, one_mul]
      exact Qr_ge_one_of_le le_rfl

/-- `P(x) = (−1)^K ∏_{t<K−1} (2x − (2(n − 2K) + 2t + 1))`. -/
noncomputable def spoPoly (n K : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ K) *
    ∏ t ∈ range (K - 1), (C 2 * X - C (2 * ((n : ℝ) - 2 * K) + 2 * (t : ℝ) + 1))

theorem spoPoly_eval (n K : ℕ) (x : ℝ) :
    (spoPoly n K).eval x = (-1 : ℝ) ^ K * Qr (K - 1) (x - ((n : ℝ) - 2 * K)) := by
  simp only [spoPoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X, Qr]
  congr 1
  refine prod_congr rfl (fun t _ => by ring)

theorem factor_natDegree (c : ℝ) : (C (2 : ℝ) * X - C c).natDegree ≤ 1 := by
  have h1 : (C (2 : ℝ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 : (C c).natDegree ≤ 1 := by rw [natDegree_C]; exact Nat.zero_le _
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

theorem spoPoly_natDegree (n : ℕ) {K : ℕ} (hK : 1 ≤ K) : (spoPoly n K).natDegree < K := by
  have h1 : (spoPoly n K).natDegree ≤ K - 1 := by
    unfold spoPoly
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_prod_le _ _).trans ?_
    have h2 : ∀ t ∈ range (K - 1),
        (C (2 : ℝ) * X - C (2 * ((n : ℝ) - 2 * K) + 2 * (t : ℝ) + 1)).natDegree ≤ 1 :=
      fun t _ => factor_natDegree _
    refine (sum_le_sum h2).trans ?_
    simp
  omega

/-! ## The circuit -/

/-- Gate indices: family 1 `(q, f)`, `q < K`; family 2 `(j, f)`, `j ≤ K`; the edge-count gate. -/
abbrev SPOIdx (n K : ℕ) := (Fin K × (Fin K → Fin n)) ⊕ ((Fin (K + 1) × (Fin K → Fin n)) ⊕ Unit)

/-- The all-ones vector: `⟨1, x_G⟩ = m(G)`. -/
noncomputable def onesWt : Wt n := fun _ => 1

noncomputable def spoA (K : ℕ) : SPOIdx n K → Wt n
  | .inl (q, f) => isoWt (rimg q.val f)
  | .inr (.inl (j, f)) => isoWt (rimg j.val f)ᶜ
  | .inr (.inr _) => onesWt

def spoΘ (K : ℕ) : SPOIdx n K → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => (K : ℝ) + 1

noncomputable def spoW (K : ℕ) (γ : ℕ → ℝ) (W : ℝ) : SPOIdx n K → ℝ
  | .inl (q, _) => (spoPoly n K).coeff q.val / (n : ℝ) ^ (K - q.val)
  | .inr (.inl (j, _)) => γ j.val
  | .inr (.inr _) => -W

/-- `π` acts on gate indices by `f ↦ π ∘ f`. -/
def spoAct (K : ℕ) (π : Equiv.Perm (Fin n)) : Equiv.Perm (SPOIdx n K) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) ((Equiv.refl _).arrowCongr π))
    (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) ((Equiv.refl _).arrowCongr π))
      (Equiv.refl _))

noncomputable def spoCirc (n K : ℕ) (γ : ℕ → ℝ) (W : ℝ) : Circuit n :=
  famCircuit (spoA (n := n) K) (spoΘ K) (spoW K γ W) 0

theorem arrowCongr_refl_apply {K : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin K → Fin n) :
    (Equiv.refl (Fin K)).arrowCongr π f = π ∘ f := by
  ext i; simp [Equiv.arrowCongr_apply]

theorem spoCirc_symmetric (K : ℕ) (γ : ℕ → ℝ) (W : ℝ) : (spoCirc n K γ W).Symmetric := by
  refine famCircuit_symmetric _ _ _ _ (spoAct K) ?_ ?_ ?_
  · intro π i
    rcases i with ⟨q, f⟩ | ⟨j, f⟩ | u
    · show isoWt (rimg q.val ((Equiv.refl (Fin K)).arrowCongr π f)) = π • isoWt (rimg q.val f)
      rw [arrowCongr_refl_apply, rimg_comp, isoWt_map]
    · show isoWt (rimg j.val ((Equiv.refl (Fin K)).arrowCongr π f))ᶜ =
        π • isoWt (rimg j.val f)ᶜ
      rw [arrowCongr_refl_apply, rimg_comp, compl_map_perm, isoWt_map]
    · show onesWt = π • onesWt
      funext e; rfl
  · intro π i
    rcases i with ⟨q, f⟩ | ⟨j, f⟩ | u <;> rfl
  · intro π i
    rcases i with ⟨q, f⟩ | ⟨j, f⟩ | u <;> rfl

theorem isSupport_onesWt : IsSupport (onesWt (n := n)) ∅ := by
  intro π _
  funext e; rfl

theorem spoCirc_support (K : ℕ) (γ : ℕ → ℝ) (W : ℝ) (j : Fin (spoCirc n K γ W).s) :
    ∃ S : Finset (Fin n), IsSupport ((spoCirc n K γ W).a j) S ∧ S.card ≤ K := by
  show ∃ S, IsSupport (spoA K ((Fintype.equivFin (SPOIdx n K)).symm j)) S ∧ S.card ≤ K
  generalize (Fintype.equivFin (SPOIdx n K)).symm j = i
  rcases i with ⟨q, f⟩ | ⟨j, f⟩ | u
  · exact ⟨rimg q.val f, isSupport_isoWt _, (card_rimg_le _ f).trans q.isLt.le⟩
  · refine ⟨rimg j.val f, ?_, (card_rimg_le _ f).trans (Nat.lt_succ_iff.mp j.isLt)⟩
    have := isSupport_isoWt_compl (rimg j.val f)ᶜ
    rwa [compl_compl] at this
  · exact ⟨∅, isSupport_onesWt, by simp⟩

/-! ## The top sum -/

/-- `φ_j(G) = #{f : Act(G) ⊆ f({0,…,j−1})}`, written with `Act = V ∖ Iso`. -/
noncomputable def phi (K j : ℕ) (G : SimpleGraph (Fin n)) : ℝ := by
  classical exact ((univ.filter fun f : Fin K → Fin n => (rimg j f)ᶜ ⊆ isoSet G).card : ℝ)

noncomputable def spoT (K : ℕ) (γ : ℕ → ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  (spoPoly n K).eval (isoCount G : ℝ) + ∑ j ∈ range (K + 1), γ j * phi K j G

theorem gate_onesWt (θ : ℝ) (G : SimpleGraph (Fin n)) :
    gate onesWt θ G = if θ ≤ (ecount G : ℝ) then 1 else 0 := by
  unfold gate dot
  simp only [onesWt, one_mul, ← ecount_eq_sum_ind]

theorem spoCirc_L {K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (γ : ℕ → ℝ) (W : ℝ)
    (G : SimpleGraph (Fin n)) :
    (spoCirc n K γ W).L G = spoT K γ G - W * (if (K : ℝ) + 1 ≤ (ecount G : ℝ) then 1 else 0) := by
  classical
  unfold spoCirc
  rw [famCircuit_L, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [spoA, spoΘ, spoW, gate_isoWt, gate_onesWt, Fintype.univ_punit, sum_singleton]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1 : ∀ q : Fin K, (∑ f : Fin K → Fin n, (spoPoly n K).coeff q.val / (n : ℝ) ^ (K - q.val) *
      (if rimg q.val f ⊆ isoSet G then (1 : ℝ) else 0)) =
      (spoPoly n K).coeff q.val * (isoCount G : ℝ) ^ q.val := by
    intro q
    rw [← Finset.mul_sum, Finset.sum_boole, count_rimg q.isLt.le, ← isoCount_eq_card]
    push_cast
    field_simp
  have h2 : ∀ j : Fin (K + 1), (∑ f : Fin K → Fin n, γ j.val *
      (if (rimg j.val f)ᶜ ⊆ isoSet G then (1 : ℝ) else 0)) = γ j.val * phi K j.val G := by
    intro j
    rw [← Finset.mul_sum, Finset.sum_boole]
    rfl
  rw [Finset.sum_congr rfl (fun q _ => h1 q), Finset.sum_congr rfl (fun j _ => h2 j),
    Fin.sum_univ_eq_sum_range (fun q => (spoPoly n K).coeff q * (isoCount G : ℝ) ^ q) K,
    Fin.sum_univ_eq_sum_range (fun j => γ j * phi K j G) (K + 1),
    ← eval_eq_sum_range' (spoPoly_natDegree n hK)]
  unfold spoT
  ring

/-! ## The counts `φ_j` -/

theorem card_act (G : SimpleGraph (Fin n)) : (isoSet G)ᶜ.card = nuCount G := by
  rw [card_compl, Fintype.card_fin, ← isoCount_eq_card]
  have := nuCount_add_isoCount G
  omega

theorem phi_zero {K j : ℕ} (G : SimpleGraph (Fin n)) (hj : j < nuCount G) : phi K j G = 0 := by
  classical
  unfold phi
  rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro f _ hsub
  have hA : (isoSet G)ᶜ ⊆ rimg j f := by
    intro v hv
    by_contra hvr
    exact (mem_compl.mp hv) (hsub (mem_compl.mpr hvr))
  have := card_le_card hA
  rw [card_act] at this
  have := card_rimg_le j f
  omega

theorem phi_le {K j : ℕ} (G : SimpleGraph (Fin n)) : phi K j G ≤ (n : ℝ) ^ K := by
  classical
  unfold phi
  have : (univ.filter fun f : Fin K → Fin n => (rimg j f)ᶜ ⊆ isoSet G).card ≤ n ^ K := by
    refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact_mod_cast this

theorem phi_nonneg {K j : ℕ} (G : SimpleGraph (Fin n)) : 0 ≤ phi K j G := by
  unfold phi; exact Nat.cast_nonneg _

theorem one_le_phi {K j : ℕ} (hn : 1 ≤ n) (hjK : j ≤ K) (G : SimpleGraph (Fin n))
    (hj : nuCount G ≤ j) : 1 ≤ phi K j G := by
  classical
  set A := (isoSet G)ᶜ with hAdef
  have hAc : A.card = nuCount G := card_act G
  let e := A.equivFin
  let f : Fin K → Fin n := fun i =>
    if h : i.val < A.card then (e.symm ⟨i.val, h⟩).1 else ⟨0, hn⟩
  have hf : (rimg j f)ᶜ ⊆ isoSet G := by
    intro v hv
    by_contra hvi
    have hvA : v ∈ A := mem_compl.mpr hvi
    apply mem_compl.mp hv
    set i := e ⟨v, hvA⟩
    have hi : i.val < A.card := i.isLt
    unfold rimg lowF
    refine mem_image.mpr ⟨⟨i.val, by omega⟩, by simp; omega, ?_⟩
    simp only [f, dif_pos hi]
    have : (⟨i.val, hi⟩ : Fin A.card) = i := rfl
    rw [this, Equiv.symm_apply_apply]
  unfold phi
  have : 0 < (univ.filter fun f : Fin K → Fin n => (rimg j f)ᶜ ⊆ isoSet G).card :=
    card_pos.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
  exact_mod_cast this

/-! ## The sign of the top sum -/

/-- `Σ_{y ≤ 2K} |Q(y)|`, a bound for `|P(I)|` on every graph with `ν ≤ K`. -/
noncomputable def Pmax (K : ℕ) : ℝ := ∑ y ∈ range (2 * K + 1), |Qr (K - 1) y|

noncomputable def bigM (n K : ℕ) : ℝ := (K : ℝ) * (n : ℝ) ^ K + Pmax K + 1

noncomputable def spoγ (n K : ℕ) (j : ℕ) : ℝ := (-1 : ℝ) ^ (j + 1) * bigM n K ^ (K + 1 - j)

theorem iso_shift (G : SimpleGraph (Fin n)) {K : ℕ} (h : nuCount G ≤ 2 * K) :
    (isoCount G : ℝ) - ((n : ℝ) - 2 * K) = ((2 * K - nuCount G : ℕ) : ℝ) := by
  have h1 := nuCount_add_isoCount G
  have h2 : (nuCount G : ℝ) + isoCount G = n := by exact_mod_cast h1
  rw [Nat.cast_sub h]
  push_cast
  linarith

theorem neg_one_pow_mul_self (a : ℕ) : (-1 : ℝ) ^ a * (-1) ^ a = 1 := by
  rw [← mul_pow]; norm_num

/-- **The sign lemma.** On every graph with at most `K` edges, `(−1)^{ν+1} T(G) ≥ 1`. -/
theorem spoT_sign {K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (G : SimpleGraph (Fin n))
    (hG : ecount G ≤ K) : 1 ≤ (-1 : ℝ) ^ (nuCount G + 1) * spoT K (spoγ n K) G := by
  set ν := nuCount G with hν
  have hν2 : ν ≤ 2 * K := (nuCount_le G).trans (by omega)
  have hev : (spoPoly n K).eval (isoCount G : ℝ) =
      (-1 : ℝ) ^ K * Qr (K - 1) ((2 * K - ν : ℕ) : ℝ) := by
    rw [spoPoly_eval, iso_shift G hν2]
  unfold spoT
  rw [hev]
  rcases Nat.lt_or_ge K ν with hbig | hsmall
  · -- `K + 1 ≤ ν ≤ 2K`: family 2 vanishes, the polynomial has the right sign
    have hz : ∑ j ∈ range (K + 1), spoγ n K j * phi K j G = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        rw [phi_zero G (by have := mem_range.mp hj; omega), mul_zero])
    rw [hz, add_zero]
    have hs := Qr_sign (D := K - 1) (y := 2 * K - ν) (by omega)
    have hexp : (-1 : ℝ) ^ (ν + 1) * (-1) ^ K = (-1) ^ (K - 1 - (2 * K - ν)) := by
      rw [← pow_add, show ν + 1 + K = (K - 1 - (2 * K - ν)) + 2 * (K + 1) by omega, pow_add,
        pow_mul]
      norm_num
    calc (1 : ℝ) ≤ (-1) ^ (K - 1 - (2 * K - ν)) * Qr (K - 1) ((2 * K - ν : ℕ) : ℝ) := hs
      _ = _ := by rw [← hexp]; ring
  · -- `ν ≤ K`: the `j = ν` term of family 2 dominates
    set M := bigM n K with hM
    set B := (n : ℝ) ^ K with hB
    have hB0 : 0 ≤ B := by positivity
    have hP0 : 0 ≤ Pmax K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hM1 : 1 ≤ M := by
      rw [hM, bigM]; have : 0 ≤ (K : ℝ) * (n : ℝ) ^ K := by positivity
      linarith
    set X := M ^ (K - ν) with hX
    have hX1 : 1 ≤ X := one_le_pow₀ hM1
    -- the polynomial term
    have hQ1 : 1 ≤ Qr (K - 1) ((2 * K - ν : ℕ) : ℝ) := Qr_ge_one_of_le (by omega)
    have hQle : Qr (K - 1) ((2 * K - ν : ℕ) : ℝ) ≤ Pmax K := by
      unfold Pmax
      have := Finset.single_le_sum (f := fun y : ℕ => |Qr (K - 1) (y : ℝ)|)
        (fun _ _ => abs_nonneg _) (mem_range.mpr (show 2 * K - ν < 2 * K + 1 by omega))
      exact (le_abs_self _).trans this
    have hpoly : -Pmax K ≤ (-1 : ℝ) ^ (ν + 1) * ((-1) ^ K * Qr (K - 1) ((2 * K - ν : ℕ) : ℝ)) := by
      have habs : |(-1 : ℝ) ^ (ν + 1) * ((-1) ^ K * Qr (K - 1) ((2 * K - ν : ℕ) : ℝ))| ≤ Pmax K := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul,
          one_mul, abs_of_pos (by linarith)]
        exact hQle
      exact neg_le_of_abs_le habs
    -- family 2
    set a : ℕ → ℝ := fun j => (-1 : ℝ) ^ (ν + 1) * (spoγ n K j * phi K j G) with ha
    have haν : M * X ≤ a ν := by
      have hφ := one_le_phi (K := K) (j := ν) hn hsmall G le_rfl
      simp only [ha, spoγ]
      have : (-1 : ℝ) ^ (ν + 1) * ((-1) ^ (ν + 1) * M ^ (K + 1 - ν) * phi K ν G) =
          M ^ (K + 1 - ν) * phi K ν G := by
        rw [← mul_assoc, ← mul_assoc, neg_one_pow_mul_self, one_mul]
      rw [this, show K + 1 - ν = (K - ν) + 1 by omega, pow_succ]
      have hX0 : 0 ≤ M ^ (K - ν) * M := by positivity
      nlinarith
    have hrest : ∀ j ∈ (range (K + 1)).erase ν, -(X * B) ≤ a j := by
      intro j hj
      rcases Nat.lt_or_ge j ν with hlt | hge
      · simp only [ha, phi_zero G hlt, mul_zero]
        have : 0 ≤ X * B := by positivity
        linarith
      · have hjν : ν < j := lt_of_le_of_ne hge (Ne.symm (mem_erase.mp hj).1)
        have hjK : j ≤ K := by have := mem_range.mp (mem_erase.mp hj).2; omega
        have habs : |a j| ≤ X * B := by
          simp only [ha, spoγ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rw [abs_of_nonneg (phi_nonneg G), abs_of_nonneg (by positivity)]
          have h1 : M ^ (K + 1 - j) ≤ X := pow_le_pow_right₀ hM1 (by omega)
          have h2 := phi_le (K := K) (j := j) G
          have h3 : 0 ≤ phi K j G := phi_nonneg G
          nlinarith
        exact neg_le_of_abs_le habs
    have hsum : ∑ j ∈ range (K + 1), (-1 : ℝ) ^ (ν + 1) * (spoγ n K j * phi K j G) ≥
        M * X - K * (X * B) := by
      have hsplit := Finset.add_sum_erase (range (K + 1)) a (mem_range.mpr (by omega : ν < K + 1))
      have hlow : ∑ j ∈ (range (K + 1)).erase ν, a j ≥ ∑ _j ∈ (range (K + 1)).erase ν, -(X * B) :=
        Finset.sum_le_sum hrest
      rw [sum_const, card_erase_of_mem (mem_range.mpr (by omega)), card_range,
        Nat.add_sub_cancel, nsmul_eq_mul] at hlow
      show ∑ j ∈ range (K + 1), a j ≥ _
      rw [← hsplit]
      linarith
    rw [mul_add, Finset.mul_sum]
    have hMdef : M = (K : ℝ) * B + Pmax K + 1 := by rw [hM, bigM]
    have hPX : Pmax K ≤ Pmax K * X := le_mul_of_one_le_right hP0 hX1
    nlinarith

/-! ## The circuit computes `SPO_{n,K}` -/

noncomputable def spoWbig (n K : ℕ) : ℝ := 1 + ∑ G : SimpleGraph (Fin n), |spoT K (spoγ n K) G|

/-- **The `SPO` circuit.** -/
noncomputable def spoCircuit (n K : ℕ) : Circuit n := spoCirc n K (spoγ n K) (spoWbig n K)

theorem spoCircuit_computes {K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) :
    (spoCircuit n K).Computes (SPO K) := by
  classical
  intro G
  unfold Circuit.Accepts spoCircuit
  rw [spoCirc_L hn hK]
  show (0 : ℝ) ≤ _ ↔ _
  by_cases hm : ecount G ≤ K
  · have hlt : ¬ ((K : ℝ) + 1 ≤ (ecount G : ℝ)) := by
      have : (ecount G : ℝ) ≤ K := by exact_mod_cast hm
      linarith
    rw [if_neg hlt, mul_zero, sub_zero]
    have hs := spoT_sign hn hK G hm
    unfold SPO
    rcases Nat.even_or_odd (nuCount G) with he | ho
    · have hpow : (-1 : ℝ) ^ (nuCount G + 1) = -1 := by rw [pow_succ, he.neg_one_pow]; ring
      rw [hpow] at hs
      constructor
      · intro h; linarith
      · rintro ⟨-, h⟩; exact absurd h (Nat.not_odd_iff_even.mpr he)
    · have hpow : (-1 : ℝ) ^ (nuCount G + 1) = 1 := by rw [pow_succ, ho.neg_one_pow]; ring
      rw [hpow, one_mul] at hs
      exact ⟨fun _ => ⟨hm, ho⟩, fun _ => by linarith⟩
  · have hle : (K : ℝ) + 1 ≤ (ecount G : ℝ) := by
      have : K + 1 ≤ ecount G := by omega
      exact_mod_cast this
    rw [if_pos hle, mul_one]
    have hW : |spoT K (spoγ n K) G| ≤ ∑ H : SimpleGraph (Fin n), |spoT K (spoγ n K) H| :=
      Finset.single_le_sum (f := fun H => |spoT K (spoγ n K) H|) (fun _ _ => abs_nonneg _)
        (mem_univ G)
    have := le_abs_self (spoT K (spoγ n K) G)
    unfold spoWbig
    unfold SPO
    constructor
    · intro h; linarith
    · rintro ⟨h, -⟩; exact absurd h hm

/-- **Step X1.2 (upper bound), every `n ≥ 1` and `K ≥ 1`**: a symmetric circuit computes
`SPO_{n,K}` with every bottom vector supported on at most `K` vertices. -/
theorem levelOK_SPO_le {K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) : LevelOK (SPO (n := n) K) K :=
  ⟨spoCircuit n K, spoCirc_symmetric K _ _, spoCircuit_computes hn hK,
    spoCirc_support K _ _⟩

theorem cstar_SPO_le {K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) : cstar (SPO (n := n) K) ≤ K :=
  cstar_le (levelOK_SPO_le hn hK)

end SymmetricThresholdCircuits
