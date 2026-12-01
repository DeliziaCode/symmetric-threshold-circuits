import SymmetricThresholdCircuits.Basic

/-!
# Satisfiability guard: an explicit symmetric circuit for `⊕ISO_n`

Proposition `prop:D`(1) of the paper: for every `n` there is an `S_n`-symmetric weighted THR∘THR circuit
with `2^n − 1` bottom gates computing `⊕ISO_n`. One gate per nonempty vertex set `U`:
`g_U = [Σ_{e ∩ U ≠ ∅} x_e ≤ 0]` (every vertex of `U` is isolated), top weight `(−2)^{|U|−1}`,
top threshold `1`. Then `L(G) = Σ_{∅ ≠ U ⊆ I} (−2)^{|U|−1} = (1 − (−1)^{|I|})/2`,
`I` the set of isolated vertices.

This shows the hypotheses of `theoremA_ISO` (`Symmetric` and `Computes ParityISO`) are
satisfiable for the definitions in `TheoremA.lean`, so the least-support gate bound is not vacuous.
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n : ℕ}

/-- The edge `e` meets the vertex set `U`. -/
def Meets (U : Finset (Fin n)) (e : Edge n) : Prop := ∃ u ∈ U, u ∈ e.1

/-- Weight vector of `g_U`: `−1` on edges meeting `U`, `0` elsewhere (threshold `0`). -/
noncomputable def isoWt (U : Finset (Fin n)) : Wt n := by
  classical exact fun e => if Meets U e then -1 else 0

/-- The isolated vertices of `G`. -/
noncomputable def isoSet (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical exact univ.filter fun v => ∀ u, ¬ G.Adj v u

theorem isoCount_eq_card (G : SimpleGraph (Fin n)) : isoCount G = (isoSet G).card := rfl

/-- `g_U(G) = 1` iff every vertex of `U` is isolated in `G`. -/
theorem gate_isoWt (U : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    gate (isoWt U) 0 G = if U ⊆ isoSet G then 1 else 0 := by
  classical
  have hterm : ∀ e : Edge n, isoWt U e * ind G e ≤ 0 := by
    intro e
    unfold isoWt ind
    split_ifs <;> norm_num
  have key : (0 ≤ dot (isoWt U) G) ↔ U ⊆ isoSet G := by
    unfold dot
    rw [show (0 ≤ ∑ e, isoWt U e * ind G e) ↔ (∑ e, isoWt U e * ind G e) = 0 from
      ⟨fun h => le_antisymm (Finset.sum_nonpos (fun e _ => hterm e)) h, fun h => h.ge⟩,
      Finset.sum_eq_zero_iff_of_nonpos (fun e _ => hterm e)]
    constructor
    · intro h u hu
      simp only [isoSet, mem_filter, mem_univ, true_and]
      intro v huv
      have hne : ¬ (s(u, v)).IsDiag := by simpa using huv.ne
      have := h ⟨s(u, v), hne⟩ (mem_univ _)
      have hm : Meets U ⟨s(u, v), hne⟩ := ⟨u, hu, Sym2.mem_mk_left u v⟩
      have he : s(u, v) ∈ G.edgeSet := huv
      simp [isoWt, ind, hm, he] at this
    · intro h e _
      by_cases hm : Meets U e
      · obtain ⟨u, hu, hue⟩ := hm
        have hiso := h hu
        simp only [isoSet, mem_filter, mem_univ, true_and] at hiso
        have he : e.1 ∉ G.edgeSet := by
          intro hmem
          obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hue
          rw [hv] at hmem
          exact hiso v hmem
        simp [ind, he]
      · simp [isoWt, hm]
  unfold gate
  by_cases h : U ⊆ isoSet G
  · rw [ite_eq_left (key.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (key.mp h')), ite_eq_right h]

/-- The gate index type: nonempty vertex sets. -/
abbrev NeSet (n : ℕ) := {U : Finset (Fin n) // U.Nonempty}

theorem card_neSet (n : ℕ) : Fintype.card (NeSet n) = 2 ^ n - 1 := by
  classical
  rw [Fintype.card_subtype]
  have : (univ.filter fun U : Finset (Fin n) => U.Nonempty) = univ.erase ∅ := by
    ext U
    simp [Finset.nonempty_iff_ne_empty]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]

/-- `S_n` acts on nonempty vertex sets. -/
def permNe (π : Equiv.Perm (Fin n)) : Equiv.Perm (NeSet n) :=
  (Equiv.finsetCongr π).subtypeEquiv (fun U => by simp [Equiv.finsetCongr_apply])

theorem isoWt_map (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
    isoWt (U.map π.toEmbedding) = π • isoWt U := by
  classical
  funext e
  rw [smul_wt_apply]
  have hiff : Meets (U.map π.toEmbedding) e ↔ Meets U (π⁻¹ • e) := by
    constructor
    · rintro ⟨u, hu, hue⟩
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      refine ⟨u', hu', ?_⟩
      rw [smul_edge_val, Sym2.mem_map]
      exact ⟨π u', hue, by simp⟩
    · rintro ⟨u', hu', hue⟩
      rw [smul_edge_val, Sym2.mem_map] at hue
      obtain ⟨x, hx, hxu⟩ := hue
      refine ⟨x, Finset.mem_map.mpr ⟨u', hu', ?_⟩, hx⟩
      rw [← hxu]
      simp
  unfold isoWt
  by_cases h : Meets U (π⁻¹ • e)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- The equivalence from gate indices `Fin (2^n − 1)` to nonempty vertex sets. -/
noncomputable def neEquiv (n : ℕ) : NeSet n ≃ Fin (2 ^ n - 1) :=
  Fintype.equivFinOfCardEq (card_neSet n)

/-- **Proposition D(1)'s circuit**: `2^n − 1` bottom gates. -/
noncomputable def isoCircuit (n : ℕ) : Circuit n where
  s := 2 ^ n - 1
  a j := isoWt ((neEquiv n).symm j).1
  θ _ := 0
  w j := (-2 : ℝ) ^ (((neEquiv n).symm j).1.card - 1)
  θtop := 1

theorem isoCircuit_s (n : ℕ) : (isoCircuit n).s = 2 ^ n - 1 := rfl

theorem isoCircuit_symmetric (n : ℕ) : (isoCircuit n).Symmetric := by
  intro π
  let σ : Equiv.Perm (Fin (2 ^ n - 1)) := (neEquiv n).symm.trans ((permNe π).trans (neEquiv n))
  refine ⟨σ, fun j => ?_⟩
  have hj : (neEquiv n).symm (σ j) = permNe π ((neEquiv n).symm j) :=
    (neEquiv n).symm_apply_apply (permNe π ((neEquiv n).symm j))
  show isoWt ((neEquiv n).symm (σ j)).1 = π • isoWt ((neEquiv n).symm j).1 ∧ (0 : ℝ) = 0 ∧
    (-2 : ℝ) ^ (((neEquiv n).symm (σ j)).1.card - 1) =
      (-2 : ℝ) ^ (((neEquiv n).symm j).1.card - 1)
  rw [hj]
  refine ⟨isoWt_map π _, rfl, ?_⟩
  simp [permNe, Equiv.subtypeEquiv_apply, Equiv.finsetCongr_apply]

/-- `L(G) = (1 − (−1)^{|I|})/2`, in the form `−2·L(G) = (−1)^{|I|} − 1`. -/
theorem isoCircuit_L (G : SimpleGraph (Fin n)) :
    -2 * (isoCircuit n).L G = (-1) ^ (isoSet G).card - 1 := by
  classical
  show -2 * (∑ j : Fin (2 ^ n - 1), (-2 : ℝ) ^ (((neEquiv n).symm j).1.card - 1) *
    gate (isoWt ((neEquiv n).symm j).1) 0 G) = _
  set I := isoSet G
  simp only [gate_isoWt]
  rw [← Equiv.sum_comp (neEquiv n)]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.mul_sum]
  have h1 : ∀ U : NeSet n, -2 * ((-2 : ℝ) ^ (U.1.card - 1) * (if U.1 ⊆ I then 1 else 0)) =
      (if U.1 ⊆ I then (-2 : ℝ) ^ U.1.card else 0) := by
    intro U
    have hc : U.1.card = (U.1.card - 1) + 1 := (Nat.succ_pred_eq_of_pos U.2.card_pos).symm
    split_ifs
    · rw [hc, pow_succ]; simp; ring
    · simp
  rw [Finset.sum_congr rfl (fun U _ => h1 U)]
  rw [← Finset.sum_subtype (univ.filter fun U : Finset (Fin n) => U.Nonempty) (by simp)
    (fun U => if U ⊆ I then (-2 : ℝ) ^ U.card else 0)]
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin n)))
    (fun U => U.Nonempty) (fun U => if U ⊆ I then (-2 : ℝ) ^ U.card else 0)
  have hempty : (univ.filter fun U : Finset (Fin n) => ¬ U.Nonempty) = {∅} := by
    ext U; simp [Finset.not_nonempty_iff_eq_empty]
  rw [hempty, Finset.sum_singleton] at hsplit
  have htot : (∑ U : Finset (Fin n), if U ⊆ I then (-2 : ℝ) ^ U.card else 0) =
      (-1) ^ I.card := by
    rw [← Finset.sum_filter, show (univ.filter fun U : Finset (Fin n) => U ⊆ I) = I.powerset by
      ext U; simp]
    have := Finset.sum_pow_mul_eq_add_pow (-2 : ℝ) 1 I
    simp only [one_pow, mul_one] at this
    rw [this]; norm_num
  simp only [Finset.empty_subset, ite_true, Finset.card_empty, pow_zero] at hsplit
  linarith

/-- **Proposition D(1)**: the circuit computes `⊕ISO_n` on every graph. -/
theorem isoCircuit_computes (n : ℕ) : (isoCircuit n).Computes ParityISO := by
  intro G
  have hL := isoCircuit_L (n := n) G
  unfold Circuit.Accepts ParityISO
  rw [isoCount_eq_card]
  rcases Nat.even_or_odd (isoSet G).card with he | ho
  · rw [he.neg_one_pow] at hL
    have : (isoCircuit n).L G = 0 := by linarith
    show (1 : ℝ) ≤ (isoCircuit n).L G ↔ _
    rw [this]
    simp [Nat.not_odd_iff_even.mpr he]
  · rw [ho.neg_one_pow] at hL
    have : (isoCircuit n).L G = 1 := by linarith
    show (1 : ℝ) ≤ (isoCircuit n).L G ↔ _
    rw [this]
    simp [ho]

/-- **Satisfiability guard for the least-support bound** (`⊕ISO`): for every `n` the hypotheses of
`theoremA_ISO` hold for some circuit, which has exactly `2^n − 1` bottom gates. -/
theorem theoremA_ISO_hyps_satisfiable (n : ℕ) :
    ∃ C : Circuit n, C.s = 2 ^ n - 1 ∧ C.Symmetric ∧ C.Computes ParityISO :=
  ⟨isoCircuit n, rfl, isoCircuit_symmetric n, isoCircuit_computes n⟩

end SymmetricThresholdCircuits
