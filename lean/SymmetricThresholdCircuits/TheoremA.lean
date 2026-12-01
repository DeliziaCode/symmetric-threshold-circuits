import SymmetricThresholdCircuits.Lemma4

/-!
# Least-support bound for symmetric circuits on the hard family

This file proves the final step (by finite differences instead of the intermediate value theorem)
and assembles the theorem from the averaging lemma (`Basic.lean`), `Lemma2.lean`,
`Lemma4.lean` and `Family.lean`. Nothing is left unproved and no axiom is added.
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n : ℕ}

/-! ## Step A.5 (the polynomial step), proved by finite differences -/

/-- A real polynomial of degree `< T` cannot have a threshold that equals the parity of
`t + κ` at every `t = 0, …, T` (`T ≥ 1`). -/
theorem no_low_degree_parity (T : ℕ) (hT : 1 ≤ T) (P : Polynomial ℝ) (hP : P.natDegree < T)
    (θ : ℝ) (κ : ℕ) (h : ∀ t ≤ T, (θ ≤ P.eval (t : ℝ) ↔ Odd (t + κ))) : False := by
  set Q : Polynomial ℝ := P - Polynomial.C θ with hQ
  have hQdeg : Q.natDegree < T := by
    rw [hQ]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_C.le) hP
  have hzero := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQdeg) 0
  rw [fwdDiff_iter_eq_sum_shift] at hzero
  simp only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one] at hzero
  -- the sign `δ = (-1)^(T+κ+1)` makes every term nonnegative
  set δ : ℝ := (-1) ^ (T + κ + 1) with hδ
  have hterm : ∀ k ∈ range (T + 1),
      0 ≤ δ * ((((-1 : ℤ) ^ (T - k) * (T.choose k : ℤ)) : ℤ) • Q.eval (k : ℝ)) := by
    intro k hk
    have hkT : k ≤ T := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsign : δ * ((-1 : ℝ) ^ (T - k)) = (-1) ^ (k + κ + 1) := by
      rw [hδ, ← pow_add]
      have : T + κ + 1 + (T - k) = (k + κ + 1) + 2 * (T - k) := by omega
      rw [this, pow_add, pow_mul]
      simp
    have hQk : Q.eval (k : ℝ) = P.eval (k : ℝ) - θ := by simp [hQ]
    rw [zsmul_eq_mul]
    push_cast
    have : δ * ((-1) ^ (T - k) * (T.choose k : ℝ) * Q.eval (k : ℝ)) =
        (T.choose k : ℝ) * ((-1) ^ (k + κ + 1) * Q.eval (k : ℝ)) := by
      rw [← hsign]; ring
    rw [this]
    apply mul_nonneg (by positivity)
    rcases Nat.even_or_odd (k + κ) with he | ho
    · have hlt : P.eval (k : ℝ) < θ := by
        by_contra hc
        push Not at hc
        exact (Nat.not_odd_iff_even.mpr he) ((h k hkT).mp hc)
      rw [(he.add_one).neg_one_pow, hQk]
      linarith
    · have hge : θ ≤ P.eval (k : ℝ) := (h k hkT).mpr ho
      rw [(ho.add_one).neg_one_pow, hQk]
      linarith
  -- and the term at a "no" point (`k ∈ {0,1}` with `k + κ` even) is positive
  have hpos : ∃ k ∈ range (T + 1),
      0 < δ * ((((-1 : ℤ) ^ (T - k) * (T.choose k : ℤ)) : ℤ) • Q.eval (k : ℝ)) := by
    obtain ⟨k, hk01, hke⟩ : ∃ k, k ≤ 1 ∧ Even (k + κ) := by
      rcases Nat.even_or_odd κ with he | ho
      · exact ⟨0, by omega, by simpa using he⟩
      · exact ⟨1, le_refl _, by rw [add_comm]; exact ho.add_one⟩
    have hkT : k ≤ T := le_trans hk01 hT
    refine ⟨k, mem_range.mpr (Nat.lt_succ_of_le hkT), ?_⟩
    have hsign : δ * ((-1 : ℝ) ^ (T - k)) = (-1) ^ (k + κ + 1) := by
      rw [hδ, ← pow_add]
      have : T + κ + 1 + (T - k) = (k + κ + 1) + 2 * (T - k) := by omega
      rw [this, pow_add, pow_mul]
      simp
    have hlt : P.eval (k : ℝ) < θ := by
      by_contra hc
      push Not at hc
      exact (Nat.not_odd_iff_even.mpr hke) ((h k hkT).mp hc)
    rw [zsmul_eq_mul]
    push_cast
    have : δ * ((-1) ^ (T - k) * (T.choose k : ℝ) * Q.eval (k : ℝ)) =
        (T.choose k : ℝ) * ((-1) ^ (k + κ + 1) * Q.eval (k : ℝ)) := by
      rw [← hsign]; ring
    rw [this, (hke.add_one).neg_one_pow]
    have hc : (0 : ℝ) < T.choose k := by exact_mod_cast Nat.choose_pos hkT
    have hQk : Q.eval (k : ℝ) = P.eval (k : ℝ) - θ := by simp [hQ]
    rw [hQk]
    nlinarith
  have hsum : 0 < ∑ k ∈ range (T + 1),
      δ * ((((-1 : ℤ) ^ (T - k) * (T.choose k : ℤ)) : ℤ) • Q.eval (k : ℝ)) :=
    Finset.sum_pos' hterm hpos
  rw [← Finset.mul_sum, hzero, mul_zero] at hsum
  exact lt_irrefl _ hsum

/-! ## The least-support bound, assembled from the lemmas -/

/-- The least-support bound for any target that equals the parity of `t + κ` on the hard family. -/
theorem theoremA_of_family (hn : 4 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (f : SimpleGraph (Fin n) → Prop)
    (hf : ∃ κ : ℕ, ∀ t ≤ n / 4, (f (hard n t) ↔ Odd (t + κ)))
    (hC : C.Computes f) :
    ∃ j, ∀ S : Finset (Fin n), IsSupport (C.a j) S → n / 4 ≤ S.card := by
  by_contra hcon
  push Not at hcon
  choose S hS hSc using hcon
  obtain ⟨κ, hκ⟩ := hf
  choose F hF using fun j => lemmaA2 (C.a j) (C.θ j) (S j) (hS j) (ecount (hard n 0))
  choose P hPdeg hPeval using fun j => lemma4 n (S j).card (F j)
  set c : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹
  let Ptot : Polynomial ℝ := Polynomial.C c * ∑ j, Polynomial.C (C.w j) * P j
  have hT : 1 ≤ n / 4 := by omega
  have hdeg : Ptot.natDegree < n / 4 := by
    have hle : Ptot.natDegree ≤ n / 4 - 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have := hPdeg j
      have := hSc j
      omega
    omega
  have heval : ∀ t ≤ n / 4, Ptot.eval (t : ℝ) = C.L (hard n t) := by
    intro t ht
    rw [C.L_eq_avg hsym (hard n t), Finset.sum_comm]
    simp only [Ptot, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.mul_sum, hF j _ (hard_ecount n t), hPeval j t ht]
  apply no_low_degree_parity (n / 4) hT Ptot hdeg C.θtop κ
  intro t ht
  rw [heval t ht]
  exact (hC _).trans (hκ t ht)

/-- **Least-support bound.** Let `n ≥ 4`, `T = ⌊n/4⌋`. If an `S_n`-symmetric weighted THR∘THR
circuit computes `⊕ISO_n` on all `n`-vertex graphs, then some bottom gate's weight vector has
no support of size `< T`. -/
theorem theoremA_ISO (hn : 4 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityISO) :
    ∃ j, ∀ S : Finset (Fin n), IsSupport (C.a j) S → n / 4 ≤ S.card := by
  obtain ⟨κ, hκ⟩ := hard_iso n
  exact theoremA_of_family hn C hsym _ ⟨κ, fun t ht => by simp [ParityISO, hκ t ht]⟩ hC

theorem theoremA_TRI (hn : 4 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityTRI) :
    ∃ j, ∀ S : Finset (Fin n), IsSupport (C.a j) S → n / 4 ≤ S.card := by
  obtain ⟨κ, hκ⟩ := hard_tri n
  exact theoremA_of_family hn C hsym _ ⟨κ, fun t ht => by simp [ParityTRI, hκ t ht]⟩ hC

theorem theoremA_COMP (hn : 4 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityCOMP) :
    ∃ j, ∀ S : Finset (Fin n), IsSupport (C.a j) S → n / 4 ≤ S.card := by
  obtain ⟨κ, hκ⟩ := hard_comp n
  exact theoremA_of_family hn C hsym _ ⟨κ, fun t ht => by simp [ParityCOMP, hκ t ht]⟩ hC

end SymmetricThresholdCircuits
