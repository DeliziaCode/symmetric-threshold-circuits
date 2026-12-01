import SymmetricThresholdCircuits.TheoremA
import SymmetricThresholdCircuits.Lemma3
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Gate bound `2^r` for `r = ⌊n/(10 log₂ n)⌋`

**Statement.** For every `n ≥ 59` and `r = ⌊n/(10 log₂ n)⌋`, every `S_n`-symmetric weighted
THR∘THR circuit computing `⊕ISO_n` (`⊕TRI_n`, `⊕COMP_n`) has a bottom gate whose weight vector
has orbit size `≥ 2^r`, hence at least `2^r` bottom gates.

Route: `TheoremA.lean` gives a gate `j` whose weight vector has no support of size `< ⌊n/4⌋`;
`small_orbit_support` (Lemma 3 in the form (0), (i), (ii′), `Lemma3.lean`) turns an orbit
`< 2^r` into a support `< 14 r`. So any `r` with `14 r ≤ ⌊n/4⌋` works
(`theoremB_of_family`), and for `n ≥ 59`, `14 ⌊n/(10 log₂ n)⌋ ≤ ⌊n/4⌋` because
`log₂ n ≥ log₂ 59 > 5.6`. The same general statement also gives `2^⌊n/56⌋` for every `n ≥ 4`
(`theoremB_lin_*`), which is stronger than the paper's `r` for large `n` and comes from using
`2^k` in place of `k!` in Lemma 3(ii).
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n : ℕ}

/-- The `2^r` gate bound for any target that equals the parity of `t + κ` on the hard family, for any
`r` with `14 r ≤ ⌊n/4⌋`: some gate's weight vector has orbit `≥ 2^r`, so `s ≥ 2^r`. -/
theorem theoremB_of_family (hn : 4 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (f : SimpleGraph (Fin n) → Prop)
    (hf : ∃ κ : ℕ, ∀ t ≤ n / 4, (f (hard n t) ↔ Odd (t + κ)))
    (hC : C.Computes f) (r : ℕ) (hr : 14 * r ≤ n / 4) :
    (∃ j, 2 ^ r ≤ (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard) ∧ 2 ^ r ≤ C.s := by
  obtain ⟨j, hj⟩ := theoremA_of_family hn C hsym f hf hC
  have horb : 2 ^ r ≤ (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard := by
    rw [← card_orbF]
    by_contra hlt
    push Not at hlt
    obtain ⟨S, hS, hScard⟩ := small_orbit_support (C.a j) r hlt
    have := hj S hS
    omega
  exact ⟨⟨j, horb⟩, le_trans horb (C.orbit_ncard_le hsym j)⟩

/-- `14 ⌊n/(10 log₂ n)⌋ ≤ ⌊n/4⌋` for every `n ≥ 59`. -/
theorem theoremB_numeric (hn : 59 ≤ n) :
    14 * ⌊(n : ℝ) / (10 * Real.logb 2 n)⌋₊ ≤ n / 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- `log₂ n ≥ 28/5`, from `n^5 ≥ 59^5 ≥ 2^28`
  have hlog : (28 : ℝ) / 5 ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ (28 : ℕ) ≤ (n : ℝ) ^ (5 : ℕ) := by
      have : (2 : ℕ) ^ 28 ≤ n ^ 5 :=
        le_trans (by norm_num) (Nat.pow_le_pow_left hn 5)
      exact_mod_cast this
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
    push_cast at h2
    linarith
  have hL : 0 < Real.logb 2 n := by linarith
  set x : ℝ := (n : ℝ) / (10 * Real.logb 2 n) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxle : 56 * x ≤ n := by
    rw [hx, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have h56 : 56 * ⌊x⌋₊ ≤ n := by
    have : (56 * ⌊x⌋₊ : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  omega

/-- **Gate bound `2^r`, `⊕ISO`.** For every `n ≥ 59`, an `S_n`-symmetric weighted THR∘THR
circuit computing `⊕ISO_n` has at least `2^⌊n/(10 log₂ n)⌋` bottom gates. -/
theorem theoremB_ISO (hn : 59 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityISO) :
    2 ^ ⌊(n : ℝ) / (10 * Real.logb 2 n)⌋₊ ≤ C.s := by
  obtain ⟨κ, hκ⟩ := hard_iso n
  exact (theoremB_of_family (by omega) C hsym _
    ⟨κ, fun t ht => by simp [ParityISO, hκ t ht]⟩ hC _ (theoremB_numeric hn)).2

theorem theoremB_TRI (hn : 59 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityTRI) :
    2 ^ ⌊(n : ℝ) / (10 * Real.logb 2 n)⌋₊ ≤ C.s := by
  obtain ⟨κ, hκ⟩ := hard_tri n
  exact (theoremB_of_family (by omega) C hsym _
    ⟨κ, fun t ht => by simp [ParityTRI, hκ t ht]⟩ hC _ (theoremB_numeric hn)).2

theorem theoremB_COMP (hn : 59 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityCOMP) :
    2 ^ ⌊(n : ℝ) / (10 * Real.logb 2 n)⌋₊ ≤ C.s := by
  obtain ⟨κ, hκ⟩ := hard_comp n
  exact (theoremB_of_family (by omega) C hsym _
    ⟨κ, fun t ht => by simp [ParityCOMP, hκ t ht]⟩ hC _ (theoremB_numeric hn)).2

/-! ## The linear form (a by-product of Lemma 3(ii′)) -/

theorem linear_numeric (n : ℕ) : 14 * (n / 56) ≤ n / 4 := by omega

/-- For every `n ≥ 4`, `⊕ISO_n` needs `≥ 2^⌊n/56⌋` bottom gates in the symmetric model. -/
theorem theoremB_lin_ISO (hn : 4 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityISO) : 2 ^ (n / 56) ≤ C.s := by
  obtain ⟨κ, hκ⟩ := hard_iso n
  exact (theoremB_of_family hn C hsym _
    ⟨κ, fun t ht => by simp [ParityISO, hκ t ht]⟩ hC _ (linear_numeric n)).2

theorem theoremB_lin_TRI (hn : 4 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityTRI) : 2 ^ (n / 56) ≤ C.s := by
  obtain ⟨κ, hκ⟩ := hard_tri n
  exact (theoremB_of_family hn C hsym _
    ⟨κ, fun t ht => by simp [ParityTRI, hκ t ht]⟩ hC _ (linear_numeric n)).2

theorem theoremB_lin_COMP (hn : 4 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityCOMP) : 2 ^ (n / 56) ≤ C.s := by
  obtain ⟨κ, hκ⟩ := hard_comp n
  exact (theoremB_of_family hn C hsym _
    ⟨κ, fun t ht => by simp [ParityCOMP, hκ t ht]⟩ hC _ (linear_numeric n)).2

end SymmetricThresholdCircuits
