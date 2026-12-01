import SymmetricThresholdCircuits.DixonMortimerPort.DixonMortimerInequalities

/-!
# Numerics for the small-index theorem (Theorem M) at every `1 ≤ k ≤ n/2`

Integer inequalities used by `TheoremM.lean`. They replace the paper's numerical conditions
(A1)–(A3) of `def:numeric` / `lem:numeric` (long version), which are stated with
the rational `R_s = B / C(n,s)`. Here everything is stated for `B = C(n,k)` and multiplied out.

* `num_reduce`: the reduction `C(n,k)·C(k,s) = C(n,s)·C(n−s,k−s)` (the paper's step M:4).
* `num_orbits`, `num_block`, `num_base`: the three non-alternating outcomes of the core step on a
  big orbit of `d = n − s` points with `1 ≤ s < k`.
* `imprim3`: `C(n,⌊n/2⌋)·b!·(m!)^b ≤ n!` for `n = bm ≥ 9`, `b ≥ 3`, `m ≥ 2` (the paper's
  `lem:imprim` for `r ≥ 3`, by a different proof: Lax's induction on `b`, started at `b = 3`
  for `m ≥ 3` and at `b = 5` for `m = 2`).
* `choose_le_half_factorial`: `C(n,k) ≤ ⌈n/2⌉!` for every `k`, `n = 11` or `n ≥ 13` (condition
  (A3)₀; it fails only at `n ∈ {9, 10, 12}`, as the paper's `lem:numeric`(b) says).

The step-by-step induction lemmas (`imprim_step`) follow the Lax archive's `imprim_aux`
(`SymmetricThresholdCircuits/DixonMortimerPort/DixonMortimerInequalities.lean`, tseppelt/lax-symmetric-depth-reduction @ 54683d1).
-/

namespace SymmetricThresholdCircuits

open Nat Lax461425Proofs.DM

theorem two_le_choose_of_lt {k s : ℕ} (hs : 1 ≤ s) (hsk : s < k) : 2 ≤ k.choose s := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have h1 := Nat.choose_pos (show s' ≤ k' by omega)
  have h2 := Nat.choose_pos (show s' + 1 ≤ k' by omega)
  omega

/-- The paper's step M:4, multiplied out: if `C(d, k−s)·X ≤ C(k,s)·d!` with `d = n − s`, then
`C(n,k)·X·s! ≤ n!`. -/
theorem num_reduce {n k s d X : ℕ} (hsk : s ≤ k) (hd : s + d = n)
    (hX : d.choose (k - s) * X ≤ k.choose s * d !) :
    n.choose k * (X * s !) ≤ n ! := by
  have h1 : n.choose k * k.choose s = n.choose s * d.choose (k - s) := by
    rw [Nat.choose_mul hsk, show n - s = d by omega]
  have h2 : n.choose s * s ! * d ! = n ! := by
    have := Nat.choose_mul_factorial_mul_factorial (show s ≤ n by omega)
    rwa [show n - s = d by omega] at this
  have hpos : 0 < k.choose s := Nat.choose_pos hsk
  have : n.choose k * (X * s !) * k.choose s ≤ n ! * k.choose s := by
    calc n.choose k * (X * s !) * k.choose s
        = (n.choose k * k.choose s) * X * s ! := by ring
      _ = n.choose s * s ! * (d.choose (k - s) * X) := by rw [h1]; ring
      _ ≤ n.choose s * s ! * (k.choose s * d !) := Nat.mul_le_mul_left _ hX
      _ = n ! * k.choose s := by rw [← h2]; ring
  exact Nat.le_of_mul_le_mul_right this hpos

/-- Intransitive core: `|K| ≤ ⌈d/2⌉!·⌊d/2⌋!`. -/
theorem num_orbits {k s d X : ℕ} (hsk : s ≤ k) (hX : X ≤ (d - d / 2)! * (d / 2)!) :
    d.choose (k - s) * X ≤ k.choose s * d ! := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self d 2)
  have h2 := Nat.choose_le_middle (k - s) d
  have h3 : 1 ≤ k.choose s := Nat.choose_pos hsk
  calc d.choose (k - s) * X ≤ d.choose (d / 2) * ((d - d / 2)! * (d / 2)!) := Nat.mul_le_mul h2 hX
    _ = d ! := by rw [← h1]; ring
    _ ≤ k.choose s * d ! := Nat.le_mul_of_pos_left _ h3

/-- Imprimitive core with `b ≥ 2` blocks of size `m`, when `1 ≤ s < k`. -/
theorem num_block {k s d X b m : ℕ} (hs : 1 ≤ s) (hsk : s < k) (hb : 2 ≤ b) (hm : 2 ≤ m)
    (hbm : b * m = d) (hX : X ≤ b ! * (m !) ^ b) :
    d.choose (k - s) * X ≤ k.choose s * d ! := by
  have h1 := imprim_aux m hm b hb
  rw [hbm] at h1
  have h2 := Nat.choose_le_middle (k - s) d
  have h3 := two_le_choose_of_lt hs hsk
  calc d.choose (k - s) * X ≤ d.choose (d / 2) * (b ! * (m !) ^ b) := Nat.mul_le_mul h2 hX
    _ ≤ 2 * d ! := h1
    _ ≤ k.choose s * d ! := Nat.mul_le_mul_right _ h3

/-- Condition (A3)ₛ for `s ≥ 1`, small `d`: a finite check. -/
theorem hQ_small {d s k : ℕ} (hd : d ≤ 10) (hn : 9 ≤ s + d) (hs : 1 ≤ s) (hsk : s < k)
    (hk : 2 * k ≤ s + d) : d.choose (k - s) ≤ k.choose s * (d - d / 2)! := by
  have hs' : s ≤ 8 := by omega
  have hd' : 6 ≤ d := by omega
  have hk' : k ≤ 9 := by omega
  interval_cases d <;> interval_cases s <;> (try omega) <;> interval_cases k <;> (try omega) <;>
    decide

/-- Condition (A3)ₛ for `s ≥ 1`: `C(d, k−s) ≤ C(k,s)·⌈d/2⌉!`. -/
theorem hQ {d s k : ℕ} (hn : 9 ≤ s + d) (hs : 1 ≤ s) (hsk : s < k) (hk : 2 * k ≤ s + d) :
    d.choose (k - s) ≤ k.choose s * (d - d / 2)! := by
  by_cases hd : d ≤ 10
  · exact hQ_small hd hn hs hsk hk
  · calc d.choose (k - s) ≤ d.choose (d / 2) := Nat.choose_le_middle _ _
      _ ≤ 2 * (d - d / 2)! := choose_half_le d (by omega)
      _ ≤ k.choose s * (d - d / 2)! := Nat.mul_le_mul_right _ (two_le_choose_of_lt hs hsk)

/-- Base-bound core (no 3-cycle, Bochert's base argument): `|K|·⌈d/2⌉! ≤ d!`, `1 ≤ s < k`. -/
theorem num_base {k s d X : ℕ} (hn : 9 ≤ s + d) (hs : 1 ≤ s) (hsk : s < k)
    (hk : 2 * k ≤ s + d) (hX : X * (d - d / 2)! ≤ d !) :
    d.choose (k - s) * X ≤ k.choose s * d ! := by
  have h := hQ hn hs hsk hk
  calc d.choose (k - s) * X ≤ k.choose s * (d - d / 2)! * X := Nat.mul_le_mul_right _ h
    _ = k.choose s * (X * (d - d / 2)!) := by ring
    _ ≤ k.choose s * d ! := Nat.mul_le_mul_left _ hX

/-! ## The imprimitive count for `b ≥ 3` blocks (paper `lem:imprim`) -/

theorem c3 (m : ℕ) (hm : 3 ≤ m) : 6 * 2 ^ m ≤ (3 * m).choose m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 := Nat.add_one_mul_choose_eq (3 * m + 2) m
    have h2 : (3 * m).choose m ≤ (3 * m + 2).choose m := Nat.choose_le_choose m (by omega)
    have h3' : (3 * m + 2 + 1).choose (m + 1) * (m + 1) = (3 * (3 * m + 2).choose m) * (m + 1) := by
      rw [← h1]; ring
    have h3 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m + 1) h3'
    rw [show 3 * (m + 1) = 3 * m + 2 + 1 by ring, h3, pow_succ]
    nlinarith

theorem imprim_step {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m)
    (h : (b * m).choose (b * m / 2) * (b ! * (m !) ^ b) ≤ (b * m)!) :
    ((b + 1) * m).choose ((b + 1) * m / 2) * ((b + 1)! * (m !) ^ (b + 1)) ≤ ((b + 1) * m)! := by
  set N := b * m with hN
  have e : (b + 1) * m = N + m := by rw [hN]; ring
  rw [e]
  have hA := choose_add_half N m
  have hB := choose_mul_ge (b + 1) m (by omega) hm
  rw [e] at hB
  have hC := Nat.add_choose_mul_factorial_mul_factorial N m
  calc (N + m).choose ((N + m) / 2) * ((b + 1)! * (m !) ^ (b + 1))
      ≤ (2 ^ m * N.choose (N / 2)) * ((b + 1)! * (m !) ^ (b + 1)) := Nat.mul_le_mul_right _ hA
    _ = (2 ^ m * ((b + 1) * m !)) * (N.choose (N / 2) * (b ! * (m !) ^ b)) := by
        rw [Nat.factorial_succ]; ring
    _ ≤ (2 ^ m * ((b + 1) * m !)) * N ! := Nat.mul_le_mul_left _ h
    _ = ((b + 1) * 2 ^ m) * N ! * m ! := by ring
    _ ≤ (N + m).choose m * N ! * m ! := by gcongr
    _ = (N + m)! := hC

theorem imprim_base3 (m : ℕ) (hm : 3 ≤ m) :
    (3 * m).choose (3 * m / 2) * (3 ! * (m !) ^ 3) ≤ (3 * m)! := by
  have hA := choose_add_half (2 * m) m
  rw [show 2 * m + m = 3 * m by ring, show 2 * m / 2 = m by omega] at hA
  have hB := c3 m hm
  have hC := Nat.add_choose_mul_factorial_mul_factorial (2 * m) m
  rw [show 2 * m + m = 3 * m by ring] at hC
  have hD := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega] at hD
  have h6 : (3 : ℕ)! = 6 := rfl
  rw [h6]
  calc (3 * m).choose (3 * m / 2) * (6 * (m !) ^ 3)
      ≤ (2 ^ m * (2 * m).choose m) * (6 * (m !) ^ 3) := Nat.mul_le_mul_right _ hA
    _ = (6 * 2 ^ m) * ((2 * m).choose m * m ! * m !) * m ! := by ring
    _ ≤ (3 * m).choose m * ((2 * m).choose m * m ! * m !) * m ! := by gcongr
    _ = (3 * m)! := by rw [hD, hC]

/-- `lem:imprim`, `r ≥ 3`: `P(n; b, m) = n!/(b!(m!)^b) ≥ C(n,⌊n/2⌋)` for `n = bm ≥ 9`. -/
theorem imprim3 {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) (h9 : 9 ≤ b * m) :
    (b * m).choose (b * m / 2) * (b ! * (m !) ^ b) ≤ (b * m)! := by
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · have hm2 : m = 2 := by omega
    subst hm2
    have hb5 : 5 ≤ b := by omega
    clear h9 hb hm hm3
    induction b, hb5 using Nat.le_induction with
    | base => decide
    | succ b hb ih => exact imprim_step (by omega) le_rfl ih
  · clear h9
    induction b, hb using Nat.le_induction with
    | base => exact imprim_base3 m hm3
    | succ b hb ih => exact imprim_step (by omega) hm ih

/-! ## Condition (A3)₀ -/

theorem four_pow_le_factorial (m : ℕ) (hm : 9 ≤ m) : 4 ^ m ≤ m ! := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith

/-- `C(n,k) ≤ ⌈n/2⌉!` for every `k`, when `n = 11` or `n ≥ 13`. -/
theorem choose_le_half_factorial {n k : ℕ} (hn : n = 11 ∨ 13 ≤ n) : n.choose k ≤ (n - n / 2)! := by
  refine (Nat.choose_le_middle k n).trans ?_
  by_cases h : n ≤ 16
  · rcases hn with rfl | hn
    · decide
    · interval_cases n <;> decide
  · calc n.choose (n / 2) ≤ 2 ^ n := Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ (2 * (n - n / 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 ^ (n - n / 2) := by rw [pow_mul]; norm_num
      _ ≤ (n - n / 2)! := four_pow_le_factorial _ (by omega)

/-- `C(n,k) ≤ ⌈n/2⌉!` for every `k ≤ n/4` and `n ≥ 9` (used for Corollary M2). -/
theorem choose_le_half_factorial_quarter {n k : ℕ} (hn : 9 ≤ n) (hk : 4 * k ≤ n) :
    n.choose k ≤ (n - n / 2)! := by
  by_cases h : n = 9 ∨ n = 10 ∨ n = 12
  · have hk' : k ≤ 3 := by omega
    rcases h with rfl | rfl | rfl <;> interval_cases k <;> first | omega | decide
  · exact choose_le_half_factorial (by omega)

end SymmetricThresholdCircuits
