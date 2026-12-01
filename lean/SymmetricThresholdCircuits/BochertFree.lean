import SymmetricThresholdCircuits.PrimitiveTenTwelve
import SymmetricThresholdCircuits.DixonMortimerPort.DixonMortimerBochert
import Mathlib.NumberTheory.Primorial

/-!
# Bochert-free inputs for the second- and third-level bounds

Long version: `\label{fact:bochert}` (quoted from Kaibel–Pashkovich–Theis):
a subgroup of `Sym(m)` acting primitively on `[m]` contains `Alt(m)` or has index at least
`⌊(m+1)/2⌋!`. Lemmas B3, B3-odd, B4, B4-odd use it on the action of a vector stabiliser on its
largest orbit.

* `factorial_le_index_of_no_threeCycle`: a subgroup of `Perm Γ` with no 3-cycle has index at least
  `(|Γ| − ⌊|Γ|/2⌋)!` (Bochert's base argument, from the Lax archive port `SymmetricThresholdCircuits/DixonMortimerPort/DixonMortimerBochert`).
* `bochert_index`, `bochert_fact`: the Fact exactly as the paper states it, proved here (a
  primitive subgroup with a 3-cycle contains `Alt`, Mathlib's Jordan theorem; otherwise the
  previous item).
* `primorial_dvd_index_of_nonconst`: for every `n`, the product of all primes `p < n`
  (`primorial (n - 1)`) divides `[S_n : Stab(a)]` when `a` is not constant and `Stab(a)` is
  primitive (from `prime_dvd_index_of_nonconst`, `PrimitiveTenTwelve.lean`).
* `prim1012_of_primorial`: `Prim1012 n` whenever `C(n, ⌊n/2⌋) < primorial (n - 1)`.
* `prim_orbit_ge_nine` (`≥ 210 > 126 = C(9,4)`), `prim_orbit_ge_fourteen`
  (`≥ 30030 > 6435 = C(15,7)`, the value Lemma B3 needs at `n = 14`), `prim1012_nine`,
  `prim1012_fourteen`.
-/

namespace SymmetricThresholdCircuits

open Nat Equiv MulAction Equiv.Perm

/-- A subgroup of `Perm Γ` containing no 3-cycle has index at least `(|Γ| − ⌊|Γ|/2⌋)!`. -/
theorem factorial_le_index_of_no_threeCycle {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (K : Subgroup (Perm Γ)) (hK : ∀ t ∈ K, ¬ t.IsThreeCycle) :
    (Fintype.card Γ - Fintype.card Γ / 2)! ≤ K.index := by
  obtain ⟨S, hS2, hS⟩ := Lax461425Proofs.DM.exists_base_half K hK
  have h1 := Lax461425Proofs.DM.card_mul_factorial_le_of_base K S hS
  have h2 : (Fintype.card Γ - Fintype.card Γ / 2)! ≤ (Fintype.card Γ - S.card)! :=
    Nat.factorial_le (by omega)
  have hci : Nat.card K * K.index = (Fintype.card Γ)! := by
    rw [Subgroup.card_mul_index, Nat.card_eq_fintype_card, Fintype.card_perm]
  have hpos : 0 < Nat.card K := Nat.card_pos
  have hle : Nat.card K * (Fintype.card Γ - Fintype.card Γ / 2)! ≤ Nat.card K * K.index := by
    rw [hci]
    exact (Nat.mul_le_mul_left _ h2).trans h1
  exact Nat.le_of_mul_le_mul_left hle hpos

/-- **Bochert's bound** (`fact:bochert`): a primitive subgroup of `Perm Γ` contains the
alternating group or has index at least `(|Γ| − ⌊|Γ|/2⌋)!`. -/
theorem bochert_index {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (K : Subgroup (Perm Γ))
    (hprim : IsPreprimitive K Γ) :
    alternatingGroup Γ ≤ K ∨ (Fintype.card Γ - Fintype.card Γ / 2)! ≤ K.index := by
  by_cases h3 : ∃ t ∈ K, t.IsThreeCycle
  · obtain ⟨t, htK, ht3⟩ := h3
    exact Or.inl
      (Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim ht3 htK)
  · refine Or.inr (factorial_le_index_of_no_threeCycle K ?_)
    intro t ht h
    exact h3 ⟨t, ht, h⟩

/-- **`fact:bochert` in the paper's words**: a subgroup of `Sym(m)` acting primitively on `[m]`
contains `Alt(m)` or has index at least `⌊(m+1)/2⌋!`. -/
theorem bochert_fact (m : ℕ) (K : Subgroup (Perm (Fin m))) (hprim : IsPreprimitive K (Fin m)) :
    alternatingGroup (Fin m) ≤ K ∨ ((m + 1) / 2)! ≤ K.index := by
  have h := bochert_index K hprim
  rw [Fintype.card_fin] at h
  have hm : m - m / 2 = (m + 1) / 2 := by omega
  rwa [hm] at h

/-- For every `n`, the product of the primes `p < n` divides `[S_n : Stab(a)]` when `a` is not
constant and `Stab(a)` is primitive. -/
theorem primorial_dvd_index_of_nonconst {n : ℕ} (a : Wt n) (hnc : ∃ e e' : Edge n, a e ≠ a e')
    (hprim : IsPreprimitive (stabilizer (Perm (Fin n)) a) (Fin n)) :
    primorial (n - 1) ∣ (stabilizer (Perm (Fin n)) a).index := by
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.1 hp).2.prime
  · intro p hp
    obtain ⟨hr, hpp⟩ := Finset.mem_filter.1 hp
    have hlt := Finset.mem_range.1 hr
    have h2 := hpp.two_le
    exact prime_dvd_index_of_nonconst hpp (by omega) a hnc hprim

/-- The orbit of a non-constant vector with primitive stabiliser has at least `primorial (n - 1)`
elements. -/
theorem primorial_le_orbit_of_nonconst {n : ℕ} (a : Wt n) (hnc : ∃ e e' : Edge n, a e ≠ a e')
    (hprim : IsPreprimitive (stabilizer (Perm (Fin n)) a) (Fin n)) :
    primorial (n - 1) ≤ (orbit (Perm (Fin n)) a).ncard := by
  rw [← MulAction.index_stabilizer]
  exact Nat.le_of_dvd (index_pos_stab a) (primorial_dvd_index_of_nonconst a hnc hprim)

/-- `Prim1012 n` holds at every `n` with `C(n, ⌊n/2⌋) < primorial (n - 1)`. -/
theorem prim1012_of_primorial {n : ℕ} (h : n.choose (n / 2) < primorial (n - 1)) :
    Prim1012 n := by
  intro a hnc hprim
  exact lt_of_lt_of_le h (primorial_le_orbit_of_nonconst a hnc hprim)

theorem primorial_eight : primorial 8 = 210 := by decide

theorem primorial_thirteen : primorial 13 = 30030 := by decide

/-- `n = 9`: a non-constant vector with primitive stabiliser has `|Orb(a)| ≥ 210 > 126 = C(9,4)`. -/
theorem prim_orbit_ge_nine (a : Wt 9) (hnc : ∃ e e' : Edge 9, a e ≠ a e')
    (hprim : IsPreprimitive (stabilizer (Perm (Fin 9)) a) (Fin 9)) :
    210 ≤ (orbit (Perm (Fin 9)) a).ncard := by
  have h := primorial_le_orbit_of_nonconst a hnc hprim
  rwa [show (9 - 1 : ℕ) = 8 from rfl, primorial_eight] at h

/-- `n = 14`: a non-constant vector with primitive stabiliser has `|Orb(a)| ≥ 30030`. -/
theorem prim_orbit_ge_fourteen (a : Wt 14) (hnc : ∃ e e' : Edge 14, a e ≠ a e')
    (hprim : IsPreprimitive (stabilizer (Perm (Fin 14)) a) (Fin 14)) :
    30030 ≤ (orbit (Perm (Fin 14)) a).ncard := by
  have h := primorial_le_orbit_of_nonconst a hnc hprim
  rwa [show (14 - 1 : ℕ) = 13 from rfl, primorial_thirteen] at h

/-- **Lemma B3's primitive case at `n = 14`, `s = 0`**: `|Orb(a)| > 6435 = C(15,7)`. -/
theorem b3_prim_fourteen (a : Wt 14) (hnc : ∃ e e' : Edge 14, a e ≠ a e')
    (hprim : IsPreprimitive (stabilizer (Perm (Fin 14)) a) (Fin 14)) :
    (15 : ℕ).choose 7 < (orbit (Perm (Fin 14)) a).ncard := by
  have h := prim_orbit_ge_fourteen a hnc hprim
  have hc : (15 : ℕ).choose 7 = 6435 := by decide
  rw [hc]
  omega

/-- `Prim1012 9` (`C(9,4) = 126 < 210`). -/
theorem prim1012_nine : Prim1012 9 :=
  prim1012_of_primorial (by rw [show (9 - 1 : ℕ) = 8 from rfl, primorial_eight]; decide)

/-- `Prim1012 14` (`C(14,7) = 3432 < 30030`). -/
theorem prim1012_fourteen : Prim1012 14 :=
  prim1012_of_primorial (by rw [show (14 - 1 : ℕ) = 13 from rfl, primorial_thirteen]; decide)

end SymmetricThresholdCircuits
