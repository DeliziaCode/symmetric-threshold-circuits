import SymmetricThresholdCircuits.SparseOddUpperBound
import SymmetricThresholdCircuits.EdgeVectorOrbits

/-!
# Theorems X1 and H2: `SPARSE-ODD`

Long version, Section `sec:sep`:

* **`thm:X1`**: for every `K ≥ 3` and `n ≥ 2K`, `c*(SPO_{n,K}) = K`; more precisely, for every
  `m ≥ 3` and `n ≥ 2m`, the least support needed on the slice of `m`-edge graphs is exactly `m`
  (for `SPO_{n,K}` with `m ≤ K`, where it equals `[ν odd]`; stated here for every property that
  equals `[ν odd]` on that slice).
* **`thm:H2`**: for every `K ≥ 3` and `n ≥ 2K`, every symmetric circuit computing `SPO_{n,K}`
  has a bottom vector with no support of size `< K`; if moreover `K ≤ n/4`, it has at least
  `C(n,K)` bottom gates; for `K = ⌊log₂ n⌋` the hypotheses hold for every `n ≥ 12`.

The lower halves are the split-cycle cube (`SparseOdd.lean`), the upper half the explicit circuit of
`SparseOddUpperBound.lean`, the gate count Corollary M2 (`corM2`, `EdgeVectorOrbits.lean`) with Lemma 1's orbit
bound. The slice cases `m = 1, 2` of `thm:X1` are not formalized.
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n : ℕ}

/-! ## Theorem X1 -/

/-- **Theorem `thm:X1`, circuit form.** For `K ≥ 3` and `n ≥ 2K`: some symmetric circuit
computes `SPO_{n,K}` with every bottom vector supported on at most `K` vertices, and every
symmetric circuit computing `SPO_{n,K}` has a bottom vector with no support of size `< K`. -/
theorem thmX1_circuits {K : ℕ} (hK : 3 ≤ K) (hn : 2 * K ≤ n) :
    LevelOK (SPO (n := n) K) K ∧
      ∀ C : Circuit n, C.Symmetric → C.Computes (SPO K) →
        ∃ j, ∀ S, IsSupport (C.a j) S → K ≤ S.card :=
  ⟨levelOK_SPO_le (by omega) (by omega), fun C hs hc => spo_support_lower hK hn C hs hc⟩

/-- **Theorem `thm:X1`**: `c*(SPO_{n,K}) = K` for every `K ≥ 3` and `n ≥ 2K`. -/
theorem thmX1 {K : ℕ} (hK : 3 ≤ K) (hn : 2 * K ≤ n) : cstar (SPO (n := n) K) = K :=
  le_antisymm (cstar_SPO_le (by omega) (by omega))
    (le_cstar ⟨_, levelOK_SPO K⟩ (thmX1_circuits hK hn).2)

/-- The slice statement for any property equal to `[ν odd]` on the slice `m`: for `m ≥ 3` and
`n ≥ 2m`, the least support needed on the `m`-edge slice is exactly `m`. -/
theorem cstarSlice_nuOdd {m : ℕ} (hm : 3 ≤ m) (hn : 2 * m ≤ n) (f : SimpleGraph (Fin n) → Prop)
    (hf : ∀ G, ecount G = m → (f G ↔ Odd (nuCount G))) : cstarSlice f m = m := by
  have hup : LevelOKSlice f m m := by
    refine ⟨spoCircuit n m, spoCirc_symmetric m _ _, fun G hG => ?_, spoCirc_support m _ _⟩
    rw [spoCircuit_computes (by omega) (by omega) G, SPO_slice le_rfl G hG, hf G hG]
  apply le_antisymm (Nat.sInf_le hup)
  obtain ⟨C, hs, hc, hS⟩ := Nat.sInf_mem (s := {c | LevelOKSlice f m c}) ⟨m, hup⟩
  obtain ⟨j, hj⟩ := nuOdd_slice_support_lower hm hn f hf C hs hc
  obtain ⟨S, hSs, hSc⟩ := hS j
  exact (hj S hSs).trans hSc

/-- **Theorem `thm:X1`, slice form, for `SPO_{n,K}`**: for `3 ≤ m ≤ K` and `n ≥ 2m`, the least
support needed on the slice of `m`-edge graphs is exactly `m`. -/
theorem thmX1_slice {K m : ℕ} (hm : 3 ≤ m) (hmK : m ≤ K) (hn : 2 * m ≤ n) :
    cstarSlice (SPO (n := n) K) m = m :=
  cstarSlice_nuOdd hm hn _ (fun G hG => SPO_slice hmK G hG)

/-- **Theorem `thm:X1`, slice form, for `[ν odd]`**: for `m ≥ 3` and `n ≥ 2m`. -/
theorem thmX1_slice_nuOdd {m : ℕ} (hm : 3 ≤ m) (hn : 2 * m ≤ n) :
    cstarSlice (NuOdd (n := n)) m = m :=
  cstarSlice_nuOdd hm hn _ (fun G _ => Iff.rfl)

/-- On slices `m > K`, `SPO_{n,K}` is `0`: support `0` suffices there (any `n`). -/
theorem cstarSlice_SPO_above {K m : ℕ} (hmK : K < m) : cstarSlice (SPO (n := n) K) m = 0 := by
  classical
  have : LevelOKSlice (SPO (n := n) K) m 0 := by
    let C : Circuit n := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, 1⟩
    refine ⟨C, fun π => ⟨1, fun j => j.elim0⟩, fun G hG => ?_, fun j => j.elim0⟩
    have hL : C.L G = 0 := by simp [Circuit.L, C]
    unfold Circuit.Accepts SPO
    rw [hL, hG]
    constructor
    · intro h; norm_num [C] at h
    · rintro ⟨h, -⟩; omega
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le this)

/-! ## Theorem H2 -/

/-- **Theorem `thm:H2`, support part**: for every `K ≥ 3` and `n ≥ 2K`. -/
theorem thmH2_support {K : ℕ} (hK : 3 ≤ K) (hn : 2 * K ≤ n) (C : Circuit n) (hs : C.Symmetric)
    (hc : C.Computes (SPO K)) : ∃ j, ∀ S, IsSupport (C.a j) S → K ≤ S.card :=
  spo_support_lower hK hn C hs hc

/-- **Theorem `thm:H2`, gate part**: for every `3 ≤ K ≤ n/4`, every symmetric circuit computing
`SPO_{n,K}` has at least `C(n,K)` bottom gates. -/
theorem thmH2_gates {K : ℕ} (hK : 3 ≤ K) (h4 : 4 * K ≤ n) (C : Circuit n) (hs : C.Symmetric)
    (hc : C.Computes (SPO K)) : n.choose K ≤ C.s := by
  obtain ⟨j, hj⟩ := spo_support_lower hK (by omega) C hs hc
  exact (corM2 (by omega) (by omega) h4 (C.a j) hj).trans (C.orbit_ncard_le hs j)

theorem four_mul_le_two_pow {L : ℕ} (h : 4 ≤ L) : 4 * L ≤ 2 ^ L := by
  induction L, h using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ]; omega

/-- For `K = ⌊log₂ n⌋`, the hypotheses `3 ≤ K` and `4K ≤ n` of `thm:H2` hold for every
`n ≥ 12`. -/
theorem log_hyps {n : ℕ} (hn : 12 ≤ n) : 3 ≤ Nat.log 2 n ∧ 4 * Nat.log 2 n ≤ n := by
  have h3 : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  refine ⟨h3, ?_⟩
  have hp := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  by_cases h : Nat.log 2 n = 3
  · omega
  · exact (four_mul_le_two_pow (by omega)).trans hp

/-- **Theorem `thm:H2` at `K = ⌊log₂ n⌋`**, every `n ≥ 12`: a bottom vector with no support of
size `< ⌊log₂ n⌋`, and at least `C(n, ⌊log₂ n⌋)` bottom gates. -/
theorem thmH2_log {n : ℕ} (hn : 12 ≤ n) (C : Circuit n) (hs : C.Symmetric)
    (hc : C.Computes (SPO (Nat.log 2 n))) :
    (∃ j, ∀ S, IsSupport (C.a j) S → Nat.log 2 n ≤ S.card) ∧ n.choose (Nat.log 2 n) ≤ C.s := by
  obtain ⟨h3, h4⟩ := log_hyps hn
  exact ⟨thmH2_support h3 (by omega) C hs hc, thmH2_gates h3 h4 C hs hc⟩

end SymmetricThresholdCircuits
