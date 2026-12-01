import SymmetricThresholdCircuits.SparseOddMain
import SymmetricThresholdCircuits.CopyCountParity

/-!
# Gate bounds past `k ≤ n/4` through the orbit lower bound (`cor:O`)

* `orbit_bound_half`: for every `n ≥ 9`, `1 ≤ k ≤ n/2` and every `a` with no support of size
  `< k`: `|Orb(a)| ≥ C(n,k)`, or `n` is even and `2·|Orb(a)| ≥ C(n,n/2)`; under a numeric
  hypothesis `hP` that covers the primitive case of Theorem M (`theoremM`, via `stab_cases`).
  `hP` holds for `n = 11` and every `n ≥ 13` (`choose_le_half_factorial`), for `n = 12` (even,
  `C(12,6) = 924 ≤ 2·6! = 1440`), for `(n,k) = (10,3)` and `(9,1..3)` (`C(n,k) ≤ (n - n/2)!`),
  and for `n = 10`, `k = 4, 5` only through `Prim1012 10` (`lem:prim1012`, a computation, taken
  as a hypothesis as in `EdgeVectorOrbits.lean`).
* `gates_of_support_half`: the gate form for any symmetric circuit with one bottom vector that
  has no support of size `< k`.
* `thmH2_gates_half`: `thm:H2`'s gate part for every `3 ≤ K ≤ n/2` and every `n ≥ 10`
  (`Prim1012 10` used only for `K = 4, 5` at `n = 10`); `thmH2_gates_half_odd` (odd `n`,
  the bound `C(n,K)`), `thmH2_gates_half_clean` (`2·C(n,K) ≤ C(n,n/2)`, the bound `C(n,K)`),
  `thmH2_gates_half_any` (always `C(n,K) ≤ 2·s`), `thmH2_gates_n9` (`n = 9`, `K = 3`).
-/

namespace SymmetricThresholdCircuits

open Nat Equiv MulAction
open scoped Classical Pointwise

variable {n : ℕ}

/-- The numeric hypothesis that settles Theorem M's primitive case (iii). -/
def PrimOK (n k : ℕ) : Prop :=
  n.choose k ≤ (n - n / 2)! ∨ (Even n ∧ n.choose (n / 2) ≤ 2 * (n - n / 2)!) ∨ Prim1012 n

/-- **Corollary O, half range, in the form used for gate counts.** Every `n ≥ 9`,
`1 ≤ k ≤ n/2`, `PrimOK n k`, and `a` with no support of size `< k`: `C(n,k) ≤ |Orb(a)|`, or
`n` is even and `C(n,n/2) ≤ 2·|Orb(a)|`. -/
theorem orbit_bound_half {k : ℕ} (hn : 9 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (hP : PrimOK n k) (a : Wt n) (ha : ∀ S, IsSupport a S → k ≤ S.card) :
    n.choose k ≤ (orbit (Perm (Fin n)) a).ncard ∨
      (Even n ∧ n.choose (n / 2) ≤ 2 * (orbit (Perm (Fin n)) a).ncard) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hlt, hev⟩ := hcon
  rcases stab_cases hn hk hkn a ha hlt with ⟨_, hb⟩ | ⟨hprim, hnc, hidx⟩
  · have h2 := bisection_orbit hb (by omega)
    have := hev (even_of_bisection hb)
    omega
  · have hkmid : n.choose k ≤ n.choose (n / 2) := Nat.choose_le_middle k n
    rcases hP with h1 | ⟨he, h2⟩ | h3
    · omega
    · have := hev he
      omega
    · have := h3 a hnc hprim
      omega

/-- `PrimOK` for every `n ≥ 10` and `k ≤ n/2`, given `Prim1012 10` when `n = 10` and
`k ≥ 4`. -/
theorem primOK_of_ge10 {k : ℕ} (hn : 10 ≤ n) (hkn : 2 * k ≤ n)
    (hP : n = 10 → 4 ≤ k → Prim1012 n) : PrimOK n k := by
  by_cases h10 : n = 10
  · subst h10
    by_cases hk4 : 4 ≤ k
    · exact Or.inr (Or.inr (hP rfl hk4))
    · left
      interval_cases k <;> decide
  by_cases h12 : n = 12
  · subst h12
    exact Or.inr (Or.inl ⟨by decide, by decide⟩)
  · exact Or.inl (choose_le_half_factorial (by omega))

/-- **Gate form.** A symmetric circuit with a bottom vector that has no support of size `< k`
(every `n ≥ 9`, `1 ≤ k ≤ n/2`, `PrimOK n k`) has `≥ C(n,k)` bottom gates, or `n` is even and
it has `≥ ½·C(n,n/2)` bottom gates. -/
theorem gates_of_support_half {k : ℕ} (hn : 9 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (hP : PrimOK n k) (C : Circuit n) (hs : C.Symmetric) (j : Fin C.s)
    (hj : ∀ S, IsSupport (C.a j) S → k ≤ S.card) :
    n.choose k ≤ C.s ∨ (Even n ∧ n.choose (n / 2) ≤ 2 * C.s) := by
  have hle := C.orbit_ncard_le hs j
  rcases orbit_bound_half hn hk hkn hP (C.a j) hj with h | ⟨he, h⟩
  · exact Or.inl (h.trans hle)
  · exact Or.inr ⟨he, by omega⟩

/-- **`thm:H2`, gate part, every `3 ≤ K ≤ n/2` .** For every `n ≥ 10`, every
symmetric circuit computing `SPO_{n,K}` has `≥ C(n,K)` bottom gates, or `n` is even and it has
`≥ ½·C(n,n/2)` bottom gates. `Prim1012 10` is used only at `n = 10`, `K ∈ {4, 5}`. -/
theorem thmH2_gates_half {K : ℕ} (hK : 3 ≤ K) (hn : 2 * K ≤ n) (h10 : 10 ≤ n)
    (hP : n = 10 → 4 ≤ K → Prim1012 n) (C : Circuit n) (hs : C.Symmetric)
    (hc : C.Computes (SPO K)) :
    n.choose K ≤ C.s ∨ (Even n ∧ n.choose (n / 2) ≤ 2 * C.s) := by
  obtain ⟨j, hj⟩ := spo_support_lower hK hn C hs hc
  exact gates_of_support_half (by omega) (by omega) hn (primOK_of_ge10 h10 hn hP) C hs j hj

/-- Odd `n ≥ 11`, every `3 ≤ K ≤ (n-1)/2`: `≥ C(n,K)` bottom gates. Unconditional. -/
theorem thmH2_gates_half_odd {K : ℕ} (hK : 3 ≤ K) (hn : 2 * K ≤ n) (h10 : 10 ≤ n)
    (hodd : Odd n) (C : Circuit n) (hs : C.Symmetric) (hc : C.Computes (SPO K)) :
    n.choose K ≤ C.s := by
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  have hP : n = 10 → 4 ≤ K → Prim1012 n := fun h => absurd (h ▸ (by decide : Even 10)) hne
  rcases thmH2_gates_half hK hn h10 hP C hs hc with h | ⟨he, _⟩
  · exact h
  · exact absurd he hne

/-- When `2·C(n,K) ≤ C(n,n/2)`: `≥ C(n,K)` bottom gates, every `n ≥ 10`, `3 ≤ K ≤ n/2`. -/
theorem thmH2_gates_half_clean {K : ℕ} (hK : 3 ≤ K) (hn : 2 * K ≤ n) (h10 : 10 ≤ n)
    (hP : n = 10 → 4 ≤ K → Prim1012 n) (hcl : 2 * n.choose K ≤ n.choose (n / 2))
    (C : Circuit n) (hs : C.Symmetric) (hc : C.Computes (SPO K)) :
    n.choose K ≤ C.s := by
  rcases thmH2_gates_half hK hn h10 hP C hs hc with h | ⟨_, h⟩
  · exact h
  · omega

/-- Always `C(n,K) ≤ 2·s`, every `n ≥ 10`, `3 ≤ K ≤ n/2`. -/
theorem thmH2_gates_half_any {K : ℕ} (hK : 3 ≤ K) (hn : 2 * K ≤ n) (h10 : 10 ≤ n)
    (hP : n = 10 → 4 ≤ K → Prim1012 n) (C : Circuit n) (hs : C.Symmetric)
    (hc : C.Computes (SPO K)) : n.choose K ≤ 2 * C.s := by
  have hmid : n.choose K ≤ n.choose (n / 2) := Nat.choose_le_middle K n
  rcases thmH2_gates_half hK hn h10 hP C hs hc with h | ⟨_, h⟩ <;> omega

/-- `n = 9`, `K = 3`: `≥ C(9,3) = 84` bottom gates. Unconditional. -/
theorem thmH2_gates_n9 (C : Circuit 9) (hs : C.Symmetric) (hc : C.Computes (SPO 3)) :
    (9 : ℕ).choose 3 ≤ C.s := by
  obtain ⟨j, hj⟩ := spo_support_lower (n := 9) le_rfl (by norm_num) C hs hc
  rcases gates_of_support_half (n := 9) le_rfl (by norm_num) (by norm_num)
    (Or.inl (by decide)) C hs j hj with h | ⟨he, _⟩
  · exact h
  · exact absurd he (by decide)

/-- **`thm:H2` at `K = ⌊log₂ n⌋`, gate part, every `n ≥ 9`** (was `n ≥ 12`): at least
`C(n, ⌊log₂ n⌋)` bottom gates. `n = 9`: `thmH2_gates_n9`; `n = 10`: the clean case
(`2·C(10,3) = 240 ≤ 252`, no `Prim1012` since `K = 3`); `n = 11`: odd; `n ≥ 12`: `thmH2_gates`. -/
theorem thmH2_log_half {n : ℕ} (hn : 9 ≤ n) (C : Circuit n) (hs : C.Symmetric)
    (hc : C.Computes (SPO (Nat.log 2 n))) : n.choose (Nat.log 2 n) ≤ C.s := by
  by_cases h12 : 12 ≤ n
  · obtain ⟨h3, h4⟩ := log_hyps h12
    exact thmH2_gates h3 h4 C hs hc
  have hl : Nat.log 2 n = 3 := by
    interval_cases n <;> simp [Nat.log] <;> decide
  rw [hl] at hc ⊢
  interval_cases n
  · exact thmH2_gates_n9 C hs hc
  · exact thmH2_gates_half_clean le_rfl (by norm_num) le_rfl (fun _ h => absurd h (by norm_num))
      (by decide) C hs hc
  · exact thmH2_gates_half_odd le_rfl (by norm_num) (by norm_num) (by decide) C hs hc

/-- The clean range contains the old one: for every `n ≥ 12` and `K ≤ n/4`,
`2·C(n,K) ≤ C(n,n/2)`, so `thmH2_gates_half_clean` contains `thmH2_gates`. -/
theorem clean_of_quarter {K : ℕ} (hn : 8 ≤ n) (hK : 4 * K ≤ n) :
    2 * n.choose K ≤ n.choose (n / 2) := by
  have h1 := Lax461425Proofs.DM.choose_ge (n := n) (r := K) (δ := n / 4) (by omega) (by omega)
  have h2 := two_mul_choose_quarter_le (n := n) hn
  omega

/-- **`cor:E6gates`** (Corollary M2 suffices, no Corollary O, no
`Prim1012`): for a connected `F` on `f ≥ 3` vertices, each count `μ`, and every `n ≥ 9`, every
symmetric circuit computing `[s_F odd]_n` (`n ≥ f + 1`) has at least `C(n, ⌊n/(f+1)⌋)` bottom gates. -/
theorem e6gates_of_M2 (μ : CopyMode) {f : ℕ} {F : SimpleGraph (Fin f)} (hF : F.Connected)
    (hf : 3 ≤ f) (hfn : f + 1 ≤ n) (hn : 9 ≤ n) (C : Circuit n) (hs : C.Symmetric)
    (hc : C.Computes (ParitySF μ F)) : n.choose (n / (f + 1)) ≤ C.s := by
  obtain ⟨j, hj⟩ := thmE6_circuits μ hF hf hfn C hs hc
  have hk : 1 ≤ n / (f + 1) := Nat.div_pos hfn (by omega)
  have h4 : 4 * (n / (f + 1)) ≤ n := by
    have := Nat.div_mul_le_self n (f + 1)
    have h2 : 4 * (n / (f + 1)) ≤ (f + 1) * (n / (f + 1)) := Nat.mul_le_mul_right _ (by omega)
    linarith [Nat.mul_comm (n / (f + 1)) (f + 1)]
  exact (corM2 hn hk h4 (C.a j) hj).trans (C.orbit_ncard_le hs j)

end SymmetricThresholdCircuits
