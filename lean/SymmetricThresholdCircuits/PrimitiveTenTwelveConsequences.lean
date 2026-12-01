import SymmetricThresholdCircuits.PrimitiveTenTwelve
import SymmetricThresholdCircuits.BisectionCube
import SymmetricThresholdCircuits.GateBoundsBeyondQuarter

/-!
# Consequences of `prim1012_10_12`

Every theorem that took `n = 10 ∨ n = 12 → Prim1012 n` (or `n = 10 → 4 ≤ K → Prim1012 n`) as a
hypothesis, with that hypothesis discharged by `prim1012_10_12` (`PrimitiveTenTwelve.lean`).
-/

namespace SymmetricThresholdCircuits

open Equiv MulAction

/-- **`thm:main` for `⊕ISO`, every `n ≥ 10`. Unconditional.** -/
theorem mainGate_ISO_ge10 {n : ℕ} (hn : 10 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityISO) : n.choose (n / 2) ≤ C.s :=
  mainGate_ISO_all hn (fun h => prim1012_10_12 h) C hsym hC

/-- **`cor:O`, every `n ≥ 10`, every `1 ≤ k ≤ n/2`, no hypothesis.** -/
theorem orbit_bound_O_ge10 {n k : ℕ} (hn : 10 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (a : Wt n)
    (ha : ∀ S, IsSupport a S → k ≤ S.card) :
    (¬ IsBisection a → n.choose k ≤ (orbit (Perm (Fin n)) a).ncard) ∧
      (IsBisection a → Even n ∧ 2 * (orbit (Perm (Fin n)) a).ncard = n.choose (n / 2)) :=
  orbit_bound_O hn hk hkn (fun h => prim1012_10_12 h) a ha

/-- **`lem:B2`, every even `n = 2k ≥ 10`, no hypothesis.** -/
theorem lemB2_ge10 {n k : ℕ} (hn : 10 ≤ n) (hnk : n = 2 * k) (a : Wt n)
    (ha : ∀ S, IsSupport a S → k ≤ S.card)
    (hlt : (orbit (Perm (Fin n)) a).ncard < n.choose k) :
    IsBisection a ∧ 2 * (orbit (Perm (Fin n)) a).ncard = n.choose k :=
  lemB2 hn hnk (fun h => prim1012_10_12 h) a ha hlt

/-- **`thm:main` for `⊕TRI`, every `n ≥ 10`**, with only `thm:E3`'s base certificates left. -/
theorem mainGate_TRI_ge10 {n : ℕ} (hn : 10 ≤ n) (hb : TriBaseCertificates) (C : Circuit n)
    (hsym : C.Symmetric) (hC : C.Computes ParityTRI) : n.choose (n / 2) ≤ C.s :=
  mainGate_TRI hn (fun h => prim1012_10_12 h) hb C hsym hC

/-- **`thm:main` for `⊕COMP`, every `n ≥ 10`**, with only `thm:C`'s fooling pair left. -/
theorem mainGate_COMP_ge10 {n : ℕ} (hn : 10 ≤ n)
    (hρ : ∃ ρ : SimpleGraph (Fin n) → ℝ, IsFooling (ParityCOMP (n := n)) (n - 4) ρ)
    (C : Circuit n) (hsym : C.Symmetric) (hC : C.Computes ParityCOMP) :
    n.choose (n / 2) ≤ C.s :=
  mainGate_COMP hn (fun h => prim1012_10_12 h) hρ C hsym hC

/-- **`thm:H2`, gate part, every `n ≥ 10`, every `3 ≤ K ≤ n/2`, no hypothesis.** -/
theorem thmH2_gates_half_ge10 {n K : ℕ} (hK : 3 ≤ K) (hn : 2 * K ≤ n) (h10 : 10 ≤ n)
    (C : Circuit n) (hs : C.Symmetric) (hc : C.Computes (SPO K)) :
    n.choose K ≤ C.s ∨ (Even n ∧ n.choose (n / 2) ≤ 2 * C.s) :=
  thmH2_gates_half hK hn h10 (fun h _ => prim1012_10_12 (Or.inl h)) C hs hc

end SymmetricThresholdCircuits
