import SymmetricThresholdCircuits.EdgeVectorOrbits
import SymmetricThresholdCircuits.TriangleParityBound

/-!
# The main gate bound (`thm:main`): `C(n, ⌊n/2⌋)` bottom gates for every `n ≥ 10`

Long version: `\label{thm:main}`. The orbit half of its proof is
`orbit_bound_O` / `corM3` (`EdgeVectorOrbits.lean`); the support half is the paper's Theorems K2a, C, E3
and E1, which come from `IsolatedVertexParityBound.lean` and `TriangleParityBound.lean` or are explicit
hypotheses:

| target, parity of `n` | support input | status here |
|---|---|---|
| `⊕ISO`, odd `n ≥ 11` | `thm:K2a` (`thmK2a_circuits`, in Lean) | **unconditional** (`mainGate_ISO_odd`) |
| `⊕ISO`, even `n` | `thm:E1` (not in Lean) | hypothesis `E1Input n` |
| `⊕TRI` | `thm:E3` (`thmE3_circuits`, in Lean given `TriBaseCertificates`) | hypothesis `TriBaseCertificates` (the certificates for `p = 5..10`, re-checked by `verify.py`) |
| `⊕COMP` | `thm:C`'s fooling pair at level `n − 4` (not in Lean) | hypothesis, as in `thmC_of_fooling` |

At `n = 10` and `n = 12` every even-`n` theorem also needs `Prim1012 n` (`lem:prim1012`, a
computer enumeration, isolated as a named hypothesis in `EdgeVectorOrbits.lean`). The hypothesis is passed
as `n = 10 ∨ n = 12 → Prim1012 n`, which is vacuous for every other `n`.
-/

namespace SymmetricThresholdCircuits

open Nat Equiv MulAction

variable {n : ℕ}

/-- One bottom vector with no support below `⌊n/2⌋` that is not a bisection vector forces
`C(n,⌊n/2⌋)` bottom gates. -/
theorem gate_bound_of_vector (hn : 10 ≤ n) (hP : n = 10 ∨ n = 12 → Prim1012 n) (C : Circuit n)
    (hsym : C.Symmetric) (j : Fin C.s) (hj : ∀ S, IsSupport (C.a j) S → n / 2 ≤ S.card)
    (hb : ¬ IsBisection (C.a j)) : n.choose (n / 2) ≤ C.s :=
  ((orbit_bound_O (k := n / 2) hn (by omega) (by omega) hP (C.a j) hj).1 hb).trans
    (C.orbit_ncard_le hsym j)

/-- No support of size `≤ ⌊n/2⌋` rules out bisection vectors (`lem:twin`(e)). -/
theorem gate_bound_of_strict (hn : 10 ≤ n) (hP : n = 10 ∨ n = 12 → Prim1012 n) (C : Circuit n)
    (hsym : C.Symmetric) (j : Fin C.s) (hj : ∀ S, IsSupport (C.a j) S → n / 2 + 1 ≤ S.card) :
    n.choose (n / 2) ≤ C.s :=
  gate_bound_of_vector hn hP C hsym j (fun S hS => by have := hj S hS; omega)
    (not_bisection_of_support hj)

/-- Odd `n`: no hypothesis beyond the support bound (`cor:M3`). -/
theorem gate_bound_odd (hn : 11 ≤ n) (hodd : Odd n) (C : Circuit n) (hsym : C.Symmetric)
    (j : Fin C.s) (hj : ∀ S, IsSupport (C.a j) S → n / 2 ≤ S.card) :
    n.choose (n / 2) ≤ C.s :=
  (corM3 hn hodd (C.a j) hj).trans (C.orbit_ncard_le hsym j)

/-- **`thm:main`, `⊕ISO`, every odd `n ≥ 11`. Unconditional.** -/
theorem mainGate_ISO_odd (hn : 11 ≤ n) (hodd : Odd n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityISO) : n.choose (n / 2) ≤ C.s := by
  obtain ⟨j, hj⟩ := (thmK2a_circuits (n := n) (by omega)).2 C hsym hC
  exact gate_bound_odd hn hodd C hsym j hj

/-- The input `thm:E1` gives for even `n` (not in Lean): every symmetric circuit computing
`⊕ISO_n` has a bottom vector with no support of size `< n/2` that is not a bisection vector. -/
def E1Input (n : ℕ) : Prop :=
  ∀ C : Circuit n, C.Symmetric → C.Computes ParityISO →
    ∃ j, (∀ S, IsSupport (C.a j) S → n / 2 ≤ S.card) ∧ ¬ IsBisection (C.a j)

/-- **`thm:main`, `⊕ISO`, every `n ≥ 10`**, given `thm:E1` for even `n` and `lem:prim1012` at
`n = 10, 12`. -/
theorem mainGate_ISO (hn : 10 ≤ n) (hP : n = 10 ∨ n = 12 → Prim1012 n)
    (hE1 : Even n → E1Input n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityISO) : n.choose (n / 2) ≤ C.s := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨j, hj, hb⟩ := hE1 he C hsym hC
    exact gate_bound_of_vector hn hP C hsym j hj hb
  · have : 11 ≤ n := by
      rcases ho with ⟨r, hr⟩; omega
    exact mainGate_ISO_odd this ho C hsym hC

/-- **`thm:main`, `⊕TRI`, every `n ≥ 10`**, given `thm:E3`'s base certificates and
`lem:prim1012` at `n = 10, 12`. -/
theorem mainGate_TRI (hn : 10 ≤ n) (hP : n = 10 ∨ n = 12 → Prim1012 n)
    (hb : TriBaseCertificates) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityTRI) : n.choose (n / 2) ≤ C.s := by
  obtain ⟨j, hj⟩ := thmE3_circuits hb (by omega) C hsym hC
  exact gate_bound_of_strict hn hP C hsym j (fun S hS => by have := hj S hS; omega)

/-- **`thm:main`, `⊕COMP`, every `n ≥ 10`**, given `thm:C`'s fooling pair at level `n − 4` and
`lem:prim1012` at `n = 10, 12`. -/
theorem mainGate_COMP (hn : 10 ≤ n) (hP : n = 10 ∨ n = 12 → Prim1012 n)
    (hρ : ∃ ρ : SimpleGraph (Fin n) → ℝ, IsFooling (ParityCOMP (n := n)) (n - 4) ρ)
    (C : Circuit n) (hsym : C.Symmetric) (hC : C.Computes ParityCOMP) :
    n.choose (n / 2) ≤ C.s := by
  obtain ⟨ρ, hρ⟩ := hρ
  obtain ⟨j, hj⟩ := support_gt_of_fooling hρ C hsym hC
  exact gate_bound_of_strict hn hP C hsym j (fun S hS => by have := hj S hS; omega)

end SymmetricThresholdCircuits
