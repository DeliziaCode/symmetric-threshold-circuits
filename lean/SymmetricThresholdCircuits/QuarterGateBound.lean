import SymmetricThresholdCircuits.TheoremB
import SymmetricThresholdCircuits.DixonMortimerPort.DixonMortimerMain

/-!
# Gate bound `C(n, ⌊n/4⌋)`

**Statement.** For every `n ≥ 9`, an `S_n`-symmetric weighted THR∘THR circuit computing
`⊕ISO_n` (`⊕TRI_n`, `⊕COMP_n`) has a bottom gate whose weight vector has orbit size
`≥ C(n, ⌊n/4⌋)`, hence at least `C(n, ⌊n/4⌋)` bottom gates.

Route: the least-support bound (`TheoremA.lean`), the small-index step and `lem:altsupp`.
* The small-index step (Dixon–Mortimer 5.2B in the range of Atserias–Dawar–Ochremiak
  Lemma 8; `thm:M` of the long version) is named `SmallIndexProperty n k`: every subgroup `H ≤ S_n` of index
  `< C(n,k)` contains `Fix(T) ∩ A_n` for some `|T| < k`.
* For `n ≥ 20` it is **proved**, from the Lax archive's `dm_main` (ported in `SymmetricThresholdCircuits/DixonMortimerPort/`,), plus `2·C(n,⌊n/4⌋) ≤ C(n,⌊n/2⌋)` (`two_mul_choose_quarter_le`).
* For `9 ≤ n < 20` it is **not proved here**; `theoremBprime_*_of_smallIndex` take it as an
  explicit hypothesis (no `axiom` is added).
* `lem:altsupp` (`exists_support_of_alt`): if `Fix(T) ∩ A_n` fixes an edge-weight vector `a` and at least
  four vertices lie outside `T`, then `a` has a support of size `≤ |T|`.
-/

namespace SymmetricThresholdCircuits

open Finset
open scoped Classical

variable {n : ℕ}

/-- The small-index statement for `n` and `k`: every subgroup of `S_n` of index `< C(n,k)`
contains `Fix(T) ∩ A_n` for some vertex set `T` with `|T| < k`. -/
def SmallIndexProperty (n k : ℕ) : Prop :=
  ∀ H : Subgroup (Equiv.Perm (Fin n)), H.index < n.choose k →
    ∃ T : Set (Fin n), T.ncard < k ∧
      fixingSubgroup (Equiv.Perm (Fin n)) T ⊓ alternatingGroup (Fin n) ≤ H

theorem two_mul_choose_quarter_le (hn : 8 ≤ n) : 2 * n.choose (n / 4) ≤ n.choose (n / 2) := by
  have h := Nat.choose_succ_right_eq n (n / 4)
  have h1 : 2 * (n / 4 + 1) ≤ n - n / 4 := by omega
  have h2 : 2 * n.choose (n / 4) ≤ n.choose (n / 4 + 1) := by
    have : 2 * n.choose (n / 4) * (n / 4 + 1) ≤ n.choose (n / 4 + 1) * (n / 4 + 1) := by
      rw [h]
      calc 2 * n.choose (n / 4) * (n / 4 + 1) = n.choose (n / 4) * (2 * (n / 4 + 1)) := by ring
        _ ≤ n.choose (n / 4) * (n - n / 4) := Nat.mul_le_mul_left _ h1
    exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos _)
  exact h2.trans (Nat.choose_le_middle _ _)

/-- The small-index step for `k = ⌊n/4⌋` and every `n ≥ 20`, from the ported Lax `dm_main`. -/
theorem smallIndex_quarter (hn : 20 ≤ n) : SmallIndexProperty n (n / 4) := by
  intro H hH
  have h2 := two_mul_choose_quarter_le (n := n) (by omega)
  exact Lax461425Proofs.DM.dm_main hn (by omega) (by omega) H (by omega) hH

/-- **`lem:altsupp`.** If `Fix(T) ∩ A_n` fixes `a` and `|T| + 4 ≤ n`, then `a` has a support of size
`≤ |T|`. -/
theorem exists_support_of_alt (a : Wt n) (T : Set (Fin n))
    (h : fixingSubgroup (Equiv.Perm (Fin n)) T ⊓ alternatingGroup (Fin n) ≤
      MulAction.stabilizer (Equiv.Perm (Fin n)) a)
    (hbig : T.ncard + 4 ≤ n) :
    ∃ S : Finset (Fin n), IsSupport a S ∧ S.card ≤ T.ncard := by
  set A := (univ : Finset (Fin n)).filter fun z => z ∉ T with hA
  have hAcard : T.ncard + A.card = n := by
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (· ∈ T)
    rw [card_univ, Fintype.card_fin, ← hA] at hsplit
    have : ((univ : Finset (Fin n)).filter (· ∈ T)) = T.toFinset := by ext; simp
    rw [this, ← Set.ncard_eq_toFinset_card'] at hsplit
    exact hsplit
  -- any two vertices outside `T` are twins
  have htwin : ∀ x y, x ∉ T → y ∉ T → Twin a x y := by
    intro x y hx hy
    by_cases hxy : x = y
    · subst hxy; exact twin_refl a x
    by_contra hnt
    obtain ⟨q, hqx, hqy, hq⟩ := exists_witness a hnt
    obtain ⟨z, hzA, hz⟩ : ∃ z ∈ A, z ∉ ({x, y, q} : Finset (Fin n)) := by
      by_contra hcon
      push Not at hcon
      have := card_le_card (show A ⊆ {x, y, q} from hcon)
      have := card_le_three (a := x) (b := y) (c := q)
      omega
    have hzT : z ∉ T := (mem_filter.mp hzA).2
    simp only [mem_insert, mem_singleton, not_or] at hz
    obtain ⟨hzx, hzy, hzq⟩ := hz
    set σ : Equiv.Perm (Fin n) := Equiv.swap x z * Equiv.swap x y with hσ
    have hσx : σ x = y := by
      rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) (fun h => hzy h.symm)]
    have hσq : σ q = q := by
      rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hqx hqy,
        Equiv.swap_apply_of_ne_of_ne hqx (fun h => hzq h.symm)]
    have hσfix : σ ∈ fixingSubgroup (Equiv.Perm (Fin n)) T := by
      rw [mem_fixingSubgroup_iff]
      intro t ht
      have htx : t ≠ x := fun h => hx (h ▸ ht)
      have hty : t ≠ y := fun h => hy (h ▸ ht)
      have htz : t ≠ z := fun h => hzT (h ▸ ht)
      show σ t = t
      rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne htx hty,
        Equiv.swap_apply_of_ne_of_ne htx htz]
    have hσalt : σ ∈ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup, hσ, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap (fun h => hzx h.symm), Equiv.Perm.sign_swap hxy]
      decide
    have hσa : σ • a = a := MulAction.mem_stabilizer_iff.mp (h ⟨hσfix, hσalt⟩)
    have hσinv_y : σ⁻¹ y = x := by rw [Equiv.Perm.inv_eq_iff_eq, hσx]
    have hσinv_q : σ⁻¹ q = q := by rw [Equiv.Perm.inv_eq_iff_eq, hσq]
    have := abar_smul σ a s(y, q)
    rw [hσa, Sym2.map_mk, hσinv_y, hσinv_q] at this
    exact hq this.symm
  obtain ⟨c, hcA⟩ : A.Nonempty := by
    rw [← card_pos]; omega
  have hcT : c ∉ T := (mem_filter.mp hcA).2
  refine ⟨univ.filter fun v => ¬ Twin a c v, isSupport_compl_class a c, ?_⟩
  rw [Set.ncard_eq_toFinset_card']
  apply card_le_card
  intro v hv
  rw [mem_filter] at hv
  rw [Set.mem_toFinset]
  by_contra hvT
  exact hv.2 (htwin c v hcT hvT)

/-- The gate bound for any target that equals the parity of `t + κ` on the hard family, given the
small-index step for `(n, ⌊n/4⌋)`. -/
theorem theoremBprime_of_family (hn : 9 ≤ n) (hDM : SmallIndexProperty n (n / 4))
    (C : Circuit n) (hsym : C.Symmetric) (f : SimpleGraph (Fin n) → Prop)
    (hf : ∃ κ : ℕ, ∀ t ≤ n / 4, (f (hard n t) ↔ Odd (t + κ)))
    (hC : C.Computes f) :
    (∃ j, n.choose (n / 4) ≤ (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard) ∧
      n.choose (n / 4) ≤ C.s := by
  obtain ⟨j, hj⟩ := theoremA_of_family (by omega) C hsym f hf hC
  have horb : n.choose (n / 4) ≤ (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard := by
    by_contra hlt
    push Not at hlt
    rw [← MulAction.index_stabilizer] at hlt
    obtain ⟨T, hTcard, hTle⟩ := hDM _ hlt
    obtain ⟨S, hS, hScard⟩ := exists_support_of_alt (C.a j) T hTle (by omega)
    have := hj S hS
    omega
  exact ⟨⟨j, horb⟩, le_trans horb (C.orbit_ncard_le hsym j)⟩

/-! ## Gate bound for `n ≥ 20` (unconditional) -/

/-- **Gate bound `C(n, ⌊n/4⌋)`, `⊕ISO`, every `n ≥ 20`.** -/
theorem theoremBprime_ISO (hn : 20 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityISO) : n.choose (n / 4) ≤ C.s := by
  obtain ⟨κ, hκ⟩ := hard_iso n
  exact (theoremBprime_of_family (by omega) (smallIndex_quarter hn) C hsym _
    ⟨κ, fun t ht => by simp [ParityISO, hκ t ht]⟩ hC).2

theorem theoremBprime_TRI (hn : 20 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityTRI) : n.choose (n / 4) ≤ C.s := by
  obtain ⟨κ, hκ⟩ := hard_tri n
  exact (theoremBprime_of_family (by omega) (smallIndex_quarter hn) C hsym _
    ⟨κ, fun t ht => by simp [ParityTRI, hκ t ht]⟩ hC).2

theorem theoremBprime_COMP (hn : 20 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityCOMP) : n.choose (n / 4) ≤ C.s := by
  obtain ⟨κ, hκ⟩ := hard_comp n
  exact (theoremBprime_of_family (by omega) (smallIndex_quarter hn) C hsym _
    ⟨κ, fun t ht => by simp [ParityCOMP, hκ t ht]⟩ hC).2

/-! ## Gate bound for every `n ≥ 9`, with the small-index step as an explicit hypothesis
for `n < 20` -/

theorem theoremBprime_ISO_of_smallIndex (hn : 9 ≤ n)
    (hDM : n < 20 → SmallIndexProperty n (n / 4)) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityISO) : n.choose (n / 4) ≤ C.s := by
  obtain ⟨κ, hκ⟩ := hard_iso n
  have hDM' : SmallIndexProperty n (n / 4) := by
    by_cases h : n < 20
    · exact hDM h
    · exact smallIndex_quarter (by omega)
  exact (theoremBprime_of_family hn hDM' C hsym _
    ⟨κ, fun t ht => by simp [ParityISO, hκ t ht]⟩ hC).2

theorem theoremBprime_TRI_of_smallIndex (hn : 9 ≤ n)
    (hDM : n < 20 → SmallIndexProperty n (n / 4)) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityTRI) : n.choose (n / 4) ≤ C.s := by
  obtain ⟨κ, hκ⟩ := hard_tri n
  have hDM' : SmallIndexProperty n (n / 4) := by
    by_cases h : n < 20
    · exact hDM h
    · exact smallIndex_quarter (by omega)
  exact (theoremBprime_of_family hn hDM' C hsym _
    ⟨κ, fun t ht => by simp [ParityTRI, hκ t ht]⟩ hC).2

theorem theoremBprime_COMP_of_smallIndex (hn : 9 ≤ n)
    (hDM : n < 20 → SmallIndexProperty n (n / 4)) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityCOMP) : n.choose (n / 4) ≤ C.s := by
  obtain ⟨κ, hκ⟩ := hard_comp n
  have hDM' : SmallIndexProperty n (n / 4) := by
    by_cases h : n < 20
    · exact hDM h
    · exact smallIndex_quarter (by omega)
  exact (theoremBprime_of_family hn hDM' C hsym _
    ⟨κ, fun t ht => by simp [ParityCOMP, hκ t ht]⟩ hC).2

end SymmetricThresholdCircuits
