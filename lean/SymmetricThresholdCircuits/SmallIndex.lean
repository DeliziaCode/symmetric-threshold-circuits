import SymmetricThresholdCircuits.QuarterGateBound

/-!
# The small-index step for `k = ⌊n/4⌋` and every `n ≥ 9`, and the gate bound `C(n, ⌊n/4⌋)` for every `n ≥ 9`

`QuarterGateBound.lean` proves `SmallIndexProperty n ⌊n/4⌋` for `n ≥ 20` straight from the Lax
archive's `dm_main`. This file covers `9 ≤ n ≤ 19` with the same Lax lemmas (ported in
`SymmetricThresholdCircuits/DixonMortimerPort/`), in a variant of `dm_main`'s argument (ours):

* `dm_general`: the `dm_main` argument with the orbit split at `n − r` instead of `n − ⌊n/2⌋`.
  An orbit bigger than `n − r` leaves fewer than `r` points outside it, so the support bound comes
  for free. An orbit of size in `(n − ⌊n/2⌋, n − r]` is ruled out by the set-stabilizer count. The
  "core" step on the big orbit is a hypothesis `hcore`.
* For `n ≥ 13` the big orbit has `≥ 11` points and Lax's `core_dichotomy` gives `hcore`.
* For `9 ≤ n ≤ 12` the big orbit has `8` to `12` points. `core_small` (a copy of Lax's
  `core_dichotomy` with the degree-`≥ 11` numerics replaced by explicit checks for degrees
  `8..10`) handles `8 ≤ g ≤ 10`, and `core_dichotomy` handles `11, 12`.

This is the range of Atserias–Dawar–Ochremiak Lemma 8, `k = ⌊n/4⌋`, `n ≥ 9`, the same as the
small-index theorem of the long version (`thm:M`). The only outside group theory is what the Lax files
prove (Bochert's base bound, the Jordan-type theorem from Mathlib, the block bound).
-/

namespace SymmetricThresholdCircuits

open Nat Equiv MulAction Lax461425Proofs.DM
open scoped Classical

/-! ## Numerics for degrees 8 to 10 -/

theorem imprim_small {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) (hg8 : 8 ≤ b * m) (hg : b * m ≤ 10) :
    b ! * (m !) ^ b * (b * m - b * m / 2)! ≤ (b * m)! := by
  have hb5 : b ≤ 5 := by nlinarith
  have hm5 : m ≤ 5 := by nlinarith
  interval_cases b <;> interval_cases m <;> simp_all [Nat.factorial]

theorem orbits_small {g : ℕ} (hg8 : 8 ≤ g) (hg : g ≤ 10) :
    (g - g / 2)! * (g / 2)! * (g - g / 2)! ≤ g ! := by
  interval_cases g <;> simp [Nat.factorial]

/-- Lax's `core_dichotomy` for degrees `8 ≤ g ≤ 10`, with the bound `|K| · (g − ⌊g/2⌋)! ≤ g!`. -/
theorem core_small {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (hg8 : 8 ≤ Fintype.card Γ)
    (hg : Fintype.card Γ ≤ 10) (K : Subgroup (Perm Γ))
    (hK : ∀ x y : Γ, ∃ ψ : Perm Γ, ψ x = y ∧ ∀ k ∈ K, ψ * k * ψ⁻¹ ∈ K) :
    alternatingGroup Γ ≤ K ∨
      Nat.card K * (Fintype.card Γ - Fintype.card Γ / 2)! ≤ (Fintype.card Γ)! := by
  by_cases htrans : ∀ x y : Γ, ∃ k : K, k • x = y
  · haveI : IsPretransitive K Γ := ⟨htrans⟩
    by_cases hprim : IsPreprimitive K Γ
    · by_cases h3 : ∃ t ∈ K, t.IsThreeCycle
      · obtain ⟨t, htK, ht3⟩ := h3
        exact Or.inl
          (Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim ht3 htK)
      · push Not at h3
        right
        obtain ⟨S, hS2, hS⟩ := exists_base_half K h3
        have h1 := card_mul_factorial_le_of_base K S hS
        have h2 : (Fintype.card Γ - Fintype.card Γ / 2)! ≤ (Fintype.card Γ - S.card)! :=
          Nat.factorial_le (by omega)
        exact (Nat.mul_le_mul_left _ h2).trans h1
    · right
      have : ¬ ∀ {B : Set Γ}, IsBlock K B → IsTrivialBlock B := fun h =>
        hprim ⟨fun {B} hB => h hB⟩
      push Not at this
      obtain ⟨B, hB, hBt⟩ := this
      unfold IsTrivialBlock at hBt
      push Not at hBt
      obtain ⟨hnt', huniv⟩ := hBt
      have hnt : ¬ B.Subsingleton := Set.not_subsingleton_iff.mpr hnt'
      have hne : B.Nonempty := hnt'.nonempty
      obtain ⟨b, m, hb, hm, hbm, hcard⟩ := imprim_card_le K hB hne hnt huniv
      refine (Nat.mul_le_mul_right _ hcard).trans ?_
      rw [← hbm]
      exact imprim_small hb hm (by omega) (by omega)
  · right
    push Not at htrans
    obtain ⟨x, y, hxy⟩ := htrans
    have hle : ∀ u v : Γ, (orbit K u).ncard ≤ (orbit K v).ncard := by
      intro u v
      obtain ⟨ψ, hψ, hψK⟩ := hK u v
      apply Set.ncard_le_ncard_of_injOn (fun z => ψ z)
      · intro z hz
        obtain ⟨k, rfl⟩ := hz
        refine ⟨⟨ψ * (k : Perm Γ) * ψ⁻¹, hψK k k.2⟩, ?_⟩
        show (ψ * (k : Perm Γ) * ψ⁻¹) v = ψ ((k : Perm Γ) u)
        rw [← hψ]
        simp [Perm.mul_apply]
      · exact ψ.injective.injOn
    have hEq : ∀ u v : Γ, (orbit K u).ncard = (orbit K v).ncard :=
      fun u v => le_antisymm (hle u v) (hle v u)
    have hdisj : Disjoint (orbit K x) (orbit K y) := by
      rcases orbit.eq_or_disjoint (G := K) x y with h | h
      · exfalso
        have : y ∈ orbit K x := by
          rw [h]; exact mem_orbit_self y
        obtain ⟨k, hk⟩ := this
        exact hxy k hk
      · exact h
    have h2 : 2 * (orbit K x).ncard ≤ Fintype.card Γ := by
      have h1 := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      have h3 := Set.ncard_le_card (orbit K x ∪ orbit K y)
      rw [Nat.card_eq_fintype_card] at h3
      rw [← hEq x y] at h1
      omega
    have hB : Fintype.card Γ - Fintype.card Γ / 2 ≤ Fintype.card Γ := Nat.sub_le _ _
    have := card_le_of_orbits_le K (Fintype.card Γ - Fintype.card Γ / 2) hB (by
      intro u
      rw [hEq u x]
      omega)
    rw [show Fintype.card Γ - (Fintype.card Γ - Fintype.card Γ / 2) = Fintype.card Γ / 2 by omega]
      at this
    exact (Nat.mul_le_mul_right _ this).trans (orbits_small hg8 hg)

/-! ## The `dm_main` argument with the orbit split at `n − r` -/

/-- The conclusion of the "core" step on a big orbit of `g` points (`δ = n − g` outside),
in a form that contradicts the index bounds. -/
def CoreOK (n r : ℕ) : Prop :=
  ∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ], n - r < Fintype.card Γ → Fintype.card Γ ≤ n →
    ∀ K : Subgroup (Perm Γ),
      (∀ x y : Γ, ∃ ψ : Perm Γ, ψ x = y ∧ ∀ k ∈ K, ψ * k * ψ⁻¹ ∈ K) →
      alternatingGroup Γ ≤ K ∨
        n.choose r * (Nat.card K * (n - Fintype.card Γ)!) ≤ n ! ∨
        n.choose (n / 2) * (Nat.card K * (n - Fintype.card Γ)!) ≤ 2 * n !

theorem dm_general {n r : ℕ} (hr : 1 ≤ r) (hrn : 2 * r ≤ n) (hcore : CoreOK n r)
    (H : Subgroup (Perm (Fin n)))
    (hhalf : 2 * H.index < n.choose (n / 2)) (hr' : H.index < n.choose r) :
    ∃ T : Set (Fin n), T.ncard < r ∧
      fixingSubgroup (Perm (Fin n)) T ⊓ alternatingGroup (Fin n) ≤ H := by
  have hcard : Nat.card H * H.index = n ! := by
    rw [Subgroup.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hHpos : 0 < Nat.card H := Nat.card_pos
  generalize H.index = I at hcard hhalf hr'
  -- facts about one orbit
  have horbit : ∀ x : Fin n, ∃ (p : Fin n → Prop) (_ : DecidablePred p),
      (∀ h ∈ H, ∀ y, p (h y) ↔ p y) ∧ (∀ y, p y ↔ y ∈ orbit H x) := by
    intro x
    refine ⟨fun y => y ∈ orbit H x, inferInstance, ?_, fun y => Iff.rfl⟩
    intro h hh y
    have hmem : ∀ (h : Perm (Fin n)), h ∈ H → ∀ y, y ∈ orbit H x → h y ∈ orbit H x := by
      intro h hh y ⟨a, ha⟩
      have ha' : a • x = y := ha
      exact ⟨⟨h, hh⟩ * a, by
        show ((⟨h, hh⟩ : H) * a) • x = h y
        rw [mul_smul, ha']; rfl⟩
    constructor
    · intro hy
      have := hmem h⁻¹ (H.inv_mem hh) _ hy
      simpa using this
    · exact hmem h hh y
  by_cases hbig : ∃ x : Fin n, n - r < (orbit H x).ncard
  · obtain ⟨x, hx⟩ := hbig
    let p : Fin n → Prop := fun y => y ∈ orbit H x
    have hinv : ∀ h ∈ H, ∀ y, p (h y) ↔ p y := by
      obtain ⟨q, _, hq, hqp⟩ := horbit x
      intro h hh y
      have := hq h hh y
      rwa [hqp, hqp] at this
    have hg : Fintype.card (Subtype p) = (orbit H x).ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hδ : Fintype.card {y // ¬ p y} + Fintype.card (Subtype p) = n := by
      have h1 : Fintype.card {y // ¬ p y} = Fintype.card (Fin n) - Fintype.card (Subtype p) :=
        Fintype.card_subtype_compl p
      have h2 : Fintype.card (Subtype p) ≤ Fintype.card (Fin n) := Fintype.card_subtype_le p
      rw [Fintype.card_fin] at h1 h2
      omega
    have hres := card_le_restrict (H := H) hinv
    have hK : ∀ u v : Subtype p, ∃ ψ : Perm (Subtype p), ψ u = v ∧
        ∀ k ∈ restrictSub p H, ψ * k * ψ⁻¹ ∈ restrictSub p H := by
      intro u v
      obtain ⟨a, ha⟩ := u.2
      obtain ⟨b, hb⟩ := v.2
      have hh : ((b * a⁻¹ : H) : Perm (Fin n)) ∈ H := (b * a⁻¹ : H).2
      have hu : ((b * a⁻¹ : H) : Perm (Fin n)) (u : Fin n) = (v : Fin n) := by
        have : (b * a⁻¹ : H) • (u : Fin n) = (v : Fin n) := by
          rw [← ha, ← hb, ← mul_smul]; simp
        exact this
      refine ⟨Equiv.Perm.subtypePerm _ (hinv _ hh), Subtype.ext hu, ?_⟩
      intro k hk
      exact restrict_conj hh (hinv _ hh) hk
    have hδn : n - Fintype.card (Subtype p) = Fintype.card {y // ¬ p y} := by omega
    rcases hcore (Subtype p) (by omega) (by omega) (restrictSub p H) hK with hA | h1 | h2
    · refine ⟨{y | ¬ p y}, ?_, fixing_le hA⟩
      have : ({y | ¬ p y} : Set (Fin n)).ncard = Fintype.card {y // ¬ p y} := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        try rfl
      rw [this]
      omega
    · exfalso
      rw [hδn] at h1
      have : n.choose r * Nat.card H ≤ I * Nat.card H := by
        calc n.choose r * Nat.card H
            ≤ n.choose r * (Nat.card (restrictSub p H) * (Fintype.card {y // ¬ p y})!) :=
              Nat.mul_le_mul_left _ hres
          _ ≤ n ! := h1
          _ = I * Nat.card H := by rw [← hcard, mul_comm]
      have := Nat.le_of_mul_le_mul_right this hHpos
      omega
    · exfalso
      rw [hδn] at h2
      have : n.choose (n / 2) * Nat.card H ≤ (2 * I) * Nat.card H := by
        calc n.choose (n / 2) * Nat.card H
            ≤ n.choose (n / 2) *
                (Nat.card (restrictSub p H) * (Fintype.card {y // ¬ p y})!) :=
              Nat.mul_le_mul_left _ hres
          _ ≤ 2 * n ! := h2
          _ = (2 * I) * Nat.card H := by rw [← hcard]; ring
      have := Nat.le_of_mul_le_mul_right this hHpos
      omega
  push Not at hbig
  by_cases hmid : ∃ x : Fin n, n - n / 2 < (orbit H x).ncard
  · exfalso
    obtain ⟨x, hx⟩ := hmid
    let p : Fin n → Prop := fun y => y ∈ orbit H x
    have hinv : ∀ h ∈ H, ∀ y, p (h y) ↔ p y := by
      obtain ⟨q, _, hq, hqp⟩ := horbit x
      intro h hh y
      have := hq h hh y
      rwa [hqp, hqp] at this
    have hg : Fintype.card (Subtype p) = (orbit H x).ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hδ : Fintype.card {y // ¬ p y} + Fintype.card (Subtype p) = n := by
      have h1 : Fintype.card {y // ¬ p y} = Fintype.card (Fin n) - Fintype.card (Subtype p) :=
        Fintype.card_subtype_compl p
      have h2 : Fintype.card (Subtype p) ≤ Fintype.card (Fin n) := Fintype.card_subtype_le p
      rw [Fintype.card_fin] at h1 h2
      omega
    have hres := card_le_restrict (H := H) hinv
    have hK'g : Nat.card (restrictSub p H) ≤ (Fintype.card (Subtype p))! := by
      have h1 : Nat.card (restrictSub p H) ≤ Nat.card (Perm (Subtype p)) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
      have h2 : Nat.card (Perm (Subtype p)) = (Fintype.card (Subtype p))! := by
        rw [Nat.card_perm, Nat.card_eq_fintype_card]
      exact h1.trans h2.le
    have hh : Nat.card H ≤ (Fintype.card (Subtype p))! * (Fintype.card {y // ¬ p y})! :=
      hres.trans (Nat.mul_le_mul_right _ hK'g)
    have hxle := hbig x
    have h1 := contra_set hcard hh hδ
    have h2 := choose_ge (n := n) (r := r) (δ := Fintype.card {y // ¬ p y}) (by omega) (by omega)
    omega
  · exfalso
    push Not at hmid
    have h1 := card_le_of_orbits_le H (n - n / 2) (by rw [Fintype.card_fin]; omega) hmid
    rw [Fintype.card_fin, show n - (n - n / 2) = n / 2 by omega] at h1
    have hb : Nat.card H ≤ 2 * (n / 2)! * (n - n / 2)! := by
      calc Nat.card H ≤ (n - n / 2)! * (n / 2)! := h1
        _ ≤ 2 * (n / 2)! * (n - n / 2)! := by
          nlinarith [Nat.factorial_pos (n / 2), Nat.factorial_pos (n - n / 2)]
    have := contra_half hcard hb
    omega

/-! ## The core step from Lax's `core_dichotomy` (big orbit of `≥ 11` points) -/

theorem coreOK_of_lax {n r : ℕ} (hn : r + 10 ≤ n) (hrn : 2 * r ≤ n) : CoreOK n r := by
  intro Γ _ _ hg hgn K hK
  rcases core_dichotomy (by omega) K hK with hA | hb
  · exact Or.inl hA
  · right; right
    have h3 := three_parts (n := n) (δ := n - Fintype.card Γ) (g := Fintype.card Γ)
      (by omega) (by omega)
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self n 2)
    calc n.choose (n / 2) * (Nat.card K * (n - Fintype.card Γ)!)
        ≤ n.choose (n / 2) * ((2 * (Fintype.card Γ / 2)! *
            (Fintype.card Γ - Fintype.card Γ / 2)!) * (n - Fintype.card Γ)!) := by gcongr
      _ = n.choose (n / 2) * (2 * ((n - Fintype.card Γ)! * ((Fintype.card Γ / 2)! *
            (Fintype.card Γ - Fintype.card Γ / 2)!))) := by ring
      _ ≤ n.choose (n / 2) * (2 * ((n / 2)! * (n - n / 2)!)) := by gcongr
      _ = 2 * (n.choose (n / 2) * (n / 2)! * (n - n / 2)!) := by ring
      _ = 2 * n ! := by rw [h1]

/-! ## `SmallIndexProperty n ⌊n/4⌋` for every `n ≥ 9` -/

theorem smallIndex_quarter_ge13 {n : ℕ} (hn : 13 ≤ n) : SmallIndexProperty n (n / 4) := by
  intro H hH
  have h2 := two_mul_choose_quarter_le (n := n) (by omega)
  exact dm_general (by omega) (by omega) (coreOK_of_lax (by omega) (by omega)) H (by omega) hH

/-- The core step for `9 ≤ n ≤ 12` (`r = ⌊n/4⌋`): big orbits of `8..10` points by `core_small`
and explicit numerics, of `11, 12` points by Lax's `core_dichotomy`. -/
theorem coreOK_small {n : ℕ} (hn9 : 9 ≤ n) (hn : n ≤ 12) : CoreOK n (n / 4) := by
  intro Γ _ _ hg hgn K hK
  by_cases h11 : 11 ≤ Fintype.card Γ
  · rcases core_dichotomy h11 K hK with hA | hb
    · exact Or.inl hA
    · right; right
      have h3 := three_parts (n := n) (δ := n - Fintype.card Γ) (g := Fintype.card Γ)
        (by omega) (by omega)
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self n 2)
      calc n.choose (n / 2) * (Nat.card K * (n - Fintype.card Γ)!)
          ≤ n.choose (n / 2) * ((2 * (Fintype.card Γ / 2)! *
              (Fintype.card Γ - Fintype.card Γ / 2)!) * (n - Fintype.card Γ)!) := by gcongr
        _ = n.choose (n / 2) * (2 * ((n - Fintype.card Γ)! * ((Fintype.card Γ / 2)! *
              (Fintype.card Γ - Fintype.card Γ / 2)!))) := by ring
        _ ≤ n.choose (n / 2) * (2 * ((n / 2)! * (n - n / 2)!)) := by gcongr
        _ = 2 * (n.choose (n / 2) * (n / 2)! * (n - n / 2)!) := by ring
        _ = 2 * n ! := by rw [h1]
  · push Not at h11
    rcases core_small (by omega) (by omega) K hK with hA | hb
    · exact Or.inl hA
    · right; left
      generalize Nat.card K = k at hb ⊢
      generalize Fintype.card Γ = g at hb hg hgn h11 ⊢
      interval_cases n <;> norm_num at hg hgn ⊢ <;> interval_cases g <;>
        norm_num [Nat.factorial, Nat.choose] at hb ⊢ <;> omega

theorem smallIndex_quarter_9to12 {n : ℕ} (hn9 : 9 ≤ n) (hn : n ≤ 12) :
    SmallIndexProperty n (n / 4) := by
  intro H hH
  have h2 := two_mul_choose_quarter_le (n := n) (by omega)
  exact dm_general (by omega) (by omega) (coreOK_small hn9 hn) H (by omega) hH

/-- **The small-index step for `k = ⌊n/4⌋`, every `n ≥ 9`** (ADO Lemma 8's range). -/
theorem smallIndex_quarter_all {n : ℕ} (hn : 9 ≤ n) : SmallIndexProperty n (n / 4) := by
  by_cases h : 13 ≤ n
  · exact smallIndex_quarter_ge13 h
  · exact smallIndex_quarter_9to12 hn (by omega)

/-! ## Gate bound `C(n, ⌊n/4⌋)` for every `n ≥ 9`, unconditional -/

variable {n : ℕ}

/-- **Gate bound `C(n, ⌊n/4⌋)`, `⊕ISO`, every `n ≥ 9`.** -/
theorem theoremBprime_ISO_all (hn : 9 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityISO) : n.choose (n / 4) ≤ C.s :=
  theoremBprime_ISO_of_smallIndex hn (fun _ => smallIndex_quarter_all hn) C hsym hC

theorem theoremBprime_TRI_all (hn : 9 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityTRI) : n.choose (n / 4) ≤ C.s :=
  theoremBprime_TRI_of_smallIndex hn (fun _ => smallIndex_quarter_all hn) C hsym hC

theorem theoremBprime_COMP_all (hn : 9 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityCOMP) : n.choose (n / 4) ≤ C.s :=
  theoremBprime_COMP_of_smallIndex hn (fun _ => smallIndex_quarter_all hn) C hsym hC

end SymmetricThresholdCircuits
