import SymmetricThresholdCircuits.EdgeVectorOrbits
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# `lem:prim1012` proved

Long version: `\label{lem:prim1012}`: for `n ∈ {10, 12}`, every non-constant
`a ∈ ℝ^{E_n}` whose stabiliser in `S_n` is primitive on the vertices has `|Orb(a)| > C(n, n/2)`.
The paper proves it by an exhaustive enumeration of regular graphs (`geng`, `countg --a`). This
file proves it with no enumeration, from Jordan's multiple-primitivity criterion
(`MulAction.IsPreprimitive.isMultiplyPreprimitive`, Mathlib, Wielandt 13.2), a fixed-point count
for `p`-groups, and Cauchy's and Sylow's theorems.

* `const_of_two_pretransitive`: a 2-transitive stabiliser fixes only constant vectors.
* `two_pretransitive_of_prime_cycle`: a primitive group containing a cycle of prime length
  `p < |α|` is 2-transitive (Jordan's criterion applied to the complement of the cycle's support).
* `prime_dvd_index_of_nonconst`: for every prime `p < n`, `p` divides `[S_n : Stab(a)]` when
  `Stab(a)` is primitive and `a` is not constant (a `p`-cycle of `S_n` has a conjugate inside
  `Stab(a)` whenever `p ∤ [S_n : Stab(a)]`).
* `twentythreehundredten_dvd_index`: at `n = 12`, `2·3·5·7·11 = 2310` divides the index.
* `sixhundredthirty_dvd_index`: at `n = 10`, `630 = 2·5·7·9` divides the index (`9 ∣` comes from
  a subgroup of order 27, which either has an orbit of size 9 or contains a 3-cycle).
* `prim1012_ten`, `prim1012_twelve`, `prim1012_10_12`: `Prim1012 10`, `Prim1012 12`.
-/

namespace SymmetricThresholdCircuits

open Equiv MulAction Equiv.Perm
open scoped Classical Pointwise

/-! ## A 2-transitive stabiliser fixes only constant vectors -/

theorem const_of_two_pretransitive {n : ℕ} (a : Wt n)
    (h2 : IsMultiplyPretransitive (stabilizer (Perm (Fin n)) a) (Fin n) 2) :
    ∀ e e' : Edge n, a e = a e' := by
  rw [is_two_pretransitive_iff] at h2
  intro e e'
  obtain ⟨u, v, huv⟩ := edge_mk e
  obtain ⟨u', v', huv'⟩ := edge_mk e'
  have hne : u ≠ v := by
    intro h; apply e.2; rw [huv, h]; exact Sym2.mk_isDiag_iff.mpr rfl
  have hne' : u' ≠ v' := by
    intro h; apply e'.2; rw [huv', h]; exact Sym2.mk_isDiag_iff.mpr rfl
  obtain ⟨⟨g, hg⟩, hgu, hgv⟩ := h2 hne hne'
  have hgu' : g u = u' := hgu
  have hgv' : g v = v' := hgv
  have hga : g • a = a := hg
  have hee : g⁻¹ • e' = e := by
    apply Subtype.ext
    rw [smul_edge_val, huv', huv, Sym2.map_mk, ← hgu', ← hgv']
    simp
  calc a e = a (g⁻¹ • e') := by rw [hee]
    _ = (g • a) e' := (smul_wt_apply g a e').symm
    _ = a e' := by rw [hga]

/-! ## Jordan: a primitive group with a cycle of prime length `p < |α|` is 2-transitive -/

theorem two_pretransitive_of_prime_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Perm α)} (hG : IsPreprimitive G α) {g : Perm α} (hgc : g.IsCycle)
    (hp : (g.support.card).Prime) (hlt : g.support.card < Fintype.card α) (hg : g ∈ G) :
    IsMultiplyPretransitive G α 2 := by
  have hp2 := hp.two_le
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card α = g.support.card + m + 1 :=
    ⟨Fintype.card α - g.support.card - 1, by omega⟩
  have hsc : Set.ncard ((g.support : Set α)ᶜ) = m + 1 := by
    have h := Set.ncard_add_ncard_compl (g.support : Set α)
    rw [Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h
    omega
  have hmul : IsMultiplyPreprimitive G α (m + 2) := by
    apply hG.isMultiplyPreprimitive (s := ((g.support : Set α)ᶜ)) hsc
    · rw [Nat.card_eq_fintype_card]; omega
    · have := isPretransitive_of_isCycle_mem hgc hg
      apply IsPreprimitive.of_prime_card
      convert hp
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      apply congr_arg
      ext x
      simp [SubMulAction.mem_ofFixingSubgroup_iff]
  have : IsMultiplyPretransitive G α (m + 2) := hmul.isMultiplyPretransitive
  exact isMultiplyPretransitive_of_le (n := m + 2) (by omega)
    (by rw [Nat.card_eq_fintype_card]; omega)

/-! ## A `p`-element of `G` has a conjugate in every subgroup of index prime to `p` -/

theorem exists_conj_mem_of_not_dvd_index {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) (hp : ¬ p ∣ H.index) (c : G) (hc : IsPGroup p (Subgroup.zpowers c)) :
    ∃ g : G, g⁻¹ * c * g ∈ H := by
  obtain ⟨q, hq⟩ := hc.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ H) hp
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨g, ?_⟩
  have h1 : (c • (QuotientGroup.mk g : G ⧸ H)) = QuotientGroup.mk g :=
    hq ⟨c, Subgroup.mem_zpowers c⟩
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at h1
  have h2 := H.inv_mem h1
  simpa [mul_inv_rev, mul_assoc] using h2

/-! ## Every prime `p < n` divides the index of a primitive stabiliser of a non-constant vector -/

theorem prime_dvd_index_of_nonconst {n p : ℕ} (hp : p.Prime) (hpn : p < n) (a : Wt n)
    (hnc : ∃ e e' : Edge n, a e ≠ a e')
    (hprim : IsPreprimitive (stabilizer (Perm (Fin n)) a) (Fin n)) :
    p ∣ (stabilizer (Perm (Fin n)) a).index := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero n := ⟨by omega⟩
  have hp2 := hp.two_le
  by_contra hdvd
  let i : Fin n := ⟨p - 1, by omega⟩
  have hi0 : i ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [i] at this
    omega
  have hcyc : (Fin.cycleRange i).IsCycle := Fin.isCycle_cycleRange hi0
  have hsupp : (Fin.cycleRange i).support.card = p := by
    rw [← Equiv.Perm.sum_cycleType, Fin.cycleType_cycleRange hi0]
    simp [i]
    omega
  have hpg : IsPGroup p (Subgroup.zpowers (Fin.cycleRange i)) := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers, hcyc.orderOf, hsupp, pow_one]
  obtain ⟨g, hg⟩ := exists_conj_mem_of_not_dvd_index _ hdvd _ hpg
  have hc'cyc : (g⁻¹ * Fin.cycleRange i * g).IsCycle := by
    have := hcyc.conj (g := g⁻¹)
    simpa using this
  have hc'supp : (g⁻¹ * Fin.cycleRange i * g).support.card = p := by
    have := Equiv.Perm.card_support_conj (σ := g⁻¹) (τ := Fin.cycleRange i)
    simpa [hsupp] using this
  have h2 := two_pretransitive_of_prime_cycle hprim hc'cyc (by rw [hc'supp]; exact hp)
    (by rw [hc'supp, Fintype.card_fin]; exact hpn) hg
  obtain ⟨e, e', hne⟩ := hnc
  exact hne (const_of_two_pretransitive a h2 e e')

/-! ## `n = 12`: `2310 ∣ [S_12 : Stab(a)]` -/

theorem index_pos_stab {n : ℕ} (a : Wt n) : 0 < (stabilizer (Perm (Fin n)) a).index :=
  Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)

theorem twentythreehundredten_dvd_index (a : Wt 12) (hnc : ∃ e e' : Edge 12, a e ≠ a e')
    (hprim : IsPreprimitive (stabilizer (Perm (Fin 12)) a) (Fin 12)) :
    2310 ∣ (stabilizer (Perm (Fin 12)) a).index := by
  have h2 := prime_dvd_index_of_nonconst Nat.prime_two (by norm_num) a hnc hprim
  have h3 := prime_dvd_index_of_nonconst Nat.prime_three (by norm_num) a hnc hprim
  have h5 := prime_dvd_index_of_nonconst (by norm_num : Nat.Prime 5) (by norm_num) a hnc hprim
  have h7 := prime_dvd_index_of_nonconst (by norm_num : Nat.Prime 7) (by norm_num) a hnc hprim
  have h11 := prime_dvd_index_of_nonconst (by norm_num : Nat.Prime 11) (by norm_num) a hnc hprim
  have h6 : 6 ∣ _ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3
  have h30 : 30 ∣ _ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h6 h5
  have h210 : 210 ∣ _ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h30 h7
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 210 11) h210 h11

/-- **`lem:prim1012` at `n = 12`.** -/
theorem prim1012_twelve : Prim1012 12 := by
  intro a hnc hprim
  rw [← MulAction.index_stabilizer]
  have hd := twentythreehundredten_dvd_index a hnc hprim
  have hle := Nat.le_of_dvd (index_pos_stab a) hd
  have hc : (12 : ℕ).choose (12 / 2) = 924 := by decide
  rw [hc]
  omega

/-! ## `n = 10`: a subgroup of order 27 has an orbit of size 9 or contains a 3-cycle -/

/-- An element of order dividing 3 that fixes a point of an invariant set of at most 3 points
fixes the whole set. -/
theorem fix_of_cube_one {α : Type*} {g : Perm α} (hg3 : g ^ 3 = 1) {S : Set α}
    (hSf : S.Finite) (hS : S.ncard ≤ 3) (hinv : ∀ y ∈ S, g y ∈ S) {x : α} (hx : x ∈ S)
    (hgx : g x = x) : ∀ y ∈ S, g y = y := by
  intro y hy
  by_contra hne
  have hgy : g y ∈ S := hinv y hy
  have hggy : g (g y) ∈ S := hinv _ hgy
  have h3y : g (g (g y)) = y := by
    have := congrArg (fun f : Perm α => f y) hg3
    simpa [pow_succ, Perm.mul_apply] using this
  have d1 : y ≠ x := fun h => hne (h ▸ hgx)
  have d2 : g y ≠ x := fun h => d1 (g.injective (h.trans hgx.symm))
  have d3 : g (g y) ≠ x := fun h => d2 (g.injective (h.trans hgx.symm))
  have d4 : g (g y) ≠ g y := fun h => hne (g.injective h)
  have d5 : g (g y) ≠ y := fun h => hne (by rw [h] at h3y; exact h3y)
  have hsub : ({x, y, g y, g (g y)} : Set α) ⊆ S := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({x, y, g y, g (g y)} : Set α).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair d4.symm]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hne h.symm, fun h => d5 h.symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨d1.symm, d2.symm, d3.symm⟩
  have := Set.ncard_le_ncard hsub hSf
  omega

/-- A nontrivial subgroup of a subgroup of order 27 contains an element of order 3. -/
theorem exists_cube_one {α : Type*} [Fintype α] {P K : Subgroup (Perm α)} (hP : Nat.card P = 27)
    (hKP : K ≤ P) {f : Perm α} (hfK : f ∈ K) (hf1 : f ≠ 1) : ∃ g ∈ K, g ^ 3 = 1 ∧ g ≠ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdvd : Nat.card K ∣ 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num, ← hP]; exact Subgroup.card_dvd_of_le hKP
  obtain ⟨j, hj, hjK⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
  have hK1 : Nat.card K ≠ 1 := by
    intro h
    rw [Subgroup.card_eq_one] at h
    rw [h] at hfK
    exact hf1 (Subgroup.mem_bot.mp hfK)
  have h3 : 3 ∣ Nat.card K := by
    rw [hjK]
    rcases j with _ | j
    · rw [pow_zero] at hjK; exact absurd hjK hK1
    · exact dvd_pow_self 3 (Nat.succ_ne_zero j)
  obtain ⟨⟨g, hgK⟩, hg⟩ := exists_prime_orderOf_dvd_card' 3 h3
  refine ⟨g, hgK, ?_, ?_⟩
  · have := pow_orderOf_eq_one (⟨g, hgK⟩ : K)
    rw [hg] at this
    exact congrArg Subtype.val this
  · intro h1
    have : (⟨g, hgK⟩ : K) = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hg
    omega

theorem orbit_ncard_le_three (P : Subgroup (Perm (Fin 10))) (hpg : IsPGroup 3 P)
    (h9 : ∀ x : Fin 10, (orbit P x).ncard ≠ 9) (x : Fin 10) : (orbit P x).ncard ≤ 3 := by
  obtain ⟨k, hk⟩ := hpg.card_orbit x
  rw [Nat.card_coe_set_eq] at hk
  have hle : (orbit P x).ncard ≤ 10 := by
    calc (orbit P x).ncard ≤ (Set.univ : Set (Fin 10)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _)
      _ = 10 := by simp [Set.ncard_univ]
  rcases k with _ | _ | _ | k
  · rw [pow_zero] at hk; omega
  · rw [pow_one] at hk; omega
  · exact absurd (by simpa using hk) (h9 x)
  · have : 27 ≤ 3 ^ (k + 3) := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem mem_orbit_of_mem {P : Subgroup (Perm (Fin 10))} {g : Perm (Fin 10)} (hg : g ∈ P)
    {x y : Fin 10} (hy : y ∈ orbit P x) : g y ∈ orbit P x := by
  obtain ⟨⟨k, hk⟩, rfl⟩ := hy
  exact ⟨⟨g * k, P.mul_mem hg hk⟩, by simp [Subgroup.mk_smul, Perm.smul_def, Perm.mul_apply]⟩

theorem orbit_ncard_three_of_moved (P : Subgroup (Perm (Fin 10))) (hpg : IsPGroup 3 P)
    (h9 : ∀ x : Fin 10, (orbit P x).ncard ≠ 9) {g : Perm (Fin 10)} (hg : g ∈ P) {x : Fin 10}
    (hgx : g x ≠ x) : (orbit P x).ncard = 3 := by
  have hle := orbit_ncard_le_three P hpg h9 x
  have hsub : ({x, g x} : Set (Fin 10)) ⊆ orbit P x := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact mem_orbit_self z
    · exact mem_orbit_of_mem hg (mem_orbit_self x)
  have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hgx.symm] at h2
  obtain ⟨k, hk⟩ := hpg.card_orbit x
  rw [Nat.card_coe_set_eq] at hk
  rcases k with _ | _ | k
  · rw [pow_zero] at hk; omega
  · simpa using hk
  · have : 9 ≤ 3 ^ (k + 2) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- **A subgroup of `S_10` of order 27 has an orbit of size 9 or contains a 3-cycle.** -/
theorem orbit_nine_or_threeCycle (P : Subgroup (Perm (Fin 10))) (hP : Nat.card P = 27) :
    (∃ x : Fin 10, (orbit P x).ncard = 9) ∨ ∃ g ∈ P, g.IsThreeCycle := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h9, h3c⟩ := hcon
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpg : IsPGroup 3 P := IsPGroup.of_card (n := 3) (by rw [hP]; norm_num)
  -- a moved point `x1`; its orbit has 3 points
  have hPne : P ≠ ⊥ := by
    intro h; rw [h] at hP; simp at hP
  obtain ⟨k, hkP, hk1⟩ := P.bot_or_exists_ne_one.resolve_left hPne
  obtain ⟨x1, hx1⟩ : ∃ x, (k : Perm (Fin 10)) x ≠ x := by
    by_contra h; push Not at h; exact hk1 (Perm.ext h)
  have hO1 := orbit_ncard_three_of_moved P hpg h9 hkP hx1
  -- pigeonhole: some `f ≠ 1` in `P` fixes `x1`
  have hpig1 : ∃ f ∈ P ⊓ stabilizer (Perm (Fin 10)) x1, f ≠ 1 := by
    obtain ⟨u, -, w, -, huw, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset P)) (t := (orbit P x1).toFinset)
      (f := fun q : P => (q : Perm (Fin 10)) x1)
      (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hP, ← Set.ncard_eq_toFinset_card',
            hO1]; norm_num)
      (by intro q _; simpa using mem_orbit_of_mem q.2 (mem_orbit_self x1))
    refine ⟨(w : Perm (Fin 10))⁻¹ * u, ⟨P.mul_mem (P.inv_mem w.2) u.2, ?_⟩, ?_⟩
    · show ((w : Perm (Fin 10))⁻¹ * u) • x1 = x1
      rw [Perm.smul_def, Perm.mul_apply]
      have heq' : (u : Perm (Fin 10)) x1 = (w : Perm (Fin 10)) x1 := heq
      rw [heq']; exact (w : Perm (Fin 10)).symm_apply_apply x1
    · intro h
      apply huw
      apply Subtype.ext
      rw [inv_mul_eq_one] at h
      exact h.symm
  obtain ⟨f, hfK, hf1⟩ := hpig1
  obtain ⟨g, hgK, hg3, hg1⟩ := exists_cube_one hP inf_le_left hfK hf1
  have hgP : g ∈ P := hgK.1
  have hgx1 : g x1 = x1 := hgK.2
  have hfixO1 : ∀ y ∈ orbit P x1, g y = y :=
    fix_of_cube_one hg3 (Set.toFinite _) hO1.le (fun y hy => mem_orbit_of_mem hgP hy)
      (mem_orbit_self x1) hgx1
  -- a point `x2` moved by `g`, outside the orbit of `x1`
  obtain ⟨x2, hx2⟩ : ∃ x, g x ≠ x := by
    by_contra h; push Not at h; exact hg1 (Perm.ext h)
  have hx2O1 : x2 ∉ orbit P x1 := fun h => hx2 (hfixO1 x2 h)
  have hO2 := orbit_ncard_three_of_moved P hpg h9 hgP hx2
  have hdisj : Disjoint (orbit P x1) (orbit P x2) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    apply hx2O1
    obtain ⟨⟨k1, hk1P⟩, rfl⟩ := hy1
    obtain ⟨⟨k2, hk2P⟩, hk2⟩ := hy2
    have : x2 = (k2⁻¹ * k1) x1 := by
      have h := congrArg (fun z => k2⁻¹ z) hk2
      simp only [Subgroup.mk_smul, Perm.smul_def] at h
      have hx : k2⁻¹ (k2 x2) = x2 := k2.symm_apply_apply x2
      rw [Perm.mul_apply, ← h]
      exact hx.symm
    rw [this]
    exact mem_orbit_of_mem (P.mul_mem (P.inv_mem hk2P) hk1P) (mem_orbit_self x1)
  -- pigeonhole: some `f' ≠ 1` in `P` fixes `x1` and `x2`
  have hpig2 : ∃ f ∈ P ⊓ stabilizer (Perm (Fin 10)) x1 ⊓ stabilizer (Perm (Fin 10)) x2,
      f ≠ 1 := by
    obtain ⟨u, -, w, -, huw, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset P)) (t := (orbit P x1).toFinset ×ˢ (orbit P x2).toFinset)
      (f := fun q : P => ((q : Perm (Fin 10)) x1, (q : Perm (Fin 10)) x2))
      (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hP, Finset.card_product,
            ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card', hO1, hO2]; norm_num)
      (by
        intro q _
        simp only [Finset.coe_product, Set.mem_prod, Set.coe_toFinset]
        exact ⟨mem_orbit_of_mem q.2 (mem_orbit_self x1), mem_orbit_of_mem q.2 (mem_orbit_self x2)⟩)
    simp only [Prod.mk.injEq] at heq
    refine ⟨(w : Perm (Fin 10))⁻¹ * u, ⟨⟨P.mul_mem (P.inv_mem w.2) u.2, ?_⟩, ?_⟩, ?_⟩
    · show ((w : Perm (Fin 10))⁻¹ * u) • x1 = x1
      rw [Perm.smul_def, Perm.mul_apply, heq.1]; exact (w : Perm (Fin 10)).symm_apply_apply x1
    · show ((w : Perm (Fin 10))⁻¹ * u) • x2 = x2
      rw [Perm.smul_def, Perm.mul_apply, heq.2]; exact (w : Perm (Fin 10)).symm_apply_apply x2
    · intro h
      apply huw
      apply Subtype.ext
      rw [inv_mul_eq_one] at h
      exact h.symm
  obtain ⟨f', hf'L, hf'1⟩ := hpig2
  obtain ⟨g', hg'L, hg'3, hg'1⟩ :=
    exists_cube_one hP (le_trans inf_le_left inf_le_left) hf'L hf'1
  have hg'P : g' ∈ P := hg'L.1.1
  have hfix1 : ∀ y ∈ orbit P x1, g' y = y :=
    fix_of_cube_one hg'3 (Set.toFinite _) hO1.le (fun y hy => mem_orbit_of_mem hg'P hy)
      (mem_orbit_self x1) hg'L.1.2
  have hfix2 : ∀ y ∈ orbit P x2, g' y = y :=
    fix_of_cube_one hg'3 (Set.toFinite _) hO2.le (fun y hy => mem_orbit_of_mem hg'P hy)
      (mem_orbit_self x2) hg'L.2
  -- `g'` fixes at least 6 points and has order 3, so it is a 3-cycle
  have hsubc : (orbit P x1 ∪ orbit P x2).toFinset ⊆ g'.supportᶜ := by
    intro y hy
    rw [Set.mem_toFinset] at hy
    rw [Finset.mem_compl, Perm.mem_support, not_not]
    rcases hy with hy | hy
    · exact hfix1 y hy
    · exact hfix2 y hy
  have h6 : 6 ≤ g'.supportᶜ.card := by
    have := Finset.card_le_card hsubc
    rw [← Set.ncard_eq_toFinset_card', Set.ncard_union_eq hdisj, hO1, hO2] at this
    exact this
  have hmod := Equiv.Perm.card_compl_support_modEq (p := 3) (n := 1) (σ := g')
    (by rw [pow_one]; exact hg'3)
  rw [Fintype.card_fin] at hmod
  have hcompl : g'.supportᶜ.card = 10 - g'.support.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hsl : g'.support.card ≤ 10 := by
    have := Finset.card_le_univ g'.support
    rwa [Fintype.card_fin] at this
  have hs0 : g'.support.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero, Perm.support_eq_empty_iff] at h
    exact hg'1 h
  unfold Nat.ModEq at hmod
  have hs3 : g'.support.card = 3 := by omega
  exact h3c g' hg'P (card_support_eq_three_iff.mp hs3)

/-! ## `n = 10`: `630 ∣ [S_10 : Stab(a)]` -/

/-- If a subgroup `P ≤ H` has an orbit of 9 points on `Fin 10` and `H` is transitive, then `H`
is 2-transitive. -/
theorem two_pretransitive_of_orbit_nine {H P : Subgroup (Perm (Fin 10))} (hPH : P ≤ H)
    [IsPretransitive H (Fin 10)] (x : Fin 10) (h9 : (orbit P x).ncard = 9) :
    IsMultiplyPretransitive H (Fin 10) 2 := by
  set O := orbit P x with hO
  have hc : Oᶜ.ncard = 1 := by
    have h := Set.ncard_add_ncard_compl O
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, h9] at h
    omega
  obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hc
  have hvO : v ∉ O := by
    have : v ∈ Oᶜ := by rw [hv]; exact Set.mem_singleton v
    exact this
  have hmemO : ∀ w, w ≠ v → w ∈ O := by
    intro w hw
    by_contra h
    have : w ∈ Oᶜ := h
    rw [hv] at this
    exact hw this
  have hPv : ∀ k ∈ P, k v = v := by
    intro k hk
    by_contra hne
    apply hvO
    have h1 : k v ∈ O := hmemO _ hne
    have h2 : k⁻¹ (k v) ∈ O := mem_orbit_of_mem (P.inv_mem hk) h1
    have h3 : k⁻¹ (k v) = v := k.symm_apply_apply v
    rwa [h3] at h2
  rw [is_two_pretransitive_iff]
  intro a b c d hab hcd
  obtain ⟨h1, hh1⟩ := exists_smul_eq H a v
  obtain ⟨h2, hh2⟩ := exists_smul_eq H c v
  have hh1' : (h1 : Perm (Fin 10)) a = v := hh1
  have hh2' : (h2 : Perm (Fin 10)) c = v := hh2
  have hb : (h1 : Perm (Fin 10)) b ∈ O := by
    apply hmemO
    intro h
    exact hab ((h1 : Perm (Fin 10)).injective (hh1'.trans h.symm))
  have hd : (h2 : Perm (Fin 10)) d ∈ O := by
    apply hmemO
    intro h
    exact hcd ((h2 : Perm (Fin 10)).injective (hh2'.trans h.symm))
  obtain ⟨⟨k1, hk1⟩, hk1b⟩ := hb
  obtain ⟨⟨k2, hk2⟩, hk2d⟩ := hd
  have hk1b' : k1 x = (h1 : Perm (Fin 10)) b := hk1b
  have hk2d' : k2 x = (h2 : Perm (Fin 10)) d := hk2d
  set k : Perm (Fin 10) := k2 * k1⁻¹ with hk
  have hkP : k ∈ P := P.mul_mem hk2 (P.inv_mem hk1)
  have hkb : k ((h1 : Perm (Fin 10)) b) = (h2 : Perm (Fin 10)) d := by
    rw [hk, Perm.mul_apply, ← hk1b', ← hk2d']
    congr 1
    exact k1.symm_apply_apply x
  refine ⟨⟨(h2 : Perm (Fin 10))⁻¹ * k * h1, H.mul_mem (H.mul_mem (H.inv_mem h2.2) (hPH hkP)) h1.2⟩,
    ?_, ?_⟩
  · show ((h2 : Perm (Fin 10))⁻¹ * k * h1) a = c
    rw [Perm.mul_apply, Perm.mul_apply, hh1', hPv k hkP, ← hh2']
    exact (h2 : Perm (Fin 10)).symm_apply_apply c
  · show ((h2 : Perm (Fin 10))⁻¹ * k * h1) b = d
    rw [Perm.mul_apply, Perm.mul_apply, hkb]
    exact (h2 : Perm (Fin 10)).symm_apply_apply d

theorem nine_dvd_index (a : Wt 10) (hnc : ∃ e e' : Edge 10, a e ≠ a e')
    (hprim : IsPreprimitive (stabilizer (Perm (Fin 10)) a) (Fin 10)) :
    9 ∣ (stabilizer (Perm (Fin 10)) a).index := by
  set H := stabilizer (Perm (Fin 10)) a with hH
  by_contra h9
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Nat.card H * H.index = 3628800 := by
    rw [Subgroup.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have h27 : 3 ^ 3 ∣ Nat.card H := by
    have h81 : 81 ∣ Nat.card H * H.index := by rw [hcard]; norm_num
    by_cases h3 : 3 ∣ H.index
    · obtain ⟨j, hj⟩ := h3
      have hj3 : ¬ 3 ∣ j := by
        rintro ⟨l, rfl⟩; exact h9 ⟨l, by rw [hj]; ring⟩
      rw [hj] at h81
      have h27' : 27 ∣ Nat.card H * j := by
        have : 81 = 3 * 27 := by norm_num
        rw [this, show Nat.card H * (3 * j) = 3 * (Nat.card H * j) by ring] at h81
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h81
      have hcop : Nat.Coprime 27 j := by
        have : Nat.Coprime 3 j := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hj3
        simpa using Nat.Coprime.pow_left 3 this
      simpa using hcop.dvd_of_dvd_mul_right h27'
    · have hcop : Nat.Coprime 81 H.index := by
        have : Nat.Coprime 3 H.index := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
        simpa using Nat.Coprime.pow_left 4 this
      have := hcop.dvd_of_dvd_mul_right h81
      exact (show 3 ^ 3 ∣ 81 by norm_num).trans this
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 3 h27
  set P := K.map H.subtype with hPdef
  have hP : Nat.card P = 27 := by
    rw [hPdef, Subgroup.card_map_of_injective H.subtype_injective, hK]; norm_num
  have hPH : P ≤ H := Subgroup.map_subtype_le K
  obtain ⟨e, e', hne⟩ := hnc
  rcases orbit_nine_or_threeCycle P hP with ⟨x, hx⟩ | ⟨g, hgP, hg3⟩
  · have : IsPretransitive H (Fin 10) := hprim.toIsPretransitive
    exact hne (const_of_two_pretransitive a (two_pretransitive_of_orbit_nine hPH x hx) e e')
  · have h2 := two_pretransitive_of_prime_cycle hprim hg3.isCycle
      (by rw [hg3.card_support]; exact Nat.prime_three)
      (by rw [hg3.card_support, Fintype.card_fin]; norm_num) (hPH hgP)
    exact hne (const_of_two_pretransitive a h2 e e')

theorem sixhundredthirty_dvd_index (a : Wt 10) (hnc : ∃ e e' : Edge 10, a e ≠ a e')
    (hprim : IsPreprimitive (stabilizer (Perm (Fin 10)) a) (Fin 10)) :
    630 ∣ (stabilizer (Perm (Fin 10)) a).index := by
  have h2 := prime_dvd_index_of_nonconst Nat.prime_two (by norm_num) a hnc hprim
  have h5 := prime_dvd_index_of_nonconst (by norm_num : Nat.Prime 5) (by norm_num) a hnc hprim
  have h7 := prime_dvd_index_of_nonconst (by norm_num : Nat.Prime 7) (by norm_num) a hnc hprim
  have h9 := nine_dvd_index a hnc hprim
  have h10 : 10 ∣ _ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h5
  have h70 : 70 ∣ _ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h10 h7
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 70 9) h70 h9

/-- **`lem:prim1012` at `n = 10`.** -/
theorem prim1012_ten : Prim1012 10 := by
  intro a hnc hprim
  rw [← MulAction.index_stabilizer]
  have hd := sixhundredthirty_dvd_index a hnc hprim
  have hle := Nat.le_of_dvd (index_pos_stab a) hd
  have hc : (10 : ℕ).choose (10 / 2) = 252 := by decide
  rw [hc]
  omega

/-- **`lem:prim1012`**, both cases: the hypothesis every theorem in `OrbitO`, `MainGate`, `E1`
and `RangeN2` takes, now discharged. -/
theorem prim1012_10_12 {n : ℕ} (h : n = 10 ∨ n = 12) : Prim1012 n := by
  rcases h with rfl | rfl
  · exact prim1012_ten
  · exact prim1012_twelve

/-- The orbit bounds this file proves, in the form the paper's step B3:6 uses:
`|Orb(a)| ≥ 630` at `n = 10` and `|Orb(a)| ≥ 2310` at `n = 12`. -/
theorem prim_orbit_ge_ten (a : Wt 10) (hnc : ∃ e e' : Edge 10, a e ≠ a e')
    (hprim : IsPreprimitive (stabilizer (Perm (Fin 10)) a) (Fin 10)) :
    630 ≤ (orbit (Perm (Fin 10)) a).ncard := by
  rw [← MulAction.index_stabilizer]
  exact Nat.le_of_dvd (index_pos_stab a) (sixhundredthirty_dvd_index a hnc hprim)

theorem prim_orbit_ge_twelve (a : Wt 12) (hnc : ∃ e e' : Edge 12, a e ≠ a e')
    (hprim : IsPreprimitive (stabilizer (Perm (Fin 12)) a) (Fin 12)) :
    2310 ≤ (orbit (Perm (Fin 12)) a).ncard := by
  rw [← MulAction.index_stabilizer]
  exact Nat.le_of_dvd (index_pos_stab a) (twentythreehundredten_dvd_index a hnc hprim)

end SymmetricThresholdCircuits

