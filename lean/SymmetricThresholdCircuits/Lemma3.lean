import SymmetricThresholdCircuits.Lemma2

/-!
# Orbit versus twin classes (`lem:twin` and the orbit estimates)

Call `u, v` *twins* for `a` if the transposition `(u v)` fixes `a` (`Twin`). Proved here:

* (0) twinship is an equivalence relation, and `Twin (π a) (π u) (π v) ↔ Twin a u v` ;
* (i) a set `X` of pairwise non-twins forces `|Orb(a)| ≥ 2^{⌈⌊|X|/2⌋/3⌉}` (with the
  Caro–Wei step done by a minimum-in-degree induction, `exists_indep`): `lemma3_i`;
* the complement of a twin class is a support: `isSupport_compl_class`;
* **(ii′), replacing (ii) and (iii)**: for every twin-closed vertex set `U` (a union of twin
  classes), `C(n, |U|) ≤ |Orb(a)| · 2^K`, where `K` bounds the size of every pairwise-non-twin
  set of every element of the orbit (`choose_le_card_orbF_mul`). Proof: `S_n` moves `U` onto
  every `|U|`-set, each image is twin-closed for the moved vector, and a vector with `k` twin
  classes has `2^k` twin-closed sets. This uses `2^k` where the paper's argument uses `k!`.
* the combination used for the `2^r` gate bound (`TheoremB.lean`): if `|Orb(a)| < 2^r` then `a` has a support of size
  `< 14 r` (`small_orbit_support`).

The paper's corresponding estimates are not formalized as stated; (ii′) gives what `TheoremB.lean` uses, with
room to spare (see `TheoremB.lean`).
-/

namespace SymmetricThresholdCircuits

open Finset
open scoped Classical

variable {n : ℕ}

/-! ## `abar` and the action -/

theorem abar_smul (π : Equiv.Perm (Fin n)) (a : Wt n) (z : Sym2 (Fin n)) :
    abar (π • a) z = abar a (z.map ⇑π⁻¹) := by
  unfold abar
  by_cases hz : z.IsDiag
  · have : (z.map ⇑π⁻¹).IsDiag := (Sym2.isDiag_map (π⁻¹).injective).mpr hz
    rw [dif_pos hz, dif_pos this]
  · have : ¬ (z.map ⇑π⁻¹).IsDiag := fun h => hz ((Sym2.isDiag_map (π⁻¹).injective).mp h)
    rw [dif_neg hz, dif_neg this]
    rfl

theorem abar_diag (a : Wt n) (p : Fin n) : abar a s(p, p) = 0 := by
  unfold abar
  rw [dif_pos (Sym2.mk_isDiag_iff.mpr rfl)]

theorem wt_eq_of_abar {a b : Wt n} (h : ∀ z, abar a z = abar b z) : a = b := by
  funext e
  have := h e.1
  unfold abar at this
  rwa [dif_neg e.2, dif_neg e.2] at this

/-! ## The orbit as a finset -/

/-- `Orb(a)` as a finset. -/
noncomputable def orbF (a : Wt n) : Finset (Wt n) :=
  univ.image fun π : Equiv.Perm (Fin n) => π • a

theorem mem_orbF {a b : Wt n} : b ∈ orbF a ↔ ∃ π : Equiv.Perm (Fin n), π • a = b := by
  simp [orbF]

theorem self_mem_orbF (a : Wt n) : a ∈ orbF a := mem_orbF.mpr ⟨1, one_smul _ a⟩

theorem coe_orbF (a : Wt n) :
    (orbF a : Set (Wt n)) = MulAction.orbit (Equiv.Perm (Fin n)) a := by
  ext b
  rw [mem_coe, mem_orbF, MulAction.mem_orbit_iff]

theorem card_orbF (a : Wt n) :
    (orbF a).card = (MulAction.orbit (Equiv.Perm (Fin n)) a).ncard := by
  rw [← coe_orbF, Set.ncard_coe_finset]

theorem orbF_of_mem {a b : Wt n} (hb : b ∈ orbF a) : orbF b = orbF a := by
  obtain ⟨π, rfl⟩ := mem_orbF.mp hb
  ext c
  simp only [mem_orbF]
  constructor
  · rintro ⟨σ, rfl⟩; exact ⟨σ * π, mul_smul _ _ _⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨σ * π⁻¹, ?_⟩
    rw [← mul_smul, inv_mul_cancel_right]

/-! ## (0): twins -/

/-- `u, v` are twins for `a`: the transposition `(u v)` fixes `a`. -/
def Twin (a : Wt n) (u v : Fin n) : Prop := Equiv.swap u v • a = a

theorem twin_refl (a : Wt n) (u : Fin n) : Twin a u u := by
  unfold Twin
  rw [Equiv.swap_self, ← Equiv.Perm.one_def, one_smul]

theorem twin_symm {a : Wt n} {u v : Fin n} (h : Twin a u v) : Twin a v u := by
  unfold Twin at *
  rwa [Equiv.swap_comm]

theorem twin_trans {a : Wt n} {u v w : Fin n} (h1 : Twin a u v) (h2 : Twin a v w) :
    Twin a u w := by
  by_cases huv : u = v
  · subst huv; exact h2
  by_cases hvw : v = w
  · subst hvw; exact h1
  by_cases huw : u = w
  · subst huw; exact twin_refl a u
  have hconj : Equiv.swap u w = Equiv.swap u v * Equiv.swap v w * Equiv.swap u v := by
    have := Equiv.swap_apply_apply (Equiv.swap u v) v w
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm huw) (Ne.symm hvw),
      Equiv.swap_inv] at this
    exact this
  unfold Twin at *
  rw [hconj, mul_smul, mul_smul, h1, h2, h1]

theorem twin_smul (π : Equiv.Perm (Fin n)) (a : Wt n) (u v : Fin n) :
    Twin (π • a) (π u) (π v) ↔ Twin a u v := by
  unfold Twin
  rw [Equiv.swap_apply_apply, mul_smul, mul_smul, inv_smul_smul]
  exact smul_left_cancel_iff π

/-- Non-twins have a witness: some `w ∉ {x, y}` with `a{x,w} ≠ a{y,w}`. -/
theorem exists_witness (a : Wt n) {x y : Fin n} (h : ¬ Twin a x y) :
    ∃ w, w ≠ x ∧ w ≠ y ∧ abar a s(x, w) ≠ abar a s(y, w) := by
  by_contra hcon
  push Not at hcon
  apply h
  unfold Twin
  apply wt_eq_of_abar
  intro z
  rw [abar_smul, Equiv.swap_inv]
  induction z using Sym2.ind with
  | h p q =>
    rw [Sym2.map_mk]
    have key : ∀ p q : Fin n, p ≠ x → p ≠ y →
        abar a s(p, Equiv.swap x y q) = abar a s(p, q) := by
      intro p q hpx hpy
      by_cases hqx : q = x
      · subst hqx
        rw [Equiv.swap_apply_left, abar_comm, ← hcon p hpx hpy, abar_comm]
      by_cases hqy : q = y
      · subst hqy
        rw [Equiv.swap_apply_right, abar_comm, hcon p hpx hpy, abar_comm]
      rw [Equiv.swap_apply_of_ne_of_ne hqx hqy]
    by_cases hpx : p = x
    · subst hpx
      rw [Equiv.swap_apply_left]
      by_cases hqx : q = p
      · subst hqx; rw [Equiv.swap_apply_left, abar_diag, abar_diag]
      by_cases hqy : q = y
      · subst hqy; rw [Equiv.swap_apply_right, abar_comm]
      rw [Equiv.swap_apply_of_ne_of_ne hqx hqy]
      exact (hcon q hqx hqy).symm
    by_cases hpy : p = y
    · subst hpy
      rw [Equiv.swap_apply_right]
      by_cases hqy : q = p
      · subst hqy; rw [Equiv.swap_apply_right, abar_diag, abar_diag]
      by_cases hqx : q = x
      · subst hqx; rw [Equiv.swap_apply_left, abar_comm]
      rw [Equiv.swap_apply_of_ne_of_ne hqx hqy]
      exact hcon q hqx hqy
    rw [Equiv.swap_apply_of_ne_of_ne hpx hpy, key p q hpx hpy]

/-- `X` is pairwise non-twin for `a`. -/
def NonTwinSet (a : Wt n) (X : Finset (Fin n)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Twin a x y → x = y

/-! ## (i): many non-twins give a large orbit -/

/-- The Caro–Wei step: a relation in which every `i` points to at most one `j` (and never to
itself) has an independent subset of any `J` with at least a third of `J`'s elements. -/
theorem exists_indep {ι : Type*} [DecidableEq ι] (D : ι → ι → Prop)
    (hirr : ∀ i, ¬ D i i) (hfun : ∀ i j j', D i j → D i j' → j = j') :
    ∀ J : Finset ι, ∃ I ⊆ J, J.card ≤ 3 * I.card ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ D i j := by
  suffices h : ∀ k, ∀ J : Finset ι, J.card = k →
      ∃ I ⊆ J, J.card ≤ 3 * I.card ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ D i j from
    fun J => h _ J rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro J hJ
  rcases J.eq_empty_or_nonempty with hJe | hJne
  · exact ⟨∅, by simp, by simp [hJe], by simp⟩
  have hout : ∀ i, (J.filter fun j => D i j).card ≤ 1 := by
    intro i
    rw [card_le_one]
    intro j hj j' hj'
    exact hfun i j j' (mem_filter.mp hj).2 (mem_filter.mp hj').2
  -- a vertex of in-degree at most one inside `J`
  obtain ⟨i, hiJ, hin⟩ : ∃ i ∈ J, (J.filter fun j => D j i).card ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ i ∈ J, (J.filter fun j => D j i).card =
        ∑ j ∈ J, (J.filter fun i => D j i).card := by
      simp only [card_filter]
      exact Finset.sum_comm
    have h2 : ∑ j ∈ J, (J.filter fun i => D j i).card ≤ J.card := by
      calc ∑ j ∈ J, (J.filter fun i => D j i).card ≤ ∑ _j ∈ J, 1 :=
            Finset.sum_le_sum (fun j _ => hout j)
        _ = J.card := by simp
    have h3 : 2 * J.card ≤ ∑ i ∈ J, (J.filter fun j => D j i).card := by
      calc 2 * J.card = ∑ _i ∈ J, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun i hi => hcon i hi)
    have := hJne.card_pos
    omega
  set J' := J.filter fun j => j ≠ i ∧ ¬ D i j ∧ ¬ D j i with hJ'
  have hJ'card : J.card ≤ J'.card + 3 := by
    have hsplit := card_filter_add_card_filter_not (s := J)
      (fun j => j ≠ i ∧ ¬ D i j ∧ ¬ D j i)
    rw [← hJ'] at hsplit
    have hsub : (J.filter fun j => ¬ (j ≠ i ∧ ¬ D i j ∧ ¬ D j i)) ⊆
        ({i} ∪ J.filter (fun j => D i j)) ∪ J.filter (fun j => D j i) := by
      intro j hj
      rw [mem_filter] at hj
      simp only [mem_union, mem_singleton, mem_filter]
      by_cases h1 : j = i
      · exact Or.inl (Or.inl h1)
      by_cases h2 : D i j
      · exact Or.inl (Or.inr ⟨hj.1, h2⟩)
      by_cases h3 : D j i
      · exact Or.inr ⟨hj.1, h3⟩
      exact absurd ⟨h1, h2, h3⟩ hj.2
    have := card_le_card hsub
    have hu := card_union_le ({i} ∪ J.filter (fun j => D i j)) (J.filter (fun j => D j i))
    have hu2 := card_union_le {i} (J.filter (fun j => D i j))
    have := hout i
    simp only [card_singleton] at hu2
    omega
  have hiJ' : i ∉ J' := by simp [hJ']
  have hlt : J'.card < k := by
    rw [← hJ]
    exact card_lt_card ⟨filter_subset _ _, fun h => hiJ' (h hiJ)⟩
  obtain ⟨I', hI'J', hI'card, hI'ind⟩ := ih J'.card hlt J' rfl
  have hiI' : i ∉ I' := fun h => hiJ' (hI'J' h)
  refine ⟨insert i I', ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hiJ
    · exact (mem_filter.mp (hI'J' hx)).1
  · rw [card_insert_of_notMem hiI']
    omega
  · intro x hx y hy
    have hJ'mem : ∀ z ∈ I', z ≠ i ∧ ¬ D i z ∧ ¬ D z i := fun z hz => (mem_filter.mp (hI'J' hz)).2
    rcases mem_insert.mp hx with hx' | hx' <;> rcases mem_insert.mp hy with hy' | hy'
    · rw [hx', hy']; exact hirr _
    · rw [hx']; exact (hJ'mem y hy').2.1
    · rw [hy']; exact (hJ'mem x hx').2.2
    · exact hI'ind x hx' y hy'

/-- The product of the transpositions `(u_i v_i)`, `i ∈ R`, for disjoint pairs. -/
theorem exists_tau {m : ℕ} (u v : Fin m → Fin n) (hu : Function.Injective u)
    (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j) (R : Finset (Fin m)) :
    ∃ τ : Equiv.Perm (Fin n), (∀ i ∈ R, τ (u i) = v i ∧ τ (v i) = u i) ∧
      ∀ x, (∀ i ∈ R, x ≠ u i ∧ x ≠ v i) → τ x = x := by
  induction R using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun x _ => rfl⟩
  | insert j R hj ih =>
    obtain ⟨τ, h1, h2⟩ := ih
    have hjR : ∀ i ∈ R, i ≠ j := fun i hi h => hj (h ▸ hi)
    refine ⟨Equiv.swap (u j) (v j) * τ, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · have hu' : τ (u i) = u i := h2 _ (fun i' hi' =>
          ⟨fun h => hjR i' hi' (hu h).symm, huv i i'⟩)
        have hv' : τ (v i) = v i := h2 _ (fun i' hi' =>
          ⟨fun h => huv i' i h.symm, fun h => hjR i' hi' (hv h).symm⟩)
        simp only [Equiv.Perm.mul_apply, hu', hv', Equiv.swap_apply_left, Equiv.swap_apply_right,
          and_self]
      · obtain ⟨ha, hb⟩ := h1 i hi
        have hij := hjR i hi
        simp only [Equiv.Perm.mul_apply, ha, hb]
        exact ⟨Equiv.swap_apply_of_ne_of_ne (fun h => huv j i h.symm)
            (fun h => hij (hv h)),
          Equiv.swap_apply_of_ne_of_ne (fun h => hij (hu h)) (huv i j)⟩
    · intro x hx
      have hxR : ∀ i ∈ R, x ≠ u i ∧ x ≠ v i := fun i hi => hx i (mem_insert_of_mem hi)
      obtain ⟨hxu, hxv⟩ := hx j (mem_insert_self j R)
      rw [Equiv.Perm.mul_apply, h2 x hxR, Equiv.swap_apply_of_ne_of_ne hxu hxv]

/-- Step 3.3.2–3.3.3: disjoint non-twin pairs with witnesses outside every pair give
`2^m` distinct elements of the orbit. -/
theorem two_pow_le_card_orbF_of_pairs (a : Wt n) {m : ℕ} (u v w : Fin m → Fin n)
    (hu : Function.Injective u) (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j)
    (hw : ∀ i j, w i ≠ u j ∧ w i ≠ v j)
    (hdist : ∀ i, abar a s(u i, w i) ≠ abar a s(v i, w i)) :
    2 ^ m ≤ (orbF a).card := by
  choose τ hτ1 hτ2 using exists_tau u v hu hv huv
  have hwfix : ∀ R i, τ R (w i) = w i := fun R i => hτ2 R (w i) (fun j _ => hw i j)
  have hval_in : ∀ R, ∀ i ∈ R, abar (τ R • a) s(u i, w i) = abar a s(v i, w i) := by
    intro R i hi
    rw [abar_smul, Sym2.map_mk]
    have h1 : (τ R)⁻¹ (u i) = v i := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact ((hτ1 R i hi).2).symm
    have h2 : (τ R)⁻¹ (w i) = w i := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact (hwfix R i).symm
    rw [h1, h2]
  have hval_out : ∀ R, ∀ i ∉ R, abar (τ R • a) s(u i, w i) = abar a s(u i, w i) := by
    intro R i hi
    rw [abar_smul, Sym2.map_mk]
    have hfix : τ R (u i) = u i := hτ2 R (u i) (fun j hj =>
      ⟨fun h => hi (hu h ▸ hj), huv i j⟩)
    have h1 : (τ R)⁻¹ (u i) = u i := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact hfix.symm
    have h2 : (τ R)⁻¹ (w i) = w i := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact (hwfix R i).symm
    rw [h1, h2]
  have hne : ∀ R Q : Finset (Fin m), ∀ i ∈ R, i ∉ Q → τ R • a ≠ τ Q • a := by
    intro R Q i hiR hiQ heq
    have := hval_in R i hiR
    rw [heq, hval_out Q i hiQ] at this
    exact hdist i this
  have hinj : Set.InjOn (fun R => τ R • a) (univ : Finset (Finset (Fin m))) := by
    intro R _ Q _ hRQ
    by_contra hne'
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ R ↔ i ∈ Q) := by
      by_contra h
      push Not at h
      exact hne' (Finset.ext h)
    by_cases hiR : i ∈ R
    · exact hne R Q i hiR (fun h => hi ⟨fun _ => h, fun _ => hiR⟩) hRQ
    · have hiQ : i ∈ Q := by by_contra h; exact hi ⟨fun h' => absurd h' hiR, fun h' => absurd h' h⟩
      exact hne Q R i hiQ hiR hRQ.symm
  calc 2 ^ m = (univ : Finset (Finset (Fin m))).card := by simp
    _ ≤ (orbF a).card := card_le_card_of_injOn _ (fun R _ => mem_orbF.mpr ⟨τ R, rfl⟩) hinj

/-- **Lemma 3(i).** A pairwise-non-twin set `X` gives `|Orb(a)| ≥ 2^I` for some `I` with
`⌊|X|/2⌋ ≤ 3I`; in particular `|Orb(a)| ≥ 2^{⌈⌊|X|/2⌋/3⌉}` (`lemma3_i`). -/
theorem lemma3_i_core (a : Wt n) (X : Finset (Fin n)) (hX : NonTwinSet a X) :
    ∃ I : ℕ, X.card / 2 ≤ 3 * I ∧ 2 ^ I ≤ (orbF a).card := by
  set m := X.card / 2 with hm
  have h2m : 2 * m ≤ X.card := by omega
  -- an embedding of `Fin (2m)` into `X`
  let e : Fin (2 * m) ↪ Fin n :=
    (Fin.castLEEmb h2m).trans (X.orderEmbOfFin rfl).toEmbedding
  have heX : ∀ k, e k ∈ X := fun k => Finset.orderEmbOfFin_mem X rfl _
  let u : Fin m → Fin n := fun i => e ⟨2 * i.1, by omega⟩
  let v : Fin m → Fin n := fun i => e ⟨2 * i.1 + 1, by omega⟩
  have hu : Function.Injective u := by
    intro i j h
    have := e.injective h
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)
  have hv : Function.Injective v := by
    intro i j h
    have := e.injective h
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)
  have huv : ∀ i j, u i ≠ v j := by
    intro i j h
    have := e.injective h
    simp only [Fin.mk.injEq] at this
    omega
  have hnt : ∀ i, ¬ Twin a (u i) (v i) := fun i h => huv i i (hX _ (heX _) _ (heX _) h)
  choose w hwu hwv hwd using fun i => exists_witness a (hnt i)
  let D : Fin m → Fin m → Prop := fun i j => w i = u j ∨ w i = v j
  have hirr : ∀ i, ¬ D i i := fun i h => h.elim (hwu i) (hwv i)
  have hfun : ∀ i j j', D i j → D i j' → j = j' := by
    intro i j j' h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact hu (h.symm.trans h')
    · exact absurd (h.symm.trans h') (huv j j')
    · exact absurd (h'.symm.trans h) (huv j' j)
    · exact hv (h.symm.trans h')
  obtain ⟨I, -, hIcard, hIind⟩ := exists_indep D hirr hfun univ
  -- restrict to `I`
  let k := I.card
  let f : Fin k ↪ Fin m := (I.orderEmbOfFin rfl).toEmbedding
  have hfI : ∀ t, f t ∈ I := fun t => Finset.orderEmbOfFin_mem I rfl _
  refine ⟨k, ?_, ?_⟩
  · simpa using hIcard
  · apply two_pow_le_card_orbF_of_pairs a (u ∘ f) (v ∘ f) (w ∘ f)
      (hu.comp f.injective) (hv.comp f.injective) (fun i j => huv _ _)
    · intro i j
      have := hIind (f i) (hfI i) (f j) (hfI j)
      simp only [D, not_or] at this
      exact this
    · intro i
      exact hwd (f i)

theorem lemma3_i (a : Wt n) (X : Finset (Fin n)) (hX : NonTwinSet a X) :
    2 ^ ((X.card / 2 + 2) / 3) ≤ (orbF a).card := by
  obtain ⟨I, hI, hle⟩ := lemma3_i_core a X hX
  exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hle

/-! ## Twin classes, twin-closed sets, supports -/

/-- `U` is a union of twin classes of `a`. -/
def TwinClosed (a : Wt n) (U : Finset (Fin n)) : Prop := ∀ u ∈ U, ∀ v, Twin a u v → v ∈ U

theorem twinClosed_map {a : Wt n} {U : Finset (Fin n)} (hU : TwinClosed a U)
    (π : Equiv.Perm (Fin n)) : TwinClosed (π • a) (U.map (π : Fin n ≃ Fin n).toEmbedding) := by
  intro x hx y hxy
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
  have hy : y = π (π⁻¹ y) := by simp
  rw [hy] at hxy ⊢
  have : Twin a u (π⁻¹ y) := (twin_smul π a u (π⁻¹ y)).mp (by simpa using hxy)
  exact mem_map_of_mem _ (hU u hu _ this)

/-- A pairwise-non-twin set of class representatives (the least element of each class). -/
theorem exists_reps (a : Wt n) :
    ∃ R : Finset (Fin n), NonTwinSet a R ∧ ∀ v, ∃ r ∈ R, Twin a v r := by
  refine ⟨univ.filter fun v => ∀ u, Twin a v u → v ≤ u, ?_, ?_⟩
  · intro x hx y hy hxy
    exact le_antisymm ((mem_filter.mp hx).2 y hxy) ((mem_filter.mp hy).2 x (twin_symm hxy))
  · intro v
    have hne : (univ.filter (Twin a v)).Nonempty := ⟨v, by simp [twin_refl]⟩
    set r := (univ.filter (Twin a v)).min' hne
    have hr : Twin a v r := (mem_filter.mp (min'_mem _ hne)).2
    refine ⟨r, mem_filter.mpr ⟨mem_univ _, fun u hu => ?_⟩, hr⟩
    exact min'_le _ _ (mem_filter.mpr ⟨mem_univ _, twin_trans hr hu⟩)

theorem card_twinClosed_le (b : Wt n) (K : ℕ)
    (hK : ∀ X : Finset (Fin n), NonTwinSet b X → X.card ≤ K) :
    (univ.filter (TwinClosed b)).card ≤ 2 ^ K := by
  obtain ⟨R, hR, hcov⟩ := exists_reps b
  calc (univ.filter (TwinClosed b)).card ≤ R.powerset.card := by
        refine card_le_card_of_injOn (fun U => U ∩ R) (fun U _ => ?_) ?_
        · simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_inter]
          exact Set.inter_subset_right
        · intro U hU U' hU' h
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hU hU'
          ext v
          obtain ⟨r, hrR, hvr⟩ := hcov v
          have key : ∀ W : Finset (Fin n), TwinClosed b W → (v ∈ W ↔ r ∈ W ∩ R) := by
            intro W hW
            rw [mem_inter]
            exact ⟨fun hv => ⟨hW v hv r hvr, hrR⟩, fun hr => hW r hr.1 v (twin_symm hvr)⟩
          rw [key U hU, key U' hU']
          exact ⟨fun h' => (show U ∩ R = U' ∩ R from h) ▸ h',
            fun h' => (show U ∩ R = U' ∩ R from h).symm ▸ h'⟩
    _ = 2 ^ R.card := card_powerset R
    _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (hK R hR)

/-- `S_n` is transitive on vertex sets of each size. -/
theorem exists_perm_map (U X : Finset (Fin n)) (h : U.card = X.card) :
    ∃ π : Equiv.Perm (Fin n), U.map (π : Fin n ≃ Fin n).toEmbedding = X := by
  obtain ⟨σ, hσ⟩ := exists_perm_extend (U.orderEmbOfFin rfl).toEmbedding
    (X.orderEmbOfFin h.symm).toEmbedding
  refine ⟨σ, ?_⟩
  apply coe_injective
  rw [coe_map, ← range_orderEmbOfFin U rfl, ← range_orderEmbOfFin X h.symm, ← Set.range_comp]
  congr 1
  funext i
  exact hσ i

/-- **(ii′).** For every twin-closed `U`, `C(n,|U|) ≤ |Orb(a)| · 2^K`. -/
theorem choose_le_card_orbF_mul (a : Wt n) (K : ℕ)
    (hK : ∀ b ∈ orbF a, ∀ X : Finset (Fin n), NonTwinSet b X → X.card ≤ K)
    (U : Finset (Fin n)) (hU : TwinClosed a U) :
    n.choose U.card ≤ (orbF a).card * 2 ^ K := by
  have hsub : powersetCard U.card (univ : Finset (Fin n)) ⊆
      (orbF a).biUnion fun b => univ.filter (TwinClosed b) := by
    intro X hX
    rw [mem_powersetCard] at hX
    obtain ⟨π, hπ⟩ := exists_perm_map U X hX.2.symm
    rw [mem_biUnion]
    refine ⟨π • a, mem_orbF.mpr ⟨π, rfl⟩, ?_⟩
    rw [mem_filter, ← hπ]
    exact ⟨mem_univ _, twinClosed_map hU π⟩
  calc n.choose U.card = (powersetCard U.card (univ : Finset (Fin n))).card := by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ b ∈ orbF a, (univ.filter (TwinClosed b)).card := card_biUnion_le
    _ ≤ ∑ _b ∈ orbF a, 2 ^ K :=
        Finset.sum_le_sum (fun b hb => card_twinClosed_le b K (hK b hb))
    _ = (orbF a).card * 2 ^ K := by simp

/-- Step 3.5: the complement of a twin class is a support. -/
theorem isSupport_compl_class (a : Wt n) (c : Fin n) :
    IsSupport a (univ.filter fun v => ¬ Twin a c v) := by
  intro π hπ
  have hfix : ∀ x, ¬ Twin a c x → π x = x := fun x hx => hπ x (by simp [hx])
  have h₁ : ∀ x, Twin a c (π x) ↔ Twin a c x := by
    intro x
    by_cases hx : Twin a c x
    · refine ⟨fun _ => hx, fun _ => ?_⟩
      by_contra hn
      have h1 : π x = x := π.injective (hfix (π x) hn)
      rw [h1] at hn
      exact hn hx
    · rw [hfix x hx]
  have h₂ : ∀ x, π x ≠ x → Twin a c x := fun x hx => by
    by_contra hn; exact hx (hfix x hn)
  rw [← Equiv.Perm.ofSubtype_subtypePerm h₁ h₂]
  generalize π.subtypePerm h₁ = σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [map_one, one_smul]
  | swap_mul f x y _ ih =>
    rw [map_mul, Equiv.Perm.ofSubtype_swap_eq, mul_smul, ih]
    exact twin_trans (twin_symm x.2) y.2

/-! ## Binomial bounds -/

theorem two_pow_le_centralBinom (q : ℕ) : 2 ^ q ≤ q.centralBinom := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := Nat.succ_mul_centralBinom_succ q
    have : (q + 1) * (2 * q.centralBinom) ≤ (q + 1) * (q + 1).centralBinom := by
      rw [h]; nlinarith [Nat.zero_le q.centralBinom]
    have := Nat.le_of_mul_le_mul_left this (Nat.succ_pos q)
    rw [pow_succ]; omega

theorem two_pow_le_choose_of_le_half {q : ℕ} (h : 2 * q ≤ n) : 2 ^ q ≤ n.choose q := by
  calc 2 ^ q ≤ q.centralBinom := two_pow_le_centralBinom q
    _ = (2 * q).choose q := Nat.centralBinom_eq_two_mul_choose q
    _ ≤ n.choose q := Nat.choose_le_choose q h

theorem two_pow_le_choose_mid {L t : ℕ} (h1 : L ≤ t) (h2 : t + L ≤ n) :
    2 ^ L ≤ n.choose t := by
  by_cases ht : 2 * t ≤ n
  · exact le_trans (Nat.pow_le_pow_right (by norm_num) h1) (two_pow_le_choose_of_le_half ht)
  · rw [← Nat.choose_symm (by omega : t ≤ n)]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      (two_pow_le_choose_of_le_half (by omega : 2 * (n - t) ≤ n))

/-! ## The combination used for the `2^r` gate bound -/

/-- If `|Orb(a)| < 2^r`, then `a` has a support of size `< 14 r`. -/
theorem small_orbit_support (a : Wt n) (r : ℕ) (hr : (orbF a).card < 2 ^ r) :
    ∃ S : Finset (Fin n), IsSupport a S ∧ S.card < 14 * r := by
  -- every element of the orbit has all pairwise-non-twin sets of size `≤ 6r`
  have hK : ∀ b ∈ orbF a, ∀ X : Finset (Fin n), NonTwinSet b X → X.card ≤ 6 * r := by
    intro b hb X hX
    obtain ⟨I, hI, hle⟩ := lemma3_i_core b X hX
    rw [orbF_of_mem hb] at hle
    have : I < r := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt hle hr)
    omega
  have hr1 : 1 ≤ r := by
    by_contra h
    have : r = 0 := by omega
    subst this
    have := card_pos.mpr ⟨a, self_mem_orbF a⟩
    rw [pow_zero] at hr; omega
  by_cases hsmall : n < 14 * r
  · refine ⟨univ, fun π hπ => ?_, by simpa using hsmall⟩
    have : π = 1 := Equiv.ext fun v => hπ v (mem_univ v)
    rw [this, one_smul]
  push Not at hsmall
  set L := 7 * r with hL
  set 𝒰 := (univ : Finset (Finset (Fin n))).filter fun U => TwinClosed a U ∧ U.card < L
  have h𝒰 : 𝒰.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, fun u hu => absurd hu (Finset.notMem_empty u),
    by rw [card_empty, hL]; omega⟩⟩
  obtain ⟨U, hU𝒰, hUmax⟩ := exists_max_image 𝒰 Finset.card h𝒰
  obtain ⟨hUc, hUL⟩ := (mem_filter.mp hU𝒰).2
  obtain ⟨c, hc⟩ : ∃ c, c ∉ U := by
    by_contra h
    push Not at h
    have : U = univ := eq_univ_of_forall h
    rw [this, card_univ, Fintype.card_fin] at hUL
    omega
  set D := univ.filter (Twin a c) with hD
  have hU'c : TwinClosed a (U ∪ D) := by
    intro x hx y hxy
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ (hUc x hx y hxy)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, twin_trans (mem_filter.mp hx).2 hxy⟩)
  have hlt : U.card < (U ∪ D).card := by
    apply card_lt_card
    refine ⟨subset_union_left, fun h => hc (h ?_)⟩
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, twin_refl a c⟩)
  have hU'L : L ≤ (U ∪ D).card := by
    by_contra h
    push Not at h
    have := hUmax (U ∪ D) (mem_filter.mpr ⟨mem_univ _, hU'c, h⟩)
    omega
  have hbig : n < (U ∪ D).card + L := by
    by_contra h
    push Not at h
    have h1 := two_pow_le_choose_mid hU'L h
    have h2 := choose_le_card_orbF_mul a (6 * r) hK (U ∪ D) hU'c
    have h3 : (orbF a).card * 2 ^ (6 * r) < 2 ^ r * 2 ^ (6 * r) :=
      Nat.mul_lt_mul_of_pos_right hr (by positivity)
    rw [← pow_add] at h3
    have : r + 6 * r = L := by omega
    rw [this] at h3
    omega
  have hUD := card_union_le U D
  refine ⟨univ.filter fun v => ¬ Twin a c v, isSupport_compl_class a c, ?_⟩
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (Twin a c)
  rw [card_univ, Fintype.card_fin, ← hD] at hsplit
  omega

end SymmetricThresholdCircuits
