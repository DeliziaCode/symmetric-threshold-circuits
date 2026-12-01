import SymmetricThresholdCircuits.Basic

/-!
# Support of a gate and the gate sums on the hard family
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n : ℕ}

/-! ### Basic invariances -/

theorem mem_edgeSet_smul (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (e : Edge n) :
    e.1 ∈ (π • G).edgeSet ↔ (π⁻¹ • e).1 ∈ G.edgeSet := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | h u v => exact Iff.rfl

theorem ecount_smul (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    ecount (π • G) = ecount G := by
  classical
  unfold ecount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    ((MulAction.toPerm π⁻¹ : Equiv.Perm (Edge n)).subtypeEquiv
      (fun e => mem_edgeSet_smul π G e))

theorem deg_smul (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg (π • G) v = deg G (π⁻¹ v) := by
  classical
  unfold deg
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((π⁻¹ : Equiv.Perm (Fin n)).subtypeEquiv (fun u => Iff.rfl))

/-! ### Sums over edges as sums over ordered pairs -/

/-- `a` extended by `0` to the diagonal of `Sym2`. -/
noncomputable def abar (a : Wt n) (z : Sym2 (Fin n)) : ℝ := by
  classical exact if h : z.IsDiag then 0 else a ⟨z, h⟩

/-- Adjacency as a real `0/1` value. -/
noncomputable def adjR (G : SimpleGraph (Fin n)) (u v : Fin n) : ℝ := by
  classical exact if G.Adj u v then 1 else 0

theorem adjR_comm (G : SimpleGraph (Fin n)) (u v : Fin n) : adjR G u v = adjR G v u := by
  unfold adjR
  by_cases h : G.Adj u v
  · have h' := h.symm
    simp [h, h']
  · have h' : ¬ G.Adj v u := fun h' => h h'.symm
    simp [h, h']

theorem adjR_self (G : SimpleGraph (Fin n)) (u : Fin n) : adjR G u u = 0 := by
  unfold adjR; simp

theorem pair_sum (F : Sym2 (Fin n) → ℝ) (hF : ∀ z, z.IsDiag → F z = 0) :
    ∑ u, ∑ v, F s(u, v) = 2 * ∑ e : Edge n, F e.1 := by
  classical
  rw [← Fintype.sum_prod_type' (fun u v => F s(u, v))]
  rw [← Finset.sum_fiberwise' univ (fun p : Fin n × Fin n => s(p.1, p.2)) F]
  have h2 : ∀ z : Sym2 (Fin n), (∑ p ∈ (univ : Finset (Fin n × Fin n)) with s(p.1, p.2) = z, F z) = 2 * F z := by
    intro z
    rw [sum_const, nsmul_eq_mul]
    by_cases hz : z.IsDiag
    · rw [hF z hz]; simp
    · congr 1
      induction z using Sym2.ind with
      | h a b =>
        have hab : a ≠ b := fun h => hz (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have : (univ.filter fun p : Fin n × Fin n => s(p.1, p.2) = s(a, b)) =
            {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
          exact Sym2.eq_iff
        rw [this, card_pair_eq_two_iff.mpr (by simp [hab])]
        norm_num
  rw [sum_congr rfl (fun z _ => h2 z), ← mul_sum]
  congr 1
  rw [← Finset.sum_filter_of_ne (p := fun z : Sym2 (Fin n) => ¬ z.IsDiag)
    (fun z _ hz h => hz (hF z h))]
  exact Finset.sum_subtype _ (by simp) _

theorem dot_pairs (a : Wt n) (G : SimpleGraph (Fin n)) :
    2 * dot a G = ∑ u, ∑ v, abar a s(u, v) * adjR G u v := by
  classical
  let F : Sym2 (Fin n) → ℝ := fun z => abar a z * (if z ∈ G.edgeSet then 1 else 0)
  have hF : ∀ z, z.IsDiag → F z = 0 := by
    intro z hz; simp [F, abar, hz]
  have := pair_sum F hF
  have e1 : ∀ u v, F s(u, v) = abar a s(u, v) * adjR G u v := by
    intro u v; simp [F, adjR]
  have e2 : ∀ e : Edge n, F e.1 = a e * ind G e := by
    intro e; simp [F, abar, ind, e.2]
  simp only [e1, e2] at this
  rw [this]; rfl

theorem ecount_pairs (G : SimpleGraph (Fin n)) :
    2 * (ecount G : ℝ) = ∑ u, ∑ v, adjR G u v := by
  classical
  let F : Sym2 (Fin n) → ℝ := fun z => if z ∈ G.edgeSet then 1 else 0
  have hF : ∀ z, z.IsDiag → F z = 0 := by
    intro z hz
    simp only [F, ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun h => G.not_isDiag_of_mem_edgeSet h hz
  have := pair_sum F hF
  have e1 : ∀ u v, F s(u, v) = adjR G u v := by
    intro u v; simp [F, adjR]
  simp only [e1] at this
  rw [this]
  congr 1
  unfold ecount
  rw [card_filter]
  push_cast
  rfl

theorem deg_sum (G : SimpleGraph (Fin n)) (u : Fin n) : (deg G u : ℝ) = ∑ v, adjR G u v := by
  classical
  unfold deg adjR
  rw [card_filter]
  push_cast
  rfl

/-! ### Constancy of a supported weight vector on the `Sym(V∖S)`-orbits -/

theorem abar_map (a : Wt n) (π : Equiv.Perm (Fin n)) (ha : π • a = a) (z : Sym2 (Fin n)) :
    abar a (z.map ⇑π⁻¹) = abar a z := by
  classical
  unfold abar
  by_cases hz : z.IsDiag
  · have : (z.map ⇑π⁻¹).IsDiag := (Sym2.isDiag_map (π⁻¹).injective).mpr hz
    rw [dif_pos this, dif_pos hz]
  · have : ¬ (z.map ⇑π⁻¹).IsDiag := fun h => hz ((Sym2.isDiag_map (π⁻¹).injective).mp h)
    rw [dif_neg hz, dif_neg this]
    conv_rhs => rw [← ha]
    rfl

theorem abar_swap {a : Wt n} {S : Finset (Fin n)} (hS : IsSupport a S) {x y y' : Fin n}
    (hy : y ∉ S) (hy' : y' ∉ S) (hxy : x ≠ y) (hxy' : x ≠ y') :
    abar a s(x, y) = abar a s(x, y') := by
  have hπ : ∀ v ∈ S, Equiv.swap y y' v = v := fun v hv =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hy (h ▸ hv)) (fun h => hy' (h ▸ hv))
  have ha := hS _ hπ
  rw [← abar_map a _ ha s(x, y), Sym2.map_mk, Equiv.swap_inv, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hxy hxy']

theorem abar_comm (a : Wt n) (u v : Fin n) : abar a s(u, v) = abar a s(v, u) := by
  rw [Sym2.eq_swap]

theorem exists_beta {a : Wt n} {S : Finset (Fin n)} (hS : IsSupport a S) :
    ∃ β : Fin n → ℝ, ∀ u ∈ S, ∀ v ∉ S, abar a s(u, v) = β u := by
  classical
  by_cases h : ∃ v₀, v₀ ∉ S
  · obtain ⟨v₀, hv₀⟩ := h
    refine ⟨fun u => abar a s(u, v₀), fun u hu v hv => ?_⟩
    exact abar_swap hS hv hv₀ (fun h => hv (h ▸ hu)) (fun h => hv₀ (h ▸ hu))
  · push Not at h
    exact ⟨fun _ => 0, fun u _ v hv => absurd (h v) hv⟩

theorem exists_gamma {a : Wt n} {S : Finset (Fin n)} (hS : IsSupport a S) :
    ∃ γ : ℝ, ∀ u ∉ S, ∀ v ∉ S, u ≠ v → abar a s(u, v) = γ := by
  classical
  by_cases h : ∃ u₀ v₀, u₀ ∉ S ∧ v₀ ∉ S ∧ u₀ ≠ v₀
  · obtain ⟨u₀, v₀, hu₀, hv₀, huv₀⟩ := h
    refine ⟨abar a s(u₀, v₀), fun u hu v hv huv => ?_⟩
    by_cases h' : u₀ = v
    · subst h'
      rw [abar_comm, abar_swap hS hu hv₀ (Ne.symm huv) huv₀]
    · rw [abar_comm, abar_swap hS hu hu₀ (Ne.symm huv) (Ne.symm h'), abar_comm,
        abar_swap hS hv hv₀ h' huv₀]
  · push Not at h
    exact ⟨0, fun u hu v hv huv => absurd (h u v hu hv) huv⟩

/-! ### Splitting a double sum along `S` -/

theorem split4 (S : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :
    ∑ u, ∑ v, f u v = ∑ u ∈ S, ∑ v ∈ S, f u v + ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v +
      ∑ u ∈ Sᶜ, ∑ v ∈ S, f u v + ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, f u v := by
  classical
  have h1 : ∀ u, ∑ v, f u v = ∑ v ∈ S, f u v + ∑ v ∈ Sᶜ, f u v :=
    fun u => (sum_add_sum_compl S _).symm
  rw [← sum_add_sum_compl S (fun u => ∑ v, f u v)]
  simp only [h1, sum_add_distrib]
  ring

theorem swap_sum (S : Finset (Fin n)) (f : Fin n → Fin n → ℝ) (hf : ∀ u v, f u v = f v u) :
    ∑ u ∈ Sᶜ, ∑ v ∈ S, f u v = ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v := by
  rw [sum_comm]
  exact sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => hf v u))

/-- Lemma 2, consequence form. -/
theorem lemma2 (a : Wt n) (S : Finset (Fin n)) (hS : IsSupport a S)
    (G G' : SimpleGraph (Fin n)) (hm : ecount G = ecount G')
    (hS2 : ∀ u ∈ S, ∀ v ∈ S, (G.Adj u v ↔ G'.Adj u v))
    (hd : ∀ v ∈ S, deg G v = deg G' v) :
    dot a G = dot a G' := by
  classical
  obtain ⟨β, hβ⟩ := exists_beta hS
  obtain ⟨γ, hγ⟩ := exists_gamma hS
  -- the decomposition, for any graph
  have decomp : ∀ H : SimpleGraph (Fin n), 2 * dot a H =
      ∑ u ∈ S, ∑ v ∈ S, abar a s(u, v) * adjR H u v +
        2 * ∑ u ∈ S, β u * ∑ v ∈ Sᶜ, adjR H u v +
        γ * ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, adjR H u v := by
    intro H
    rw [dot_pairs, split4 S, swap_sum S _ (fun u v => by rw [abar_comm, adjR_comm])]
    have hc : ∑ u ∈ S, ∑ v ∈ Sᶜ, abar a s(u, v) * adjR H u v =
        ∑ u ∈ S, β u * ∑ v ∈ Sᶜ, adjR H u v := by
      refine sum_congr rfl (fun u hu => ?_)
      rw [mul_sum]
      exact sum_congr rfl (fun v hv => by rw [hβ u hu v (mem_compl.mp hv)])
    have ho : ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, abar a s(u, v) * adjR H u v =
        γ * ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, adjR H u v := by
      rw [mul_sum]
      refine sum_congr rfl (fun u hu => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun v hv => ?_)
      by_cases huv : u = v
      · subst huv; rw [adjR_self]; ring
      · rw [hγ u (mem_compl.mp hu) v (mem_compl.mp hv) huv]
    rw [hc, ho]; ring
  -- the pieces agree for `G` and `G'`
  have hA : ∀ u ∈ S, ∀ v ∈ S, adjR G u v = adjR G' u v := by
    intro u hu v hv; unfold adjR; simp only [hS2 u hu v hv]
  have hP1 : ∑ u ∈ S, ∑ v ∈ S, abar a s(u, v) * adjR G u v =
      ∑ u ∈ S, ∑ v ∈ S, abar a s(u, v) * adjR G' u v :=
    sum_congr rfl (fun u hu => sum_congr rfl (fun v hv => by rw [hA u hu v hv]))
  have hcross : ∀ u ∈ S, ∑ v ∈ Sᶜ, adjR G u v = ∑ v ∈ Sᶜ, adjR G' u v := by
    intro u hu
    have h1 := deg_sum G u
    have h2 := deg_sum G' u
    rw [← sum_add_sum_compl S] at h1 h2
    have h3 : ∑ v ∈ S, adjR G u v = ∑ v ∈ S, adjR G' u v :=
      sum_congr rfl (fun v hv => hA u hu v hv)
    have h4 : (deg G u : ℝ) = deg G' u := by exact_mod_cast hd u hu
    linarith
  have hQ : ∑ u ∈ S, β u * ∑ v ∈ Sᶜ, adjR G u v = ∑ u ∈ S, β u * ∑ v ∈ Sᶜ, adjR G' u v :=
    sum_congr rfl (fun u hu => by rw [hcross u hu])
  have hR : ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, adjR G u v = ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, adjR G' u v := by
    have e1 := ecount_pairs G
    have e2 := ecount_pairs G'
    rw [split4 S, swap_sum S _ (adjR_comm G)] at e1
    rw [split4 S, swap_sum S _ (adjR_comm G')] at e2
    have hm' : (ecount G : ℝ) = ecount G' := by exact_mod_cast hm
    have h3 : ∑ u ∈ S, ∑ v ∈ S, adjR G u v = ∑ u ∈ S, ∑ v ∈ S, adjR G' u v :=
      sum_congr rfl (fun u hu => sum_congr rfl (fun v hv => hA u hu v hv))
    have h4 : ∑ u ∈ S, ∑ v ∈ Sᶜ, adjR G u v = ∑ u ∈ S, ∑ v ∈ Sᶜ, adjR G' u v :=
      sum_congr rfl (fun u hu => hcross u hu)
    linarith
  have := decomp G
  rw [hP1, hQ, hR, ← decomp G'] at this
  linarith

/-! ### Step A.2 -/

theorem exists_perm_extend {k : ℕ} (ι₀ ι : Fin k ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ (ι₀ i) = ι i := by
  classical
  let e : Set.range ι₀ ≃ Set.range ι :=
    (Equiv.ofInjective ι₀ ι₀.injective).symm.trans (Equiv.ofInjective ι ι.injective)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (ι₀ i) ⟨i, rfl⟩]
  simp [e, Equiv.ofInjective_symm_apply]

/-- Step A.2. -/
theorem lemmaA2 (a : Wt n) (θ : ℝ) (S : Finset (Fin n)) (hS : IsSupport a S) (m : ℕ) :
    ∃ F : SimpleGraph (Fin S.card) → (Fin S.card → ℕ) → ℝ,
      ∀ G : SimpleGraph (Fin n), ecount G = m →
        ∑ π : Equiv.Perm (Fin n), gate a θ (π • G) =
          ∑ ι : Fin S.card ↪ Fin n, F (G.comap ⇑ι) (fun i => deg G (ι i)) := by
  classical
  let ι₀ : Fin S.card ↪ Fin n :=
    ⟨fun i => (S.equivFin.symm i).1, fun i j h => S.equivFin.symm.injective (Subtype.ext h)⟩
  have hι₀ : ∀ u ∈ S, ∃ i, ι₀ i = u := fun u hu => ⟨S.equivFin ⟨u, hu⟩, by
    show (S.equivFin.symm (S.equivFin ⟨u, hu⟩)).1 = u
    simp⟩
  let H : SimpleGraph (Fin S.card) → (Fin S.card → ℕ) → ℝ := fun K d =>
    if h : ∃ G' : SimpleGraph (Fin n), ecount G' = m ∧ G'.comap ι₀ = K ∧
        (fun i => deg G' (ι₀ i)) = d then gate a θ h.choose else 0
  have hH : ∀ G : SimpleGraph (Fin n), ecount G = m →
      gate a θ G = H (G.comap ι₀) (fun i => deg G (ι₀ i)) := by
    intro G hG
    have h : ∃ G' : SimpleGraph (Fin n), ecount G' = m ∧ G'.comap ι₀ = G.comap ι₀ ∧
        (fun i => deg G' (ι₀ i)) = (fun i => deg G (ι₀ i)) := ⟨G, hG, rfl, rfl⟩
    simp only [H, dif_pos h]
    obtain ⟨h1, h2, h3⟩ := h.choose_spec
    have hdot : dot a G = dot a h.choose := by
      refine lemma2 a S hS G h.choose (hG.trans h1.symm) ?_ ?_
      · intro u hu v hv
        obtain ⟨i, rfl⟩ := hι₀ u hu
        obtain ⟨j, rfl⟩ := hι₀ v hv
        have := congrArg (fun K : SimpleGraph (Fin S.card) => K.Adj i j) h2
        simp only [SimpleGraph.comap_adj] at this
        rw [this]
      · intro v hv
        obtain ⟨i, rfl⟩ := hι₀ v hv
        exact (congrFun h3 i).symm
    simp only [gate, hdot]
  -- the fibres of `π ↦ π ∘ ι₀` all have the same size
  let g : Equiv.Perm (Fin n) → (Fin S.card ↪ Fin n) := fun π => ι₀.trans π.toEmbedding
  have hg : ∀ π ι, g π = ι ↔ ∀ i, π (ι₀ i) = ι i := by
    intro π ι
    constructor
    · rintro rfl i; rfl
    · intro h; exact Function.Embedding.ext (fun i => h i)
  let c : ℕ := (univ.filter fun π => g π = ι₀).card
  have hfib : ∀ ι, (univ.filter fun π => g π = ι).card = c := by
    intro ι
    obtain ⟨σ, hσ⟩ := exists_perm_extend ι₀ ι
    symm
    refine Finset.card_nbij' (fun π => σ * π) (fun ρ => σ⁻¹ * ρ) ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, hg] at hπ ⊢
      intro i; rw [Equiv.Perm.mul_apply, hπ i, hσ i]
    · intro ρ hρ
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, hg] at hρ ⊢
      intro i; rw [Equiv.Perm.mul_apply, hρ i, ← hσ i]; simp
    · intro π _; simp only [inv_mul_cancel_left]
    · intro ρ _; simp only [mul_inv_cancel_left]
  refine ⟨fun K d => (c : ℝ) * H K d, fun G hG => ?_⟩
  let Φ : (Fin S.card ↪ Fin n) → ℝ := fun ι => H (G.comap ι) (fun i => deg G (ι i))
  have step1 : ∀ π : Equiv.Perm (Fin n), gate a θ (π • G) = Φ (g π⁻¹) := by
    intro π
    rw [hH (π • G) (by rw [ecount_smul, hG])]
    simp only [Φ, g, deg_smul]
    rfl
  rw [sum_congr rfl (fun π _ => step1 π)]
  have hinv := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun π => Φ (g π))
  simp only [Equiv.inv_apply] at hinv
  rw [hinv, ← Finset.sum_fiberwise' univ g Φ]
  refine sum_congr rfl (fun ι _ => ?_)
  rw [sum_const, hfib, nsmul_eq_mul]

end SymmetricThresholdCircuits
