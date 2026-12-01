import SymmetricThresholdCircuits.DisjointUnion

/-!
# Theorem E6: least support for subgraph-count parities

Long version, Theorem `thm:E6`: for a connected graph `F` on `f ≥ 3` vertices
and `s_F(G)` the number of subgraphs of `G` isomorphic to `F` (or of induced such subgraphs, or
of components isomorphic to `F`), `c*([s_F odd]_n) ≥ ⌊n/(f+1)⌋` for every `n ≥ f + 1`.

**Counting copies.** A copy of `F` in `G` is the graph `F.map ι` (on the vertex set of `G`) for
an embedding `ι : [f] ↪ V(G)` that is *valid*:
* `sub`: every edge of `F` goes to an edge of `G` (subgraph copies);
* `ind`: `F.Adj u v ↔ G.Adj (ι u) (ι v)` (induced copies);
* `comp`: induced, and no edge of `G` leaves the image of `ι` (components isomorphic to `F`).

`sF μ F G` is the number of **distinct** copies (`Finset.image` of the valid embeddings). Since
`F` is connected on `f ≥ 2` vertices it has no isolated vertex, so a copy is determined by its
edge set, and two embeddings give the same subgraph iff they give the same `F.map ι`; so `sF`
counts subgraphs (resp. induced subgraphs, components) isomorphic to `F`, not embeddings.

**Route.** The paper applies Corollary `cor:cube` to `k = ⌊n/(f+1)⌋` disjoint copies of `F`,
each with one vertex of degree `≥ 2` split. Here the same family is reached through Lemma P
(`lemmaP_parity`), as in Theorem E3: the one-block pair `F + K₁` (one copy) against the split
`F'` (no copy) is a fooling pair at level `0` on `f + 1` vertices (a cube of dimension 1);
`sF` adds over disjoint unions because `F` is connected; `k` blocks give level `k − 1` on
`k(f+1)` vertices, and padding with isolated vertices reaches `n`.
-/

namespace SymmetricThresholdCircuits

open Finset

/-- Which copies of `F` are counted. -/
inductive CopyMode
  | sub
  | ind
  | comp

variable {f : ℕ}

/-- `ι` places a copy of `F` in `G`, in the sense of the mode `μ`. -/
def Valid {n : ℕ} (μ : CopyMode) (F : SimpleGraph (Fin f)) (G : SimpleGraph (Fin n))
    (ι : Fin f ↪ Fin n) : Prop :=
  match μ with
  | .sub => ∀ u v, F.Adj u v → G.Adj (ι u) (ι v)
  | .ind => ∀ u v, F.Adj u v ↔ G.Adj (ι u) (ι v)
  | .comp => (∀ u v, F.Adj u v ↔ G.Adj (ι u) (ι v)) ∧ ∀ u w, (∀ v, ι v ≠ w) → ¬ G.Adj (ι u) w

/-- The distinct copies of `F` in `G`. -/
noncomputable def copies {n : ℕ} (μ : CopyMode) (F : SimpleGraph (Fin f))
    (G : SimpleGraph (Fin n)) : Finset (SimpleGraph (Fin n)) := by
  classical exact (univ.filter (Valid μ F G)).image (fun ι : Fin f ↪ Fin n => F.map ι)

/-- **`s_F(G)`**: the number of copies of `F` in `G` (subgraphs, induced subgraphs or
components isomorphic to `F`, by the mode). -/
noncomputable def sF {n : ℕ} (μ : CopyMode) (F : SimpleGraph (Fin f)) (G : SimpleGraph (Fin n)) :
    ℕ := (copies μ F G).card

theorem Valid.sub {n : ℕ} {μ : CopyMode} {F : SimpleGraph (Fin f)} {G : SimpleGraph (Fin n)}
    {ι : Fin f ↪ Fin n} (h : Valid μ F G ι) : ∀ u v, F.Adj u v → G.Adj (ι u) (ι v) := by
  cases μ with
  | sub => exact h
  | ind => exact fun u v huv => (h u v).mp huv
  | comp => exact fun u v huv => (h.1 u v).mp huv

/-! ## Transport along an embedding of vertex sets -/

theorem valid_trans {n n' : ℕ} (μ : CopyMode) (F : SimpleGraph (Fin f)) (e : Fin n ↪ Fin n')
    (G : SimpleGraph (Fin n)) (G' : SimpleGraph (Fin n'))
    (hadj : ∀ x y, G'.Adj (e x) (e y) ↔ G.Adj x y) (hclosed : ∀ x w, G'.Adj (e x) w → ∃ y, e y = w)
    (ι : Fin f ↪ Fin n) : Valid μ F G' (ι.trans e) ↔ Valid μ F G ι := by
  cases μ with
  | sub => simp only [Valid, Function.Embedding.trans_apply, hadj]
  | ind => simp only [Valid, Function.Embedding.trans_apply, hadj]
  | comp =>
    simp only [Valid, Function.Embedding.trans_apply, hadj]
    refine and_congr Iff.rfl ⟨fun h u w hw hadjw => ?_, fun h u w' hw' hadjw' => ?_⟩
    · exact h u (e w) (fun v hv => hw v (e.injective hv)) ((hadj _ _).mpr hadjw)
    · obtain ⟨y, rfl⟩ := hclosed _ _ hadjw'
      exact h u y (fun v hv => hw' v (by rw [hv])) ((hadj _ _).mp hadjw')

/-- An embedding whose values all lie in the range of `e` factors through `e`. -/
noncomputable def factorFun {n n' : ℕ} (e : Fin n ↪ Fin n') (ι' : Fin f ↪ Fin n')
    (h : ∀ u, ∃ y, e y = ι' u) : Fin f → Fin n := fun u => (h u).choose

theorem factorFun_spec {n n' : ℕ} (e : Fin n ↪ Fin n') (ι' : Fin f ↪ Fin n')
    (h : ∀ u, ∃ y, e y = ι' u) (u : Fin f) : e (factorFun e ι' h u) = ι' u := (h u).choose_spec

noncomputable def factorEmb {n n' : ℕ} (e : Fin n ↪ Fin n') (ι' : Fin f ↪ Fin n')
    (h : ∀ u, ∃ y, e y = ι' u) : Fin f ↪ Fin n :=
  ⟨factorFun e ι' h, fun a b hab => ι'.injective (by
    rw [← factorFun_spec e ι' h a, ← factorFun_spec e ι' h b, hab])⟩

theorem factorEmb_trans {n n' : ℕ} (e : Fin n ↪ Fin n') (ι' : Fin f ↪ Fin n')
    (h : ∀ u, ∃ y, e y = ι' u) : (factorEmb e ι' h).trans e = ι' :=
  Function.Embedding.ext (fun u => factorFun_spec e ι' h u)

theorem map_trans {n n' : ℕ} (F : SimpleGraph (Fin f)) (ι : Fin f ↪ Fin n) (e : Fin n ↪ Fin n') :
    F.map (ι.trans e) = (F.map ι).map e := by
  rw [SimpleGraph.map_map]
  rfl

/-- The `e`-image of a copy in `G` is a copy in `G'`. -/
theorem map_mem_copies {n n' : ℕ} (μ : CopyMode) (F : SimpleGraph (Fin f)) (e : Fin n ↪ Fin n')
    (G : SimpleGraph (Fin n)) (G' : SimpleGraph (Fin n'))
    (hadj : ∀ x y, G'.Adj (e x) (e y) ↔ G.Adj x y) (hclosed : ∀ x w, G'.Adj (e x) w → ∃ y, e y = w)
    {H : SimpleGraph (Fin n)} (hH : H ∈ copies μ F G) : H.map e ∈ copies μ F G' := by
  classical
  simp only [copies, mem_image, mem_filter, mem_univ, true_and] at hH ⊢
  obtain ⟨ι, hv, rfl⟩ := hH
  exact ⟨ι.trans e, (valid_trans μ F e G G' hadj hclosed ι).mpr hv, map_trans F ι e⟩

/-- A copy in `G'` given by an embedding with values in the range of `e` is the `e`-image of a
copy in `G`. -/
theorem copy_of_range {n n' : ℕ} (μ : CopyMode) (F : SimpleGraph (Fin f)) (e : Fin n ↪ Fin n')
    (G : SimpleGraph (Fin n)) (G' : SimpleGraph (Fin n'))
    (hadj : ∀ x y, G'.Adj (e x) (e y) ↔ G.Adj x y) (hclosed : ∀ x w, G'.Adj (e x) w → ∃ y, e y = w)
    (ι' : Fin f ↪ Fin n') (hv : Valid μ F G' ι') (hr : ∀ u, ∃ y, e y = ι' u) :
    ∃ H ∈ copies μ F G, H.map e = F.map ι' := by
  classical
  refine ⟨F.map (factorEmb e ι' hr), ?_, ?_⟩
  · simp only [copies, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨factorEmb e ι' hr, ?_, rfl⟩
    rw [← valid_trans μ F e G G' hadj hclosed, factorEmb_trans]
    exact hv
  · rw [← map_trans, factorEmb_trans]

/-! ## Relabelling invariance -/

theorem sF_smul {n : ℕ} (μ : CopyMode) (F : SimpleGraph (Fin f)) (π : Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) : sF μ F (π • G) = sF μ F G := by
  classical
  let e : Fin n ↪ Fin n := (π : Fin n ≃ Fin n).toEmbedding
  have hadj : ∀ x y, (π • G).Adj (e x) (e y) ↔ G.Adj x y := by
    intro x y; simp [e, smul_graph_adj]
  have hclosed : ∀ x w, (π • G).Adj (e x) w → ∃ y, e y = w :=
    fun _ w _ => ⟨π⁻¹ w, by simp [e]⟩
  have heq : copies μ F (π • G) =
      (copies μ F G).map ⟨SimpleGraph.map e, SimpleGraph.map_injective e⟩ := by
    ext H'
    simp only [mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hH'
      have h0 := hH'
      simp only [copies, mem_image, mem_filter, mem_univ, true_and] at h0
      obtain ⟨ι', hv, rfl⟩ := h0
      obtain ⟨H, hH, hHe⟩ := copy_of_range μ F e G (π • G) hadj hclosed ι' hv
        (fun u => ⟨π⁻¹ (ι' u), by simp [e]⟩)
      exact ⟨H, hH, hHe⟩
    · rintro ⟨H, hH, rfl⟩
      exact map_mem_copies μ F e G (π • G) hadj hclosed hH
  unfold sF
  rw [heq, card_map]

/-! ## Additivity over disjoint unions -/

section DSum

variable {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))

theorem dsum_side {x y : Fin (n₁ + n₂)} (h : (dsum G₁ G₂).Adj x y) :
    (x.val < n₁ ↔ y.val < n₁) := by
  induction x using Fin.addCases with
  | left a =>
    induction y using Fin.addCases with
    | left b => simp
    | right b => exact absurd h (dsum_adj_cn G₁ G₂ a b)
  | right a =>
    induction y using Fin.addCases with
    | left b => exact absurd h (dsum_adj_nc G₁ G₂ a b)
    | right b => simp

theorem hadj_c : ∀ x y, (dsum G₁ G₂).Adj (cEmb x) (cEmb y) ↔ G₁.Adj x y :=
  fun x y => dsum_adj_cc G₁ G₂ x y

theorem hadj_n : ∀ x y, (dsum G₁ G₂).Adj (nEmb x) (nEmb y) ↔ G₂.Adj x y :=
  fun x y => dsum_adj_nn G₁ G₂ x y

theorem hclosed_c : ∀ x w, (dsum G₁ G₂).Adj (cEmb x) w → ∃ y, cEmb y = w := by
  intro x w h
  induction w using Fin.addCases with
  | left b => exact ⟨b, rfl⟩
  | right b => exact absurd h (dsum_adj_cn G₁ G₂ x b)

theorem hclosed_n : ∀ x w, (dsum G₁ G₂).Adj (nEmb x) w → ∃ y, nEmb y = w := by
  intro x w h
  induction w using Fin.addCases with
  | left b => exact absurd h (dsum_adj_nc G₁ G₂ x b)
  | right b => exact ⟨b, rfl⟩

end DSum

/-- In a connected graph on `≥ 2` vertices every vertex has a neighbour. -/
theorem exists_adj_of_connected {F : SimpleGraph (Fin f)} (hF : F.Connected) (hf : 2 ≤ f)
    (v : Fin f) : ∃ w, F.Adj v w := by
  classical
  by_contra h
  push Not at h
  obtain ⟨u, hu⟩ : ∃ u : Fin f, u ≠ v := by
    by_cases h0 : v = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun h' => h0 h'.symm⟩
  have := reach_const (G := F) (fun x => decide (x = v)) (fun x y hxy => by
    by_cases hx : x = v
    · exact absurd hxy (hx ▸ h y)
    · by_cases hy : y = v
      · exact absurd hxy.symm (hy ▸ h x)
      · simp [hx, hy]) (hF.preconnected u v)
  simp [hu] at this

/-- A connected graph on `≥ 2` vertices has an edge. -/
theorem exists_edge_of_connected {F : SimpleGraph (Fin f)} (hF : F.Connected) (hf : 2 ≤ f) :
    ∃ u v, F.Adj u v :=
  ⟨⟨0, by omega⟩, exists_adj_of_connected hF hf _⟩

/-- **`s_F` adds over disjoint unions** (connected `F`, `f ≥ 2`). -/
theorem sF_dsum {n₁ n₂ : ℕ} (μ : CopyMode) {F : SimpleGraph (Fin f)} (hF : F.Connected)
    (hf : 2 ≤ f) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
    sF μ F (dsum G₁ G₂) = sF μ F G₁ + sF μ F G₂ := by
  classical
  let c : Fin n₁ ↪ Fin (n₁ + n₂) := cEmb
  let d : Fin n₂ ↪ Fin (n₁ + n₂) := nEmb
  let mc : SimpleGraph (Fin n₁) ↪ SimpleGraph (Fin (n₁ + n₂)) :=
    ⟨SimpleGraph.map c, SimpleGraph.map_injective c⟩
  let md : SimpleGraph (Fin n₂) ↪ SimpleGraph (Fin (n₁ + n₂)) :=
    ⟨SimpleGraph.map d, SimpleGraph.map_injective d⟩
  have heq : copies μ F (dsum G₁ G₂) = (copies μ F G₁).map mc ∪ (copies μ F G₂).map md := by
    ext H'
    simp only [mem_union, mem_map]
    constructor
    · intro hH'
      have h0 := hH'
      simp only [copies, mem_image, mem_filter, mem_univ, true_and] at h0
      obtain ⟨ι', hv, rfl⟩ := h0
      have hconst : ∀ u, ((ι' u).val < n₁ ↔ (ι' ⟨0, by omega⟩).val < n₁) := by
        intro u
        have := reach_const (G := F) (fun x => decide ((ι' x).val < n₁))
          (fun x y hxy => by
            have := dsum_side G₁ G₂ (hv.sub x y hxy)
            simp [this]) (hF.preconnected u ⟨0, by omega⟩)
        simpa using this
      by_cases h0 : (ι' ⟨0, by omega⟩).val < n₁
      · left
        obtain ⟨H, hH, hHe⟩ := copy_of_range μ F c G₁ (dsum G₁ G₂) (hadj_c G₁ G₂)
          (hclosed_c G₁ G₂) ι' hv (fun u => ⟨⟨(ι' u).val, (hconst u).mpr h0⟩, Fin.ext rfl⟩)
        exact ⟨H, hH, hHe⟩
      · right
        obtain ⟨H, hH, hHe⟩ := copy_of_range μ F d G₂ (dsum G₁ G₂) (hadj_n G₁ G₂)
          (hclosed_n G₁ G₂) ι' hv (fun u => by
            have hu : n₁ ≤ (ι' u).val := by
              by_contra hlt; exact h0 ((hconst u).mp (by omega))
            refine ⟨⟨(ι' u).val - n₁, by omega⟩, Fin.ext ?_⟩
            show n₁ + ((ι' u).val - n₁) = (ι' u).val
            omega)
        exact ⟨H, hH, hHe⟩
    · rintro (⟨H, hH, rfl⟩ | ⟨H, hH, rfl⟩)
      · exact map_mem_copies μ F c G₁ _ (hadj_c G₁ G₂) (hclosed_c G₁ G₂) hH
      · exact map_mem_copies μ F d G₂ _ (hadj_n G₁ G₂) (hclosed_n G₁ G₂) hH
  have hdisj : Disjoint ((copies μ F G₁).map mc) ((copies μ F G₂).map md) := by
    rw [Finset.disjoint_left]
    intro H' h1 h2
    simp only [mem_map] at h1 h2
    obtain ⟨H1, hH1, rfl⟩ := h1
    obtain ⟨H2, -, hH2⟩ := h2
    simp only [copies, mem_image, mem_filter, mem_univ, true_and] at hH1
    obtain ⟨ι, hv, rfl⟩ := hH1
    obtain ⟨u, v, huv⟩ := exists_edge_of_connected hF hf
    have hadj1 : ((F.map ι).map c).Adj (c (ι u)) (c (ι v)) := by
      simp only [mc, Function.Embedding.coeFn_mk, SimpleGraph.map_adj]
      exact ⟨ι u, ι v, ⟨u, v, huv, rfl, rfl⟩, rfl, rfl⟩
    simp only [md, mc, Function.Embedding.coeFn_mk] at hH2 hadj1
    rw [← hH2, SimpleGraph.map_adj] at hadj1
    obtain ⟨a, b, -, ha, -⟩ := hadj1
    have h1 := congrArg Fin.val ha
    have h2 : (d a).val = n₁ + a.val := rfl
    have h3 : (c (ι u)).val = (ι u).val := rfl
    have := (ι u).isLt
    omega
  unfold sF
  rw [heq, card_union_of_disjoint hdisj, card_map, card_map]

theorem sF_fin_one (μ : CopyMode) (F : SimpleGraph (Fin f)) (hf : 2 ≤ f)
    (G : SimpleGraph (Fin 1)) : sF μ F G = 0 := by
  classical
  unfold sF
  rw [card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem (fun H hH => ?_)
  simp only [copies, mem_image, mem_filter, mem_univ, true_and] at hH
  obtain ⟨ι, -, -⟩ := hH
  have h01 : ι ⟨0, by omega⟩ = ι ⟨1, by omega⟩ := Subsingleton.elim _ _
  have := congrArg Fin.val (ι.injective h01)
  simp at this

/-! ## Edge counts of copies -/

theorem ecount_map {n : ℕ} (H : SimpleGraph (Fin f)) (ι : Fin f ↪ Fin n) :
    ecount (H.map ι) = ecount H := by
  classical
  unfold ecount
  symm
  refine Finset.card_bij (fun e _ => (⟨e.1.map ι, by
      rw [Sym2.isDiag_map ι.injective]; exact e.2⟩ : Edge n)) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    obtain ⟨z, hz⟩ := e
    revert hz he
    refine Sym2.ind (fun x y => ?_) z
    intro _ he
    show (H.map ι).Adj (ι x) (ι y)
    rw [SimpleGraph.map_adj]
    exact ⟨x, y, he, rfl, rfl⟩
  · intro e1 _ e2 _ h
    apply Subtype.ext
    exact Sym2.map.injective ι.injective (congrArg Subtype.val h)
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    obtain ⟨z, hz⟩ := e
    revert hz he
    refine Sym2.ind (fun x y => ?_) z
    intro hz he
    have hadj : (H.map ι).Adj x y := he
    rw [SimpleGraph.map_adj] at hadj
    obtain ⟨u, v, huv, rfl, rfl⟩ := hadj
    refine ⟨⟨s(u, v), by simpa using huv.ne⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact huv

theorem eq_of_le_of_ecount {n : ℕ} {G H : SimpleGraph (Fin n)} (hle : G ≤ H)
    (hc : ecount G = ecount H) : G = H := by
  classical
  have hsub : (univ.filter fun e : Edge n => e.1 ∈ G.edgeSet) ⊆
      univ.filter fun e : Edge n => e.1 ∈ H.edgeSet := by
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he
  have heq := Finset.eq_of_subset_of_card_le hsub (by unfold ecount at hc; omega)
  apply graph_eq_of_edges
  intro e
  have := congrArg (fun s => e ∈ s) heq
  simpa using this

theorem map_le_of_valid {n : ℕ} {μ : CopyMode} {F : SimpleGraph (Fin f)}
    {G : SimpleGraph (Fin n)} {ι : Fin f ↪ Fin n} (hv : Valid μ F G ι) : F.map ι ≤ G := by
  intro x y hxy
  rw [SimpleGraph.map_adj] at hxy
  obtain ⟨u, v, huv, rfl, rfl⟩ := hxy
  exact hv.sub u v huv

/-- `F` contains exactly one copy of itself. -/
theorem sF_self (μ : CopyMode) (F : SimpleGraph (Fin f)) : sF μ F F = 1 := by
  classical
  unfold sF
  rw [card_eq_one]
  refine ⟨F, ?_⟩
  ext H
  simp only [copies, mem_image, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨ι, hv, rfl⟩
    exact eq_of_le_of_ecount (map_le_of_valid hv) (ecount_map F ι)
  · rintro rfl
    refine ⟨Function.Embedding.refl _, ?_, ?_⟩
    · cases μ with
      | sub => exact fun u v h => h
      | ind => exact fun u v => Iff.rfl
      | comp => exact ⟨fun u v => Iff.rfl, fun u w hw _ => hw w rfl⟩
    · ext x y
      simp only [SimpleGraph.map_adj, Function.Embedding.refl_apply]
      constructor
      · rintro ⟨u, v, h, rfl, rfl⟩; exact h
      · intro h; exact ⟨x, y, h, rfl, rfl⟩

/-! ## The one-block fooling pair: `F + K₁` against the split `F'` -/

/-- `[s_F(G) odd]`. -/
def ParitySF {n : ℕ} (μ : CopyMode) (F : SimpleGraph (Fin f)) (G : SimpleGraph (Fin n)) : Prop :=
  Odd (sF μ F G)

/-- A connected graph on `≥ 3` vertices has a vertex with two distinct neighbours. -/
theorem exists_deg_two {F : SimpleGraph (Fin f)} (hF : F.Connected) (hf : 3 ≤ f) :
    ∃ t a w, F.Adj t a ∧ F.Adj t w ∧ a ≠ w := by
  classical
  by_contra h
  push Not at h
  obtain ⟨u⟩ : Nonempty (Fin f) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, huv⟩ := exists_adj_of_connected hF (by omega) u
  have hvu : F.Adj v u := huv.symm
  have hcl : ∀ x y, F.Adj x y → decide (x = u ∨ x = v) = decide (y = u ∨ y = v) := by
    intro x y hxy
    by_cases hx : x = u ∨ x = v
    · have hy : y = u ∨ y = v := by
        rcases hx with hx | hx
        · rw [hx] at hxy; exact Or.inr (h _ _ _ hxy huv)
        · rw [hx] at hxy; exact Or.inl (h _ _ _ hxy hvu)
      simp only [hx, hy, decide_true]
    · have hy : ¬ (y = u ∨ y = v) := by
        rintro (hy | hy)
        · rw [hy] at hxy; exact hx (Or.inr (h _ _ _ hxy.symm huv))
        · rw [hy] at hxy; exact hx (Or.inl (h _ _ _ hxy.symm hvu))
      simp only [hx, hy, decide_false]
  obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin f, w ≠ u ∧ w ≠ v := by
    by_contra hc
    push Not at hc
    have key : ∀ x : Fin f, x.val = u.val ∨ x.val = v.val := fun x => by
      by_cases hx : x = u
      · exact Or.inl (by rw [hx])
      · exact Or.inr (by rw [hc x hx])
    have h0 := key ⟨0, by omega⟩
    have h1 := key ⟨1, by omega⟩
    have h2 := key ⟨2, by omega⟩
    simp only at h0 h1 h2
    omega
  have := reach_const (G := F) _ hcl (hF.preconnected u w)
  simp [hwu, hwv] at this

/-- `G` with the edge `{p, a}` replaced by `{q, a}`. -/
def moveG {n : ℕ} (G : SimpleGraph (Fin n)) (p q a : Fin n) : SimpleGraph (Fin n) where
  Adj x y := (G.Adj x y ∧ ¬ s(x, y) = s(p, a)) ∨ (s(x, y) = s(q, a) ∧ q ≠ a)
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, by rwa [Sym2.eq_swap]⟩
    · exact Or.inr ⟨by rwa [Sym2.eq_swap], h2⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact G.loopless.irrefl x h1
    · rcases Sym2.eq_iff.mp h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact h2 (h3.symm.trans h4)
      · exact h2 (h4.symm.trans h3)⟩

/-- The one-block pair at level `0` on `f + 1` vertices. -/
theorem fool_base (μ : CopyMode) {F : SimpleGraph (Fin f)} (hF : F.Connected) (hf : 3 ≤ f) :
    ∃ ρ : SimpleGraph (Fin (f + 1)) → ℝ, IsFooling (ParitySF μ F) 0 ρ := by
  classical
  obtain ⟨t, a, w, hta, htw, haw⟩ := exists_deg_two hF hf
  let G0 : SimpleGraph (Fin (f + 1)) := dsum F (⊥ : SimpleGraph (Fin 1))
  let p : Fin (f + 1) := Fin.castAdd 1 t
  let a' : Fin (f + 1) := Fin.castAdd 1 a
  let q : Fin (f + 1) := Fin.natAdd f (0 : Fin 1)
  let G1 : SimpleGraph (Fin (f + 1)) := moveG G0 p q a'
  have hqv : q.val = f := rfl
  have hpv : p.val = t.val := rfl
  have hav : a'.val = a.val := rfl
  have hGq : ∀ x, ¬ G0.Adj q x := by
    intro x
    induction x using Fin.addCases with
    | left b => exact dsum_adj_nc F ⊥ 0 b
    | right b => simp [G0, q]
  have hqa : q ≠ a' := fun h => by have := congrArg Fin.val h; rw [hqv, hav] at this; omega
  have hM : Move G0 G1 p q a' := by
    refine ⟨fun h => by have := congrArg Fin.val h; rw [hqv, hpv] at this; omega,
      fun h => hta.ne (Fin.castAdd_injective _ _ h).symm, hqa.symm,
      (dsum_adj_cc F ⊥ t a).mpr hta, hGq,
      ⟨Fin.castAdd 1 w, fun h => haw (Fin.castAdd_injective _ _ h).symm,
        (dsum_adj_cc F ⊥ t w).mpr htw⟩, fun x y => ?_⟩
    show ((G0.Adj x y ∧ ¬ s(x, y) = s(p, a')) ∨ (s(x, y) = s(q, a') ∧ q ≠ a')) ↔ _
    simp only [ne_eq, hqa, not_false_eq_true, and_true]
  have hiso0 : isoCount G0 = 1 := by
    rw [isoCount_eq_card, card_eq_one]
    refine ⟨q, ?_⟩
    ext x
    simp only [isoSet, mem_filter, mem_univ, true_and, mem_singleton]
    induction x using Fin.addCases with
    | left v =>
      constructor
      · intro h
        obtain ⟨w', hw'⟩ := exists_adj_of_connected hF (by omega) v
        exact absurd ((dsum_adj_cc F ⊥ v w').mpr hw') (h _)
      · intro h
        have := congrArg Fin.val h
        simp only [Fin.coe_castAdd] at this
        rw [hqv] at this
        have := v.isLt
        omega
    | right b =>
      have hb : Fin.natAdd f b = q := by
        apply Fin.ext; simp [q, Subsingleton.elim b 0]
      rw [hb]
      exact ⟨fun _ => rfl, fun _ => hGq⟩
  have hall : ∀ x, ∃ y, G1.Adj x y := by
    have h1 := hM.isoCount_add_one
    rw [hiso0] at h1
    have h0 : isoSet G1 = ∅ := by
      rw [← card_eq_zero, ← isoCount_eq_card]; omega
    intro x
    have hx : x ∉ isoSet G1 := by rw [h0]; exact notMem_empty x
    simp only [isoSet, mem_filter, mem_univ, true_and] at hx
    push Not at hx
    exact hx
  have hs1 : sF μ F G1 = 0 := by
    unfold sF
    rw [card_eq_zero]
    refine eq_empty_of_forall_notMem (fun H hH => ?_)
    simp only [copies, mem_image, mem_filter, mem_univ, true_and] at hH
    obtain ⟨ι, hv, rfl⟩ := hH
    have hec : ecount (F.map ι) = ecount G1 := by
      rw [ecount_map, hM.ecount_eq, ecount_dsum, ecount_fin_one, add_zero]
    have heq := eq_of_le_of_ecount (map_le_of_valid hv) hec
    obtain ⟨x, hx⟩ : ∃ x, ∀ u, ι u ≠ x := by
      by_contra hc
      push Not at hc
      have := Fintype.card_le_of_surjective ι hc
      simp at this
    obtain ⟨y, hy⟩ := hall x
    rw [← heq, SimpleGraph.map_adj] at hy
    obtain ⟨u, v, -, hu, -⟩ := hy
    exact hx u hu
  have hs0 : sF μ F G0 = 1 := by
    rw [sF_dsum μ hF (by omega), sF_self, sF_fin_one μ F (by omega)]
  obtain ⟨ρ, hρ⟩ := cube_fooling (ParitySF μ F) 1 le_rfl (fun S => if 0 ∈ S then G1 else G0)
    (fun _ => 0)
    (fun S _ i hi _ => by
      have : i = 0 := by simpa using hi
      subst this
      exact ⟨fun _ _ hx => absurd rfl hx, fun _ hv => absurd rfl hv⟩)
    (ecount G0)
    (fun S _ => by
      split_ifs
      · exact hM.ecount_eq
      · rfl)
    1
    (fun S hS => by
      rw [range_one, subset_singleton_iff] at hS
      rcases hS with rfl | rfl
      · simp [ParitySF, hs0]
      · simp only [mem_singleton, if_true, ParitySF, hs1, card_singleton]
        decide)
  exact ⟨ρ, by simpa using hρ⟩

/-! ## Lemma P, padding, and the theorem -/

/-- There is a fooling pair for `[s_F odd]_n` at level `c`. -/
def FoolS (μ : CopyMode) (F : SimpleGraph (Fin f)) (n c : ℕ) : Prop :=
  ∃ ρ : SimpleGraph (Fin n) → ℝ, IsFooling (ParitySF μ F) c ρ

theorem foolS_cast {μ : CopyMode} {F : SimpleGraph (Fin f)} {a b c d : ℕ} (h : a = b)
    (hc : c = d) (hf : FoolS μ F a c) : FoolS μ F b d := by
  subst h hc; exact hf

theorem foolS_add (μ : CopyMode) {F : SimpleGraph (Fin f)} (hF : F.Connected) (hf2 : 2 ≤ f)
    {n₁ n₂ c₁ c₂ : ℕ} (h₁ : FoolS μ F n₁ c₁) (h₂ : FoolS μ F n₂ c₂) :
    FoolS μ F (n₁ + n₂) (c₁ + c₂ + 1) := by
  obtain ⟨ρ₁, hρ₁⟩ := h₁
  obtain ⟨ρ₂, hρ₂⟩ := h₂
  exact lemmaP_parity (sF μ F) (sF μ F) (sF μ F) (fun G₁ G₂ => sF_dsum μ hF hf2 G₁ G₂) hρ₁ hρ₂

theorem foolS_pad (μ : CopyMode) {F : SimpleGraph (Fin f)} (hF : F.Connected) (hf2 : 2 ≤ f)
    {n c : ℕ} (h : FoolS μ F n c) : FoolS μ F (n + 1) c := by
  obtain ⟨ρ, hρ⟩ := h
  exact pad_parity (sF μ F) (sF μ F)
    (fun G₁ G₂ => by rw [sF_dsum μ hF hf2, sF_fin_one μ F hf2, add_zero]) hρ

theorem foolS_pads (μ : CopyMode) {F : SimpleGraph (Fin f)} (hF : F.Connected) (hf2 : 2 ≤ f)
    {n c : ℕ} (h : FoolS μ F n c) (j : ℕ) : FoolS μ F (n + j) c := by
  induction j with
  | zero => exact h
  | succ j ih => exact foolS_pad μ hF hf2 ih

theorem foolS_mul (μ : CopyMode) {F : SimpleGraph (Fin f)} (hF : F.Connected) (hf : 3 ≤ f)
    (k : ℕ) (hk : 1 ≤ k) : FoolS μ F (k * (f + 1)) (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => exact foolS_cast (by ring) rfl (fool_base μ hF hf)
  | succ k hk ih =>
    exact foolS_cast (by ring) (by omega) (foolS_add μ hF (by omega) ih (fool_base μ hF hf))

/-- The fooling pair behind Theorem E6: level `⌊n/(f+1)⌋ − 1` on `n` vertices. -/
theorem thmE6_fooling (μ : CopyMode) {F : SimpleGraph (Fin f)} (hF : F.Connected) (hf : 3 ≤ f)
    {n : ℕ} (hn : f + 1 ≤ n) : FoolS μ F n (n / (f + 1) - 1) := by
  have hk : 1 ≤ n / (f + 1) := Nat.div_pos hn (by omega)
  refine foolS_cast ?_ rfl (foolS_pads μ hF (by omega) (foolS_mul μ hF hf _ hk) (n % (f + 1)))
  rw [Nat.mul_comm]
  exact Nat.div_add_mod n (f + 1)

theorem levelOK_SF (μ : CopyMode) (F : SimpleGraph (Fin f)) {n : ℕ} :
    LevelOK (ParitySF (n := n) μ F) n :=
  levelOK_of_invariant _ (fun π G => by unfold ParitySF; rw [sF_smul])

/-- **Theorem `thm:E6`, circuit form.** For a connected `F` on `f ≥ 3` vertices, each of the
three counts (`μ`), and every `n ≥ f + 1`: every symmetric circuit computing `[s_F odd]_n` has
a bottom vector with no support of fewer than `⌊n/(f+1)⌋` vertices. -/
theorem thmE6_circuits (μ : CopyMode) {F : SimpleGraph (Fin f)} (hF : F.Connected) (hf : 3 ≤ f)
    {n : ℕ} (hn : f + 1 ≤ n) (C : Circuit n) (hs : C.Symmetric)
    (hc : C.Computes (ParitySF μ F)) :
    ∃ j, ∀ S, IsSupport (C.a j) S → n / (f + 1) ≤ S.card := by
  obtain ⟨ρ, hρ⟩ := thmE6_fooling μ hF hf hn
  obtain ⟨j, hj⟩ := support_gt_of_fooling hρ C hs hc
  have hk : 1 ≤ n / (f + 1) := Nat.div_pos hn (by omega)
  exact ⟨j, fun S hS => by have := hj S hS; omega⟩

/-- **Theorem `thm:E6`**: `c*([s_F odd]_n) ≥ ⌊n/(f+1)⌋` for every connected `F` on `f ≥ 3`
vertices, every `n ≥ f + 1`, and each of the three counts (subgraphs, induced subgraphs,
components isomorphic to `F`). -/
theorem thmE6 (μ : CopyMode) {F : SimpleGraph (Fin f)} (hF : F.Connected) (hf : 3 ≤ f)
    {n : ℕ} (hn : f + 1 ≤ n) : n / (f + 1) ≤ cstar (ParitySF (n := n) μ F) :=
  le_cstar ⟨_, levelOK_SF μ F⟩ (fun C hs hc => thmE6_circuits μ hF hf hn C hs hc)

end SymmetricThresholdCircuits
