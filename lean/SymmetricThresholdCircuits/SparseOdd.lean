import SymmetricThresholdCircuits.IsolatedVertexParityBound

/-!
# `SPARSE-ODD`: definition and the cube lower bound (`thm:X1` lower half, `thm:H2`
support part of the long version)

Long version, Section `sec:sep`: `SPO_{n,K}(G) = [m(G) ≤ K and ν(G) odd]`, where
`m(G)` is the edge count and `ν(G)` the number of non-isolated vertices.

Lower bound (step X1.1): Corollary `cor:cube` with `H = C_K`, `T = V(C_K)`, each vertex split into
its two edges. This is the split-cycle family `cyc n K S` of `IsolatedVertexParityBound.lean` with `k = r = K`
(`|V(H)| + |T| = 2K ≤ n`): every member has exactly `K` edges and `ν = K + |S|`.

Also here: the least support on one edge-count slice (`cstarSlice`), and the slice form of
Lemma E (i) ⇒ (iii) (`support_gt_of_fooling_slice`).
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n : ℕ}

/-! ## Definitions -/

/-- `ν(G)`: the number of non-isolated vertices. -/
noncomputable def nuCount (G : SimpleGraph (Fin n)) : ℕ := by
  classical exact (univ.filter fun v => ∃ u, G.Adj v u).card

/-- **`SPO_{n,K}`** (`SPARSE-ODD`): at most `K` edges and an odd number of non-isolated
vertices. -/
def SPO (K : ℕ) (G : SimpleGraph (Fin n)) : Prop := ecount G ≤ K ∧ Odd (nuCount G)

/-- `[ν(G) odd]`, the value of `SPO_{n,K}` on every slice `m ≤ K`. -/
def NuOdd (G : SimpleGraph (Fin n)) : Prop := Odd (nuCount G)

theorem nuCount_add_isoCount (G : SimpleGraph (Fin n)) : nuCount G + isoCount G = n := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun v => ∃ u, G.Adj v u)
  rw [card_univ, Fintype.card_fin] at h
  have e : (univ.filter fun v : Fin n => ¬ ∃ u, G.Adj v u) =
      univ.filter fun v : Fin n => ∀ u, ¬ G.Adj v u := by
    ext v; simp
  rw [e] at h
  unfold nuCount isoCount
  convert h using 2

theorem nuCount_smul (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    nuCount (π • G) = nuCount G := by
  have h1 := nuCount_add_isoCount (π • G)
  have h2 := nuCount_add_isoCount G
  rw [isoCount_smul] at h1
  omega

theorem SPO_smul (K : ℕ) (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    SPO K (π • G) ↔ SPO K G := by
  unfold SPO
  rw [nuCount_smul, ecount_smul]

theorem levelOK_SPO (K : ℕ) : LevelOK (SPO (n := n) K) n :=
  levelOK_of_invariant _ (fun π G => SPO_smul K π G)

/-- `ν ≤ 2m`: every non-isolated vertex has positive degree. -/
theorem nuCount_le (G : SimpleGraph (Fin n)) : nuCount G ≤ 2 * ecount G := by
  classical
  rw [← sum_deg]
  unfold nuCount
  rw [card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not univ
    (fun v : Fin n => ∃ u, G.Adj v u) (fun v => deg G v)]
  refine le_add_right (Finset.sum_le_sum (fun v hv => ?_))
  simp only [mem_filter, mem_univ, true_and] at hv
  obtain ⟨u, hu⟩ := hv
  by_contra h
  push Not at h
  have h0 : deg G v = 0 := by omega
  exact (deg_eq_zero_iff G v).mp h0 u hu

/-! ## The split cycle has exactly `k` edges -/

/-- The cycle-edge index of the pair `{x, y}`: `j` for the edge `{j, j+1}` (taken mod `k`),
`0` for other pairs. Symmetric by construction. -/
def cycIdx (k : ℕ) (x y : Fin n) : ℕ :=
  if scc k x.val = y.val ∧ scc k y.val ≠ x.val then x.val
  else if scc k y.val = x.val ∧ scc k x.val ≠ y.val then y.val else 0

theorem cycIdx_comm (k : ℕ) (x y : Fin n) : cycIdx k x y = cycIdx k y x := by
  unfold cycIdx
  split_ifs <;> tauto

def edgeIdx (k : ℕ) (e : Edge n) : ℕ :=
  Sym2.lift ⟨cycIdx k, cycIdx_comm k⟩ e.1

theorem cyc_empty_edge {k : ℕ} (hk : 3 ≤ k) (e : Edge n) (he : e.1 ∈ (cyc n k ∅).edgeSet) :
    edgeIdx k e < k ∧ ∃ x y : Fin n, e.1 = s(x, y) ∧ x.val = edgeIdx k e ∧
      y.val = scc k (edgeIdx k e) := by
  obtain ⟨z, hz⟩ := e
  revert hz he
  refine Sym2.ind (fun x y => ?_) z
  intro _ he
  have hadj : (cyc n k ∅).Adj x y := he
  rw [cyc_adj] at hadj
  simp only [edgeIdx, Sym2.lift_mk]
  obtain ⟨-, ⟨j, hj, hx, hy⟩ | ⟨j, hj, hy, hx⟩⟩ := hadj
  · simp only [Lf, Finset.notMem_empty, if_false] at hx
    have hc : cycIdx k x y = j := by
      unfold cycIdx
      rw [if_pos ⟨by rw [hx, hy], by rw [hy, hx]; exact scc_scc_ne hk hj⟩]
      exact hx
    rw [hc]
    exact ⟨hj, x, y, rfl, hx, hy⟩
  · simp only [Lf, Finset.notMem_empty, if_false] at hy
    have hc : cycIdx k x y = j := by
      unfold cycIdx
      have h1 : ¬ (scc k x.val = y.val ∧ scc k y.val ≠ x.val) := by
        rintro ⟨h, -⟩
        rw [hx, hy] at h
        exact scc_scc_ne hk hj h
      rw [if_neg h1, if_pos ⟨by rw [hx, hy], by rw [hx, hy]; exact scc_scc_ne hk hj⟩]
      exact hy
    rw [hc]
    refine ⟨hj, y, x, Sym2.eq_swap, hy, hx⟩

/-- `C_k` padded to `n ≥ k` vertices has exactly `k` edges. -/
theorem cyc_ecount_empty {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) : ecount (cyc n k ∅) = k := by
  classical
  unfold ecount
  set E := univ.filter fun e : Edge n => e.1 ∈ (cyc n k ∅).edgeSet
  have hinj : Set.InjOn (edgeIdx (n := n) k) E := by
    intro e1 h1 e2 h2 h
    simp only [E, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at h1 h2
    obtain ⟨-, x1, y1, hz1, hx1, hy1⟩ := cyc_empty_edge hk e1 h1
    obtain ⟨-, x2, y2, hz2, hx2, hy2⟩ := cyc_empty_edge hk e2 h2
    apply Subtype.ext
    rw [hz1, hz2, h] at *
    have : x1 = x2 := Fin.ext (by rw [hx1, hx2, h])
    have : y1 = y2 := Fin.ext (by rw [hy1, hy2, h])
    subst x1 y1
    rfl
  have himg : E.image (edgeIdx k) = range k := by
    ext j
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨e, he, rfl⟩
      simp only [E, mem_filter, mem_univ, true_and] at he
      exact (cyc_empty_edge hk e he).1
    · intro hj
      have hs := scc_lt hj
      have hne : (⟨j, by omega⟩ : Fin n) ≠ ⟨scc k j, by omega⟩ := by
        simp only [ne_eq, Fin.mk.injEq]; exact (scc_ne (by omega) hj).symm
      have hnd : ¬ (s((⟨j, by omega⟩ : Fin n), ⟨scc k j, by omega⟩)).IsDiag := by
        simpa using hne
      have hmem : s((⟨j, by omega⟩ : Fin n), ⟨scc k j, by omega⟩) ∈ (cyc n k ∅).edgeSet := by
        show (cyc n k ∅).Adj _ _
        rw [cyc_adj]
        exact ⟨hne, Or.inl ⟨j, hj, by simp [Lf], rfl⟩⟩
      refine ⟨⟨_, hnd⟩, by simp only [E, mem_filter, mem_univ, true_and]; exact hmem, ?_⟩
      obtain ⟨-, x, y, hz, hx, hy⟩ := cyc_empty_edge hk ⟨_, hnd⟩ hmem
      have := Sym2.eq_iff.mp hz
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hx, ← h1]
      · -- `x = scc j`, `y = j`: then `j = scc (scc j)`, impossible
        exfalso
        have e1 : (x : ℕ) = scc k j := by rw [← h2]
        have e2 : (y : ℕ) = j := by rw [← h1]
        rw [e1] at hx
        rw [e2, ← hx] at hy
        exact scc_scc_ne hk hj hy.symm
  rw [← card_image_of_injOn hinj, himg, card_range]

/-! ## The cube lower bound -/

theorem cyc_nu {k : ℕ} (hk : 3 ≤ k) (hkn : 2 * k ≤ n) (S : Finset ℕ) (hS : S ⊆ range k) :
    nuCount (cyc n k S) = k + S.card := by
  have h1 := cyc_iso (n := n) hk le_rfl (by omega) S hS
  have h2 := cyc_iso_empty (n := n) hk (by omega)
  have h3 := nuCount_add_isoCount (cyc n k S)
  have h4 : S.card ≤ k := by simpa using card_le_card hS
  omega

/-- A fooling pair for `[m(G) = m and f(G)]` is one for `f` living on the slice `m`. -/
theorem fooling_of_slice_and {f : SimpleGraph (Fin n) → Prop} {m c : ℕ}
    {ρ : SimpleGraph (Fin n) → ℝ} (hρ : IsFooling (fun G => ecount G = m ∧ f G) c ρ) :
    IsFooling f c ρ ∧ ∀ G, ρ G ≠ 0 → ecount G = m := by
  obtain ⟨m', hm'⟩ := hρ.slice
  have hsum := sum_eq_zero_of_orthAt_zero (hρ.orth 0 (Nat.zero_le _))
  obtain ⟨G0, hG0⟩ := hρ.ne
  have hpos : ∃ G, 0 < ρ G := by
    by_contra h
    push Not at h
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun G _ => h G)).mp hsum
    exact hG0 (hz G0 (mem_univ _))
  obtain ⟨Gp, hGp⟩ := hpos
  have hmm : m' = m := by rw [← hm' Gp hGp.ne', (hρ.pos Gp hGp).1]
  subst hmm
  refine ⟨⟨hρ.ne, hρ.slice, fun G h => (hρ.pos G h).2, fun G h hf => hρ.neg G h
    ⟨hm' G h.ne, hf⟩, hρ.orth⟩, hm'⟩

/-- The split-cycle fooling pair for any property that is `[ν odd]` on the slice `m = K`. -/
theorem spo_cube_fooling {K : ℕ} (hK : 3 ≤ K) (hn : 2 * K ≤ n) (f : SimpleGraph (Fin n) → Prop)
    (hf : ∀ G, ecount G = K → (f G ↔ Odd (nuCount G))) :
    ∃ ρ, IsFooling f (K - 1) ρ ∧ ∀ G, ρ G ≠ 0 → ecount G = K := by
  have hec : ∀ S ⊆ range K, ecount (cyc n K S) = K := fun S hS => by
    rw [cyc_ecount hK le_rfl (by omega) S hS, cyc_ecount_empty hK (by omega)]
  obtain ⟨ρ, hρ⟩ := cube_fooling (fun G => ecount G = K ∧ f G) K (by omega) (cyc n K) (cunit K)
    (fun S hS i hi hiS => cyc_locEq hK le_rfl (by omega) hS (mem_range.mp hi) hiS)
    K hec K (fun S hS => by
      simp only [hec S hS, true_and]
      rw [hf _ (hec S hS), cyc_nu hK hn S hS, add_comm])
  exact ⟨ρ, fooling_of_slice_and hρ⟩

/-- **The cube lower bound (step X1.1; `thm:H2`, support part).** For `K ≥ 3` and `n ≥ 2K`,
every symmetric circuit that computes a property equal to `[ν odd]` on the `K`-edge slice (in
particular `SPO_{n,K}`) has a bottom vector with no support of size `< K`. -/
theorem nuOdd_support_lower {K : ℕ} (hK : 3 ≤ K) (hn : 2 * K ≤ n)
    (f : SimpleGraph (Fin n) → Prop) (hf : ∀ G, ecount G = K → (f G ↔ Odd (nuCount G)))
    (C : Circuit n) (hs : C.Symmetric) (hc : C.Computes f) :
    ∃ j, ∀ S, IsSupport (C.a j) S → K ≤ S.card := by
  obtain ⟨ρ, hρ, -⟩ := spo_cube_fooling hK hn f hf
  obtain ⟨j, hj⟩ := support_gt_of_fooling hρ C hs hc
  exact ⟨j, fun S hS => by have := hj S hS; omega⟩

theorem SPO_slice {K m : ℕ} (hm : m ≤ K) (G : SimpleGraph (Fin n)) (hG : ecount G = m) :
    SPO K G ↔ Odd (nuCount G) := by
  unfold SPO; rw [hG]; simp [hm]

theorem spo_support_lower {K : ℕ} (hK : 3 ≤ K) (hn : 2 * K ≤ n) (C : Circuit n)
    (hs : C.Symmetric) (hc : C.Computes (SPO (n := n) K)) :
    ∃ j, ∀ S, IsSupport (C.a j) S → K ≤ S.card :=
  nuOdd_support_lower hK hn _ (fun G hG => SPO_slice le_rfl G hG) C hs hc

/-! ## The least support on one edge-count slice -/

/-- `C` computes `f` on every graph with exactly `m` edges. -/
def Circuit.ComputesOn (C : Circuit n) (f : SimpleGraph (Fin n) → Prop) (m : ℕ) : Prop :=
  ∀ G, ecount G = m → (C.Accepts G ↔ f G)

/-- Some symmetric circuit computes `f` on the slice `m` with every bottom vector having a
support of size at most `c`. -/
def LevelOKSlice (f : SimpleGraph (Fin n) → Prop) (m c : ℕ) : Prop :=
  ∃ C : Circuit n, C.Symmetric ∧ C.ComputesOn f m ∧
    ∀ j, ∃ S : Finset (Fin n), IsSupport (C.a j) S ∧ S.card ≤ c

/-- The least support level needed on the slice of `m`-edge graphs. -/
noncomputable def cstarSlice (f : SimpleGraph (Fin n) → Prop) (m : ℕ) : ℕ :=
  sInf {c | LevelOKSlice f m c}

theorem levelOKSlice_of_levelOK {f : SimpleGraph (Fin n) → Prop} {c : ℕ} (h : LevelOK f c)
    (m : ℕ) : LevelOKSlice f m c := by
  obtain ⟨C, hs, hc, hS⟩ := h
  exact ⟨C, hs, fun G _ => hc G, hS⟩

/-- Lemma E (i) ⇒ (iii) on one slice: a fooling pair living on the slice `m` defeats every
symmetric circuit that is correct on that slice. -/
theorem support_gt_of_fooling_slice {f : SimpleGraph (Fin n) → Prop} {c m : ℕ}
    {ρ : SimpleGraph (Fin n) → ℝ} (hρ : IsFooling f c ρ) (hm : ∀ G, ρ G ≠ 0 → ecount G = m)
    (C : Circuit n) (hsym : C.Symmetric) (hC : C.ComputesOn f m) :
    ∃ j, ∀ S, IsSupport (C.a j) S → c < S.card := by
  classical
  let f' : SimpleGraph (Fin n) → Prop := fun G => if ecount G = m then f G else C.Accepts G
  have hρ' : IsFooling f' c ρ := ⟨hρ.ne, hρ.slice,
    fun G h => by simp only [f', if_pos (hm G h.ne')]; exact hρ.pos G h,
    fun G h => by simp only [f', if_pos (hm G h.ne)]; exact hρ.neg G h, hρ.orth⟩
  have hC' : C.Computes f' := by
    intro G
    by_cases h : ecount G = m
    · simp only [f', if_pos h]; exact hC G h
    · simp only [f', if_neg h]
  exact support_gt_of_fooling hρ' C hsym hC'

/-- Slice lower bound: for `3 ≤ m` and `n ≥ 2m`, every symmetric circuit correct on the slice
`m` for a property that is `[ν odd]` there has a bottom vector with no support of size `< m`. -/
theorem nuOdd_slice_support_lower {m : ℕ} (hm : 3 ≤ m) (hn : 2 * m ≤ n)
    (f : SimpleGraph (Fin n) → Prop) (hf : ∀ G, ecount G = m → (f G ↔ Odd (nuCount G)))
    (C : Circuit n) (hs : C.Symmetric) (hc : C.ComputesOn f m) :
    ∃ j, ∀ S, IsSupport (C.a j) S → m ≤ S.card := by
  obtain ⟨ρ, hρ, hsl⟩ := spo_cube_fooling hm hn f hf
  obtain ⟨j, hj⟩ := support_gt_of_fooling_slice hρ hsl C hs hc
  exact ⟨j, fun S hS => by have := hj S hS; omega⟩

end SymmetricThresholdCircuits
