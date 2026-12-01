import SymmetricThresholdCircuits.Cube
import SymmetricThresholdCircuits.Family

/-!
# Theorem K2a: `c*(⊕ISO_n) = ⌊n/2⌋` for every `n ≥ 5`, and `c*(⊕ISO_4) = 1`

Long version: Proposition `prop:U`, Theorem `thm:K2a` (with Lemma `lem:E`,
Lemma `lem:S`, Corollary `cor:cube`).

* **Upper bound (`prop:U`), by a different and shorter route than the paper's.** Proposition
  D(1)'s circuit (`isoCircuit`, `ExplicitIsolatedCircuit.lean`) has one gate per nonempty `U ⊆ V`, with weight
  `−1` on the edges meeting `U`. That vector is fixed by every permutation preserving `U`
  setwise, so both `U` and `V ∖ U` are supports, and one of them has at most `⌊n/2⌋` vertices.
  Hence `c*(⊕ISO_n) ≤ ⌊n/2⌋` for every `n` (`cstar_ISO_le`). The paper's interpolation
  construction and Lemma E (ii) ⇒ (i) are not needed.
* **`n = 4` upper bound `c* ≤ 1`.** An explicit circuit (`circ4`): one gate per vertex `v`,
  `[m(G) − 7·d_G(v) ≥ 2]` (fires iff `v` is isolated and `G` has at least two edges), top
  weights `1`, top threshold `1`. Each gate has the support `{v}`. (The paper cites a
  linear-programming computation for this value; the Lean proof does not use it.)
* **Lower bounds**, by Corollary `cor:cube` (`cube_fooling`) on the cycle family: the cycle
  `C_k` on vertices `0…k−1`, with vertices `i ∈ S ⊆ {0,…,r−1}` split (edge `{i, i+1}` moved to
  the copy `k + i`), the remaining vertices isolated. `n ≥ 6`: `k = r = ⌊n/2⌋`; `n = 5`: `k = 3`,
  `r = 2` (the paper's `K₃` with two vertices split); `n = 4`: `k = 3`, `r = 1`.
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n : ℕ}

/-! ## Upper bound for every `n`: Proposition D(1)'s gates have supports of size ≤ ⌊n/2⌋ -/

theorem map_eq_of_fix (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (h : ∀ v ∈ U, π v = v) :
    U.map π.toEmbedding = U := by
  ext x
  simp only [mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [h u hu]; exact hu
  · intro hx
    exact ⟨x, hx, h x hx⟩

theorem map_eq_of_fix_compl (π : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    (h : ∀ v ∈ Uᶜ, π v = v) : U.map π.toEmbedding = U := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    by_contra hnot
    have hfix := h (π u) (by simpa using hnot)
    simp only [Equiv.coe_toEmbedding] at hfix hnot
    have : π u = u := π.injective hfix
    exact hnot (by rw [this]; exact hu)
  · rw [card_map]

theorem isSupport_isoWt (U : Finset (Fin n)) : IsSupport (isoWt U) U := by
  intro π hπ
  rw [← isoWt_map, map_eq_of_fix π U hπ]

theorem isSupport_isoWt_compl (U : Finset (Fin n)) : IsSupport (isoWt U) Uᶜ := by
  intro π hπ
  rw [← isoWt_map, map_eq_of_fix_compl π U hπ]

/-- **Proposition `prop:U`**: `c*(⊕ISO_n) ≤ ⌊n/2⌋` for every `n`. -/
theorem levelOK_ISO_half : LevelOK (ParityISO (n := n)) (n / 2) := by
  refine ⟨isoCircuit n, isoCircuit_symmetric n, isoCircuit_computes n, fun j => ?_⟩
  set U := ((neEquiv n).symm j).1
  show ∃ S, IsSupport (isoWt U) S ∧ S.card ≤ n / 2
  by_cases hU : U.card ≤ n / 2
  · exact ⟨U, isSupport_isoWt U, hU⟩
  · refine ⟨Uᶜ, isSupport_isoWt_compl U, ?_⟩
    rw [card_compl, Fintype.card_fin]
    omega

theorem cstar_ISO_le : cstar (ParityISO (n := n)) ≤ n / 2 := cstar_le levelOK_ISO_half

/-! ## `n = 4`: a circuit whose gates have supports of size 1 -/

/-- `a_v(e) = 1 − 7·[v ∈ e]`. -/
noncomputable def wt4 (v : Fin n) : Wt n := by
  classical exact fun e => if v ∈ e.1 then -6 else 1

theorem mem_smul_edge (π : Equiv.Perm (Fin n)) (v : Fin n) (e : Edge n) :
    v ∈ (π⁻¹ • e).1 ↔ π v ∈ e.1 := by
  rw [smul_edge_val, Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [← h]; simpa using ha
  · intro h
    exact ⟨π v, h, by simp⟩

theorem wt4_smul (π : Equiv.Perm (Fin n)) (v : Fin n) : π • wt4 v = wt4 (π v) := by
  classical
  funext e
  rw [smul_wt_apply]
  unfold wt4
  by_cases h : π v ∈ e.1
  · rw [ite_eq_left ((mem_smul_edge π v e).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((mem_smul_edge π v e).mp h')), ite_eq_right h]

theorem dot_wt4 (v : Fin n) (G : SimpleGraph (Fin n)) :
    dot (wt4 v) G = (ecount G : ℝ) - 7 * deg G v := by
  classical
  have h := dot_pairs (wt4 v) G
  have hterm : ∀ u w, abar (wt4 v) s(u, w) * adjR G u w =
      adjR G u w - 7 * ((if u = v then adjR G u w else 0) +
        (if w = v then adjR G u w else 0)) := by
    intro u w
    by_cases huw : u = w
    · subst huw; simp [adjR_self]
    · have hnd : ¬ (s(u, w)).IsDiag := by simpa using huw
      simp only [abar, dif_neg hnd, wt4]
      by_cases hu : u = v
      · subst hu
        have hw : ¬ w = u := fun h => huw h.symm
        simp [hw]; ring
      · by_cases hw : w = v
        · subst hw
          simp [hu]; ring
        · have : ¬ v ∈ s(u, w) := by
            rw [Sym2.mem_iff]; rintro (h | h)
            · exact hu h.symm
            · exact hw h.symm
          simp [this, hu, hw]
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_ite_eq', mem_univ, ite_true] at h
  have hA : (∑ x, ∑ y, if x = v then adjR G x y else 0) = ∑ y, adjR G v y := by
    rw [Finset.sum_comm]
    simp
  rw [hA] at h
  have h1 := ecount_pairs G
  have h2 := deg_sum G v
  have h3 : ∑ u, adjR G u v = ∑ u, adjR G v u := by
    refine Finset.sum_congr rfl (fun u _ => adjR_comm G u v)
  linarith

/-- One gate per vertex: `[m(G) − 7 d_G(v) ≥ 2]`. -/
noncomputable def circ4 (n : ℕ) : Circuit n where
  s := n
  a v := wt4 v
  θ _ := 2
  w _ := 1
  θtop := 1

theorem circ4_symmetric (n : ℕ) : (circ4 n).Symmetric := by
  intro π
  refine ⟨π, fun j => ⟨(wt4_smul π j).symm, rfl, rfl⟩⟩

theorem isSupport_wt4 (v : Fin n) : IsSupport (wt4 v) {v} := by
  intro π hπ
  rw [wt4_smul, hπ v (mem_singleton_self v)]

theorem deg_eq_zero_iff (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg G v = 0 ↔ ∀ u, ¬ G.Adj v u := by
  classical
  unfold deg
  rw [card_eq_zero, filter_eq_empty_iff]
  simp

theorem ecount_le_four (G : SimpleGraph (Fin 4)) : ecount G ≤ 6 := by
  classical
  have : ecount G ≤ Fintype.card (Edge 4) := by
    unfold ecount; exact card_filter_le _ _
  rw [card_edge, show Nat.choose 4 2 = 6 by decide] at this
  exact this

/-- Handshake, from `ecount_pairs` and `deg_sum`. -/
theorem sum_deg (G : SimpleGraph (Fin n)) : ∑ v, deg G v = 2 * ecount G := by
  have h1 := ecount_pairs G
  have h2 : ∑ u, (deg G u : ℝ) = ∑ u, ∑ v, adjR G u v :=
    Finset.sum_congr rfl (fun u _ => deg_sum G u)
  exact_mod_cast (h2.trans h1.symm)

/-- A vertex's neighbours are non-isolated vertices other than itself. -/
theorem deg_le_active (G : SimpleGraph (Fin n)) (x : Fin n) :
    deg G x ≤ (univ.filter fun y => y ≠ x ∧ deg G y ≠ 0).card := by
  classical
  unfold deg
  apply card_le_card
  intro y hy
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  refine ⟨fun h => G.loopless.irrefl x (h ▸ hy), ?_⟩
  intro h0
  exact (deg_eq_zero_iff G y).mp h0 x hy.symm

theorem arith4 (d : Fin 4 → ℕ) (m : ℕ) (hs : ∑ v, d v = 2 * m)
    (hb : ∀ x, d x ≤ (univ.filter fun y => y ≠ x ∧ d y ≠ 0).card) :
    Odd (univ.filter fun v => d v = 0).card ↔
      (2 ≤ m ∧ 1 ≤ (univ.filter fun v => d v = 0).card) := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  simp only [card_filter, Fin.sum_univ_four] at hs h0 h1 h2 h3 ⊢
  rw [Nat.odd_iff]
  by_cases a0 : d 0 = 0 <;> by_cases a1 : d 1 = 0 <;> by_cases a2 : d 2 = 0 <;>
    by_cases a3 : d 3 = 0 <;> simp_all (config := { decide := true }) <;> omega

theorem circ4_computes : (circ4 4).Computes ParityISO := by
  classical
  intro G
  have hm := ecount_le_four G
  have hgate : ∀ v : Fin 4, gate (wt4 v) 2 G = if deg G v = 0 ∧ 2 ≤ ecount G then 1 else 0 := by
    intro v
    have h6 : (ecount G : ℝ) ≤ 6 := by exact_mod_cast hm
    have key : ((2 : ℝ) ≤ (ecount G : ℝ) - 7 * (deg G v : ℝ)) ↔
        (deg G v = 0 ∧ 2 ≤ ecount G) := by
      constructor
      · intro h
        have hd : deg G v = 0 := by
          by_contra hd
          have : (1 : ℝ) ≤ deg G v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
          linarith
        refine ⟨hd, ?_⟩
        rw [hd] at h
        push_cast at h
        exact_mod_cast (by linarith : (2 : ℝ) ≤ ecount G)
      · rintro ⟨hd, h2⟩
        rw [hd]
        have : (2 : ℝ) ≤ ecount G := by exact_mod_cast h2
        push_cast
        linarith
    unfold gate
    rw [dot_wt4]
    by_cases h : deg G v = 0 ∧ 2 ≤ ecount G
    · rw [ite_eq_left (key.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (key.mp h')), ite_eq_right h]
  have hL : (circ4 4).L G = ((univ.filter fun v => deg G v = 0 ∧ 2 ≤ ecount G).card : ℝ) := by
    unfold Circuit.L
    simp only [circ4, one_mul]
    rw [Finset.sum_congr rfl (fun v _ => hgate v), Finset.sum_boole]
    congr 1
  have hiso : isoCount G = (univ.filter fun v => deg G v = 0).card := by
    unfold isoCount
    congr 1
    ext v
    simp [deg_eq_zero_iff]
  unfold Circuit.Accepts ParityISO
  rw [hL, hiso, arith4 (fun v => deg G v) (ecount G) (sum_deg G) (deg_le_active G)]
  show (1 : ℝ) ≤ _ ↔ _
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Nat.cast_le]
  by_cases h2 : 2 ≤ ecount G
  · simp [h2]
  · simp [h2]

theorem levelOK_ISO_four : LevelOK (ParityISO (n := 4)) 1 :=
  ⟨circ4 4, circ4_symmetric 4, circ4_computes, fun v => by
    refine ⟨{(show Fin 4 from v)}, isSupport_wt4 (show Fin 4 from v), ?_⟩
    exact (Finset.card_singleton _).le⟩

/-! ## Lower bounds: the cycle with split vertices -/

/-- Successor on the cycle `0 → 1 → ⋯ → k−1 → 0`. -/
def scc (k i : ℕ) : ℕ := if i + 1 = k then 0 else i + 1

/-- The vertex carrying edge `{i, i+1}` at its `i` end: `k + i` if `i` is split. -/
def Lf (k : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ := if i ∈ S then k + i else i

/-- `x` carries the `i`-end and `y` the `(i+1)`-end of the cycle edge `i`. -/
def CR (k : ℕ) (S : Finset ℕ) (x y : Fin n) : Prop :=
  ∃ j, j < k ∧ x.val = Lf k S j ∧ y.val = scc k j

/-- The cycle `C_k` with the vertices in `S` split, padded to `n` vertices. -/
def cyc (n k : ℕ) (S : Finset ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel (CR k S)

theorem scc_lt {k i : ℕ} (h : i < k) : scc k i < k := by unfold scc; split_ifs <;> omega

theorem scc_inj {k i j : ℕ} (hi : i < k) (hj : j < k) (h : scc k i = scc k j) : i = j := by
  unfold scc at h; split_ifs at h <;> omega

theorem scc_ne {k i : ℕ} (hk : 2 ≤ k) (h : i < k) : scc k i ≠ i := by
  unfold scc; split_ifs <;> omega

theorem scc_scc_ne {k i : ℕ} (hk : 3 ≤ k) (h : i < k) : scc k (scc k i) ≠ i := by
  unfold scc; split_ifs <;> omega

theorem exists_pred {k i : ℕ} (h : i < k) : ∃ j, j < k ∧ scc k j = i := by
  by_cases h0 : i = 0
  · exact ⟨k - 1, by omega, by unfold scc; split_ifs <;> omega⟩
  · exact ⟨i - 1, by omega, by unfold scc; split_ifs <;> omega⟩

theorem Lf_cases (k : ℕ) (S : Finset ℕ) (j : ℕ) :
    (j ∈ S ∧ Lf k S j = k + j) ∨ (j ∉ S ∧ Lf k S j = j) := by
  unfold Lf; by_cases h : j ∈ S <;> simp [h]

theorem Lf_insert {k i0 j : ℕ} (S : Finset ℕ) :
    Lf k (insert i0 S) j = if j = i0 then k + i0 else Lf k S j := by
  unfold Lf
  by_cases h : j = i0
  · subst h; simp
  · simp [h]

theorem CR_insert {k i0 : ℕ} {S : Finset ℕ} (hi0 : i0 ∉ S) (hk : i0 < k) (x y : Fin n) :
    CR k (insert i0 S) x y ↔
      (CR k S x y ∧ ¬ (x.val = i0 ∧ y.val = scc k i0)) ∨
        (x.val = k + i0 ∧ y.val = scc k i0) := by
  have hL0 : Lf k S i0 = i0 := by unfold Lf; simp [hi0]
  constructor
  · rintro ⟨j, hj, hx, hy⟩
    rw [Lf_insert] at hx
    by_cases hji : j = i0
    · subst hji
      rw [if_pos rfl] at hx
      exact Or.inr ⟨hx, hy⟩
    · rw [if_neg hji] at hx
      refine Or.inl ⟨⟨j, hj, hx, hy⟩, ?_⟩
      rintro ⟨-, h2⟩
      exact hji (scc_inj hj hk (hy.symm.trans h2))
  · rintro (⟨⟨j, hj, hx, hy⟩, hn⟩ | ⟨hx, hy⟩)
    · have hji : j ≠ i0 := by
        rintro rfl
        exact hn ⟨hx.trans hL0, hy⟩
      exact ⟨j, hj, by rw [Lf_insert, if_neg hji]; exact hx, hy⟩
    · exact ⟨i0, hk, by rw [Lf_insert, if_pos rfl]; exact hx, hy⟩

theorem cyc_adj (k : ℕ) (S : Finset ℕ) (x y : Fin n) :
    (cyc n k S).Adj x y ↔ x ≠ y ∧ (CR k S x y ∨ CR k S y x) :=
  SimpleGraph.fromRel_adj _ _ _

/-- One split is a `Move`: edge `{i₀, i₀+1}` gets its `i₀` end moved to the copy `k + i₀`. -/
theorem cyc_move {k r i0 : ℕ} {S : Finset ℕ} (hk : 3 ≤ k) (hrk : r ≤ k) (hkr : k + r ≤ n)
    (hS : S ⊆ range r) (hi0 : i0 < r) (hi0S : i0 ∉ S) :
    Move (cyc n k S) (cyc n k (insert i0 S)) ⟨i0, by omega⟩ ⟨k + i0, by omega⟩
      ⟨scc k i0, by have := scc_lt (show i0 < k by omega); omega⟩ := by
  have hik : i0 < k := by omega
  have hsl := scc_lt hik
  have hsn := scc_ne (by omega : 2 ≤ k) hik
  have hL0 : Lf k S i0 = i0 := by unfold Lf; simp [hi0S]
  have hSr : ∀ j ∈ S, j < r := fun j hj => mem_range.mp (hS hj)
  -- `CR` cannot run from `scc i₀` back to `i₀`
  have hback : ∀ x y : Fin n, x.val = scc k i0 → y.val = i0 → ¬ CR k S x y := by
    rintro x y hx hy ⟨j, hj, hxj, hyj⟩
    have hji : scc k j = i0 := hyj ▸ hy ▸ rfl
    rcases Lf_cases k S j with ⟨_, hL⟩ | ⟨_, hL⟩
    · omega
    · have : j = scc k i0 := by omega
      exact scc_scc_ne hk hik (by rw [← this]; exact hji)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.ext_iff]; omega
  · simp [Fin.ext_iff]; exact hsn
  · simp [Fin.ext_iff]; omega
  · rw [cyc_adj]
    refine ⟨by simp [Fin.ext_iff]; exact hsn.symm, Or.inl ⟨i0, hik, hL0.symm, rfl⟩⟩
  · intro w
    rw [cyc_adj]
    rintro ⟨-, ⟨j, hj, hx, -⟩ | ⟨j, hj, -, hy⟩⟩
    · simp only at hx
      rcases Lf_cases k S j with ⟨hjS, hL⟩ | ⟨_, hL⟩
      · have : j = i0 := by omega
        exact hi0S (this ▸ hjS)
      · omega
    · simp only at hy
      have := scc_lt hj
      omega
  · obtain ⟨jp, hjp, hjps⟩ := exists_pred hik
    have hlt : Lf k S jp < n := by
      rcases Lf_cases k S jp with ⟨hjS, hL⟩ | ⟨_, hL⟩
      · have := hSr jp hjS; omega
      · omega
    have hjpi : jp ≠ i0 := fun h => scc_ne (by omega : 2 ≤ k) hjp (hjps.trans h.symm)
    refine ⟨⟨Lf k S jp, hlt⟩, ?_, ?_⟩
    · simp only [ne_eq, Fin.ext_iff]
      rcases Lf_cases k S jp with ⟨_, hL⟩ | ⟨_, hL⟩
      · omega
      · rw [hL]
        intro h
        exact scc_scc_ne hk hik (by rw [← h, hjps])
    · rw [cyc_adj]
      refine ⟨?_, Or.inr ⟨jp, hjp, rfl, hjps.symm⟩⟩
      simp only [ne_eq, Fin.ext_iff]
      rcases Lf_cases k S jp with ⟨_, hL⟩ | ⟨_, hL⟩
      · omega
      · omega
  · intro x y
    rw [cyc_adj, cyc_adj, CR_insert hi0S hik, CR_insert hi0S hik, Sym2.eq_iff, Sym2.eq_iff]
    simp only [Fin.ext_iff]
    have f1 := hback x y
    have f2 := hback y x
    have f3 : x.val = k + i0 → y.val = scc k i0 → x ≠ y := by
      intro h1 h2 h; rw [h] at h1; omega
    have f4 : x.val = scc k i0 → y.val = k + i0 → x ≠ y := by
      intro h1 h2 h; rw [h] at h1; omega
    have f5 : x.val = i0 → y.val = scc k i0 → x ≠ y := by
      intro h1 h2 h; rw [h] at h1; omega
    constructor
    · rintro ⟨hne, (⟨h, hn⟩ | ⟨h1, h2⟩) | (⟨h, hn⟩ | ⟨h1, h2⟩)⟩
      · left
        refine ⟨⟨hne, Or.inl h⟩, ?_⟩
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hn ⟨h1, h2⟩
        · exact f1 h1 h2 h
      · right; left; exact ⟨h1, h2⟩
      · left
        refine ⟨⟨hne, Or.inr h⟩, ?_⟩
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact f2 h2 h1 h
        · exact hn ⟨h2, h1⟩
      · right; right; exact ⟨h2, h1⟩
    · rintro (⟨⟨hne, h | h⟩, hn⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨hne, Or.inl (Or.inl ⟨h, fun h' => hn (Or.inl h')⟩)⟩
      · exact ⟨hne, Or.inr (Or.inl ⟨h, fun h' => hn (Or.inr ⟨h'.2, h'.1⟩)⟩)⟩
      · exact ⟨f3 h1 h2, Or.inl (Or.inr ⟨h1, h2⟩)⟩
      · exact ⟨f4 h1 h2, Or.inr (Or.inr ⟨h2, h1⟩)⟩

/-- The unit of a vertex: `v` for `v < k`, `v − k` for the copies (and the padding, whose unit
is `≥ r`). -/
def cunit (k : ℕ) (v : Fin n) : ℕ := if v.val < k then v.val else v.val - k

theorem cyc_locEq {k r i0 : ℕ} {S : Finset ℕ} (hk : 3 ≤ k) (hrk : r ≤ k) (hkr : k + r ≤ n)
    (hS : S ⊆ range r) (hi0 : i0 < r) (hi0S : i0 ∉ S) :
    LocEq (cyc n k S) (cyc n k (insert i0 S)) (fun v => cunit k v ≠ i0) := by
  have hM := cyc_move (n := n) hk hrk hkr hS hi0 hi0S
  have h := hM.locEq
  have hX : ∀ v : Fin n, cunit k v ≠ i0 → (v ≠ ⟨i0, by omega⟩ ∧ v ≠ ⟨k + i0, by omega⟩) := by
    intro v hv
    unfold cunit at hv
    constructor <;> intro h' <;> subst h' <;> simp at hv <;> (try split_ifs at hv) <;> omega
  exact ⟨fun x y hx hy => h.1 x y (hX x hx) (hX y hy), fun v hv => h.2 v (hX v hv)⟩

theorem cyc_ecount {k r : ℕ} (hk : 3 ≤ k) (hrk : r ≤ k) (hkr : k + r ≤ n) :
    ∀ S ⊆ range r, ecount (cyc n k S) = ecount (cyc n k ∅) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; rfl
  | insert i0 S hi0S ih =>
    intro hS
    have hS' : S ⊆ range r := (subset_insert _ _).trans hS
    have hi0 : i0 < r := mem_range.mp (hS (mem_insert_self _ _))
    rw [(cyc_move hk hrk hkr hS' hi0 hi0S).ecount_eq, ih hS']

theorem cyc_iso {k r : ℕ} (hk : 3 ≤ k) (hrk : r ≤ k) (hkr : k + r ≤ n) :
    ∀ S ⊆ range r, isoCount (cyc n k S) + S.card = isoCount (cyc n k ∅) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert i0 S hi0S ih =>
    intro hS
    have hS' : S ⊆ range r := (subset_insert _ _).trans hS
    have hi0 : i0 < r := mem_range.mp (hS (mem_insert_self _ _))
    have := (cyc_move hk hrk hkr hS' hi0 hi0S).isoCount_add_one
    rw [card_insert_of_notMem hi0S, ← ih hS']
    omega

theorem cyc_iso_empty {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) : isoCount (cyc n k ∅) = n - k := by
  classical
  have hv : ∀ v : Fin n, (∀ u, ¬ (cyc n k ∅).Adj v u) ↔ k ≤ v.val := by
    intro v
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have hs := scc_lt hlt
      refine h ⟨scc k v.val, by omega⟩ ?_
      rw [cyc_adj]
      refine ⟨?_, Or.inl ⟨v.val, hlt, by simp [Lf], rfl⟩⟩
      simp only [ne_eq, Fin.ext_iff]
      exact (scc_ne (by omega) hlt).symm
    · intro hle u
      rw [cyc_adj]
      rintro ⟨-, ⟨j, hj, hx, -⟩ | ⟨j, hj, -, hy⟩⟩
      · simp [Lf] at hx; omega
      · have := scc_lt hj; omega
  unfold isoCount
  rw [card_filter_fin _ (fun x => k ≤ x) hv]
  have : (range n).filter (fun x => k ≤ x) = Ico k n := by
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]

/-- **The cube lower bound for `⊕ISO`**: for `3 ≤ k`, `1 ≤ r ≤ k`, `k + r ≤ n`, every
symmetric circuit computing `⊕ISO_n` has a bottom vector with no support of size `< r`. -/
theorem iso_support_lower {k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (hrk : r ≤ k) (hkr : k + r ≤ n)
    (C : Circuit n) (hs : C.Symmetric) (hc : C.Computes ParityISO) :
    ∃ j, ∀ S, IsSupport (C.a j) S → r ≤ S.card := by
  obtain ⟨ρ, hρ⟩ := cube_fooling (ParityISO (n := n)) r hr (cyc n k) (cunit k)
    (fun S hS i hi hiS => cyc_locEq hk hrk hkr hS (mem_range.mp hi) hiS)
    (ecount (cyc n k ∅)) (cyc_ecount hk hrk hkr) (n - k) (by
      intro S hS
      have h1 := cyc_iso hk hrk hkr S hS
      have h2 := cyc_iso_empty (n := n) hk (by omega)
      have h3 : S.card ≤ r := by simpa using card_le_card hS
      unfold ParityISO
      rw [Nat.odd_iff, Nat.odd_iff]
      omega)
  obtain ⟨j, hj⟩ := support_gt_of_fooling hρ C hs hc
  exact ⟨j, fun S hS => by have := hj S hS; omega⟩

/-! ## Theorem K2a -/

/-- **Theorem `thm:K2a`, circuit form, `n ≥ 5`.** Some symmetric circuit computes `⊕ISO_n` with
every bottom vector supported on at most `⌊n/2⌋` vertices, and every symmetric circuit
computing `⊕ISO_n` has a bottom vector with no support of fewer than `⌊n/2⌋` vertices. -/
theorem thmK2a_circuits (hn : 5 ≤ n) :
    LevelOK (ParityISO (n := n)) (n / 2) ∧
      ∀ C : Circuit n, C.Symmetric → C.Computes ParityISO →
        ∃ j, ∀ S, IsSupport (C.a j) S → n / 2 ≤ S.card := by
  refine ⟨levelOK_ISO_half, fun C hs hc => ?_⟩
  by_cases h5 : n = 5
  · subst h5
    exact iso_support_lower (k := 3) (r := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) C hs hc
  · exact iso_support_lower (k := n / 2) (r := n / 2) (by omega) (by omega) le_rfl (by omega)
      C hs hc

/-- **Theorem `thm:K2a`**: `c*(⊕ISO_n) = ⌊n/2⌋` for every `n ≥ 5`. -/
theorem thmK2a (hn : 5 ≤ n) : cstar (ParityISO (n := n)) = n / 2 :=
  le_antisymm cstar_ISO_le (le_cstar ⟨_, levelOK_ISO_half⟩ (thmK2a_circuits hn).2)

/-- **Theorem `thm:K2a`, `n = 4`, circuit form.** -/
theorem thmK2a_four_circuits :
    LevelOK (ParityISO (n := 4)) 1 ∧
      ∀ C : Circuit 4, C.Symmetric → C.Computes ParityISO →
        ∃ j, ∀ S, IsSupport (C.a j) S → 1 ≤ S.card :=
  ⟨levelOK_ISO_four, fun C hs hc => iso_support_lower (k := 3) (r := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) C hs hc⟩

/-- **Theorem `thm:K2a`, `n = 4`**: `c*(⊕ISO_4) = 1`. -/
theorem thmK2a_four : cstar (ParityISO (n := 4)) = 1 :=
  le_antisymm (cstar_le levelOK_ISO_four)
    (le_cstar ⟨_, levelOK_ISO_four⟩ thmK2a_four_circuits.2)

end SymmetricThresholdCircuits
