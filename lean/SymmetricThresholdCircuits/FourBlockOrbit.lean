import SymmetricThresholdCircuits.Lemma4
import SymmetricThresholdCircuits.Guards

/-!
# A gate of `S_n`-orbit `≥ 4^{⌊n/4⌋}`, with no small-index theory

This is the Lean form of the orbit bound for blocks of four vertices.

**Statement** (`ps4b_ISO`, `ps4b_TRI`, `ps4b_COMP`): for every `n ≥ 4`, every `S_n`-symmetric
weighted THR∘THR circuit computing `⊕ISO_n` (resp. `⊕TRI_n`, `⊕COMP_n`) on all `n`-vertex
graphs has a bottom gate whose weight vector has `S_n`-orbit of size `≥ 4^{⌊n/4⌋}`; hence
`C.s ≥ 4^{⌊n/4⌋}` (`ps4b_size_*`).

The proof never uses the symmetry hypothesis for the orbit statement: `ps4b_of_family` holds
for every circuit (the block argument below). Symmetry is used only for
`C.s ≥ |orbit|` (Lemma 1.3, `Circuit.orbit_ncard_le`).

**Route in Lean.** `Γ = S₄^M` (`M = ⌊n/4⌋`) acts blockwise on the first `4M` vertices
(`blkHom`). The fooling pair is: a parity class `p` of subsets `A` of blocks, and a relabelling
`q ∈ Γ`, giving the graph `q • G_A`, where `G_A = hardR n A` has `K₃+K₁` on the blocks in `A`
and `K_{1,3}` on the others (both relabellings of each block graph are covered because `q` is
uniform on `Γ`). This is a product distribution with `D_i^0` = uniform relabelling of the
star and `D_i^1` = uniform relabelling of the triangle plus a vertex.
- Step 1 (`exists_block`): if `|S_n · a| < 4^M` then the stabiliser `H ≤ Γ` of `a` has
  a block `i₀` whose projection has index `≤ 3` in `S₄` (`index_pi`, `index_dvd_of_le`).
- The 4-vertex certificate (`sq_mem_of_index_le`): a subgroup of `S₄` of index `≤ 3` contains
  `g²` for every `g` with `g⁴ = 1`, in particular the double transposition `(0 1)(2 3)`
  (pigeonhole on cosets, `exists_pow_mem_of_index_ne_zero`). This replaces the listing
  "S₄, A₄, the three D₄" by the one property the certificate uses: all three contain the
  double transpositions. Then `a`, restricted to block `i₀`, takes equal values on the edges
  `{0,3}` and `{1,2}`, which are exactly the edges where the star (centre 0) and `K₃+K₁`
  (isolated vertex 3) differ (`dot_hardR_eq`). So `⟨a, x⟩` does not see block `i₀`'s type
  (step 2, here pointwise rather than in law).
- Step 3 (`tot_gate`, `ps4b_of_family`): flipping block `i₀` in `A`
  is a bijection between the two parity classes that keeps every such gate's value, so each
  gate has equal sums over the two classes, hence so does `L`; but `L ≥ θ*` on one class and
  `L < θ*` on the other. Contradiction.
- Parity of the targets on `q • G_A`: relabelling invariance (`Guards.lean`) and the block
  permutation of `Lemma4.lean` reduce to `hard n |A|` (fact 4.1, `Family.lean`).
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n : ℕ}

/-! ## The block group `Γ = S₄^M` and its action on the vertices -/

/-- `Γ = S₄^{⌊n/4⌋}`: one permutation of the four positions in each block. -/
abbrev BG (n : ℕ) := Fin (n / 4) → Equiv.Perm (Fin 4)

/-- Block `i`'s permutation acting on position `j` (identity off range). -/
def qN (q : BG n) (i j : ℕ) : ℕ :=
  if h : i < n / 4 ∧ j < 4 then (q ⟨i, h.1⟩ ⟨j, h.2⟩).val else j

theorem qN_lt (q : BG n) (i : ℕ) {j : ℕ} (hj : j < 4) : qN q i j < 4 := by
  unfold qN
  split_ifs
  · exact Fin.isLt _
  · exact hj

theorem qN_fin (q : BG n) (i : Fin (n / 4)) (j : Fin 4) : qN q i.val j.val = (q i j).val := by
  unfold qN
  rw [dif_pos ⟨i.isLt, j.isLt⟩]

theorem qN_one (i j : ℕ) : qN (1 : BG n) i j = j := by
  unfold qN
  split_ifs <;> simp

theorem qN_mul (q r : BG n) (i : ℕ) {j : ℕ} (hj : j < 4) :
    qN (q * r) i j = qN q i (qN r i j) := by
  by_cases hi : i < n / 4
  · have h1 := qN_fin r ⟨i, hi⟩ ⟨j, hj⟩
    have h2 := qN_fin q ⟨i, hi⟩ (r ⟨i, hi⟩ ⟨j, hj⟩)
    have h3 := qN_fin (q * r) ⟨i, hi⟩ ⟨j, hj⟩
    simp only at h1 h2 h3
    rw [h3, h1, h2]
    rfl
  · unfold qN
    simp [hi]

/-- The vertex map of `q ∈ Γ`, on labels. -/
def qvN (q : BG n) (x : ℕ) : ℕ :=
  if x < 4 * (n / 4) then 4 * (x / 4) + qN q (x / 4) (x % 4) else x

theorem qvN_lt (q : BG n) {x : ℕ} (hx : x < n) : qvN q x < n := by
  unfold qvN
  split_ifs with h
  · have := qN_lt q (x / 4) (Nat.mod_lt x (by norm_num : 0 < 4))
    omega
  · exact hx

theorem qvN_one (x : ℕ) : qvN (1 : BG n) x = x := by
  unfold qvN
  split_ifs
  · rw [qN_one]; omega
  · rfl

theorem qvN_mul (q r : BG n) (x : ℕ) : qvN (q * r) x = qvN q (qvN r x) := by
  by_cases h : x < 4 * (n / 4)
  · have hk := qN_lt r (x / 4) (Nat.mod_lt x (by norm_num : 0 < 4))
    have e1 : (4 * (x / 4) + qN r (x / 4) (x % 4)) / 4 = x / 4 := by omega
    have e2 : (4 * (x / 4) + qN r (x / 4) (x % 4)) % 4 = qN r (x / 4) (x % 4) := by omega
    have h' : 4 * (x / 4) + qN r (x / 4) (x % 4) < 4 * (n / 4) := by omega
    unfold qvN
    rw [if_pos h, if_pos h, if_pos h', e1, e2, qN_mul _ _ _ (Nat.mod_lt x (by norm_num))]
  · unfold qvN
    rw [if_neg h, if_neg h, if_neg h]

/-- The vertex permutation of `q ∈ Γ`. -/
def qPerm (q : BG n) : Equiv.Perm (Fin n) where
  toFun v := ⟨qvN q v.val, qvN_lt q v.isLt⟩
  invFun v := ⟨qvN q⁻¹ v.val, qvN_lt q⁻¹ v.isLt⟩
  left_inv v := Fin.ext (by
    change qvN q⁻¹ (qvN q v.val) = v.val
    rw [← qvN_mul, inv_mul_cancel, qvN_one])
  right_inv v := Fin.ext (by
    change qvN q (qvN q⁻¹ v.val) = v.val
    rw [← qvN_mul, mul_inv_cancel, qvN_one])

/-- `Γ → S_n`, blockwise. -/
def blkHom : BG n →* Equiv.Perm (Fin n) where
  toFun := qPerm
  map_one' := Equiv.ext fun v => Fin.ext (qvN_one v.val)
  map_mul' q r := Equiv.ext fun v => Fin.ext (qvN_mul q r v.val)

/-- Vertex `4i + j` (position `j` of block `i`). -/
def vtx (i : Fin (n / 4)) (j : ℕ) (hj : j < 4) : Fin n :=
  ⟨4 * i.val + j, by have := i.isLt; omega⟩

@[simp] theorem vtx_val (i : Fin (n / 4)) (j : ℕ) (hj : j < 4) :
    (vtx i j hj).val = 4 * i.val + j := rfl

theorem blkHom_vtx (q : BG n) (i : Fin (n / 4)) (j : ℕ) (hj : j < 4) :
    blkHom q (vtx i j hj) = vtx i (q i ⟨j, hj⟩).val (Fin.isLt _) := by
  apply Fin.ext
  change qvN q (4 * i.val + j) = 4 * i.val + (q i ⟨j, hj⟩).val
  have hi := i.isLt
  have e1 : (4 * i.val + j) / 4 = i.val := by omega
  have e2 : (4 * i.val + j) % 4 = j := by omega
  unfold qvN
  rw [if_pos (by omega), e1, e2]
  have := qN_fin q i ⟨j, hj⟩
  simp only at this
  rw [this]

/-! ## The 4-vertex certificate -/

/-- The 4-cycle `(0 2 1 3)`. -/
def g₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3

theorem g₀_pow_four : g₀ ^ 4 = 1 := by decide

/-- `g₀² = (0 1)(2 3)`: it maps the edge `{1,2}` to `{0,3}` (read through `(g₀²)⁻¹`). -/
theorem g₀_sq_inv_one : ((g₀ ^ 2)⁻¹ : Equiv.Perm (Fin 4)) ⟨1, by norm_num⟩ = ⟨0, by norm_num⟩ := by
  decide

theorem g₀_sq_inv_two : ((g₀ ^ 2)⁻¹ : Equiv.Perm (Fin 4)) ⟨2, by norm_num⟩ = ⟨3, by norm_num⟩ := by
  decide

/-- A subgroup of index `≤ 3` contains `g²` whenever `g⁴ = 1`. For `S₄` this puts every double
transposition (the square of a 4-cycle) in every subgroup of index `≤ 3`, which is what the
certificate "star versus triangle plus isolated vertex" needs. -/
theorem sq_mem_of_index_le {G : Type*} [Group G] [Finite G] (K : Subgroup G) (hK : K.index ≤ 3)
    (g : G) (hg : g ^ 4 = 1) : g ^ 2 ∈ K := by
  obtain ⟨k, hk0, hkle, hk⟩ := K.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite g
  have hk3 : k ≤ 3 := hkle.trans hK
  interval_cases k
  · rw [pow_two]
    rw [pow_one] at hk
    exact K.mul_mem hk hk
  · exact hk
  · have : g ^ 2 = (g ^ 3) ^ 2 := by
      rw [← pow_mul, show 3 * 2 = 4 + 2 from rfl, pow_add, hg, one_mul]
    rw [this]
    exact K.pow_mem hk 2

/-! ## Step 1: a block where the stabiliser projects onto a subgroup of index `≤ 3` -/

/-- The stabiliser of `a` in `Γ`. -/
def Hs (a : Wt n) : Subgroup (BG n) :=
  (MulAction.stabilizer (Equiv.Perm (Fin n)) a).comap blkHom

/-- Projection of a subgroup of `Γ` to block `i`. -/
def proj (H : Subgroup (BG n)) (i : Fin (n / 4)) : Subgroup (Equiv.Perm (Fin 4)) :=
  H.map (Pi.evalMonoidHom (fun _ : Fin (n / 4) => Equiv.Perm (Fin 4)) i)

theorem exists_block (a : Wt n)
    (ha : (MulAction.orbit (Equiv.Perm (Fin n)) a).ncard < 4 ^ (n / 4)) :
    ∃ i₀ : Fin (n / 4), (proj (Hs a) i₀).index ≤ 3 := by
  have h1 : (Hs a).index ≤ (MulAction.stabilizer (Equiv.Perm (Fin n)) a).index := by
    unfold Hs
    rw [Subgroup.index_comap, ← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top
      (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)
  rw [MulAction.index_stabilizer] at h1
  have hle : Hs a ≤ Subgroup.pi Set.univ (fun i => proj (Hs a) i) := by
    intro q hq
    rw [Subgroup.mem_pi]
    intro i _
    exact ⟨q, hq, rfl⟩
  have h3 := Subgroup.index_dvd_of_le hle
  rw [Subgroup.index_pi] at h3
  have h4 : ∏ i, (proj (Hs a) i).index ≤ (Hs a).index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) h3
  by_contra hcon
  have hall : ∀ i ∈ (univ : Finset (Fin (n / 4))), 4 ≤ (proj (Hs a) i).index := by
    intro i _
    by_contra h
    exact hcon ⟨i, by omega⟩
  have h5 := Finset.pow_card_le_prod univ (fun i => (proj (Hs a) i).index) 4 hall
  rw [Finset.card_univ, Fintype.card_fin] at h5
  omega

/-- `a` is invariant under some element of `Γ` acting on block `i₀` as `g²`, for every
`g ∈ S₄` with `g⁴ = 1`. Closed under relabelling by `Γ` (`blockInv_smul`). -/
def BlockInv (a : Wt n) (i₀ : Fin (n / 4)) : Prop :=
  ∀ g : Equiv.Perm (Fin 4), g ^ 4 = 1 → ∃ r : BG n, r i₀ = g ^ 2 ∧ blkHom r • a = a

theorem blockInv_of_index (a : Wt n) (i₀ : Fin (n / 4)) (h : (proj (Hs a) i₀).index ≤ 3) :
    BlockInv a i₀ := by
  intro g hg
  obtain ⟨r, hr, hri⟩ := sq_mem_of_index_le _ h g hg
  exact ⟨r, hri, hr⟩

theorem blockInv_smul (a : Wt n) (i₀ : Fin (n / 4)) (h : BlockInv a i₀) (q : BG n) :
    BlockInv ((blkHom q)⁻¹ • a) i₀ := by
  intro g hg
  set c := q i₀
  have hg' : (c * g * c⁻¹) ^ 4 = 1 := by rw [conj_pow, hg]; group
  obtain ⟨r, hr, hra⟩ := h (c * g * c⁻¹) hg'
  refine ⟨q⁻¹ * r * q, ?_, ?_⟩
  · simp only [Pi.mul_apply, Pi.inv_apply, hr, conj_pow]
    change c⁻¹ * (c * g ^ 2 * c⁻¹) * c = g ^ 2
    group
  · rw [map_mul, map_mul, map_inv, smul_smul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one,
      ← smul_smul, hra]

/-! ## The edges where the star and `K₃+K₁` differ, and PS-3 step 3.4 -/

/-- The edge `{4i, 4i+3}` (in the star centred at position 0, not in `K₃+K₁`). -/
def e03 (i : Fin (n / 4)) : Edge n :=
  ⟨s(vtx i 0 (by norm_num), vtx i 3 (by norm_num)), by
    rw [Sym2.mk_isDiag_iff]
    intro h
    have := congrArg Fin.val h
    simp at this⟩

/-- The edge `{4i+1, 4i+2}` (in `K₃+K₁`, not in the star). -/
def e12 (i : Fin (n / 4)) : Edge n :=
  ⟨s(vtx i 1 (by norm_num), vtx i 2 (by norm_num)), by
    rw [Sym2.mk_isDiag_iff]
    intro h
    have := congrArg Fin.val h
    simp at this⟩

open scoped Classical in
theorem ind_mk (G : SimpleGraph (Fin n)) (u v : Fin n) (h : ¬ (s(u, v)).IsDiag) :
    ind G ⟨s(u, v), h⟩ = if G.Adj u v then 1 else 0 := by
  classical
  unfold ind
  simp only [SimpleGraph.mem_edgeSet]

/-- Off the two edges `{0,3}`, `{1,2}` of block `i`, flipping block `i` from the star to
`K₃+K₁` changes no adjacency. -/
theorem hardR_adj_flip {A A' : Finset ℕ} (i : Fin (n / 4))
    (hA : ∀ b, b ≠ i.val → (b ∈ A ↔ b ∈ A')) (hi : i.val ∉ A) (hi' : i.val ∈ A')
    (u v : Fin n) (h1 : ¬ s(u, v) = s(vtx i 0 (by norm_num), vtx i 3 (by norm_num)))
    (h2 : ¬ s(u, v) = s(vtx i 1 (by norm_num), vtx i 2 (by norm_num))) :
    (hardR n A).Adj u v ↔ (hardR n A').Adj u v := by
  rw [Sym2.eq_iff] at h1 h2
  simp only [Fin.ext_iff, vtx_val] at h1 h2
  show HR n A u.val v.val ↔ HR n A' u.val v.val
  unfold HR
  by_cases hb : u.val / 4 = i.val
  · rw [hb]
    simp only [hi, hi', false_and, true_and, false_or, not_true_eq_false, not_false_eq_true,
      or_false]
    have := i.isLt
    constructor <;> intro h <;> omega
  · rw [hA _ hb]

theorem ind_e03 (A : Finset ℕ) (i : Fin (n / 4)) :
    ind (hardR n A) (e03 i) = if i.val ∈ A then 0 else 1 := by
  unfold e03
  rw [ind_mk]
  have hi := i.isLt
  by_cases h : i.val ∈ A
  · rw [if_neg, if_pos h]
    show ¬ HR n A (4 * i.val + 0) (4 * i.val + 3)
    unfold HR
    have e1 : (4 * i.val + 0) / 4 = i.val := by omega
    rw [e1]
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
    omega
  · rw [if_pos, if_neg h]
    show HR n A (4 * i.val + 0) (4 * i.val + 3)
    unfold HR
    have e1 : (4 * i.val + 0) / 4 = i.val := by omega
    rw [e1]
    simp only [h, false_and, false_or, not_false_eq_true, true_and]
    omega

theorem ind_e12 (A : Finset ℕ) (i : Fin (n / 4)) :
    ind (hardR n A) (e12 i) = if i.val ∈ A then 1 else 0 := by
  unfold e12
  rw [ind_mk]
  have hi := i.isLt
  by_cases h : i.val ∈ A
  · rw [if_pos, if_pos h]
    show HR n A (4 * i.val + 1) (4 * i.val + 2)
    unfold HR
    have e1 : (4 * i.val + 1) / 4 = i.val := by omega
    rw [e1]
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
    omega
  · rw [if_neg, if_neg h]
    show ¬ HR n A (4 * i.val + 1) (4 * i.val + 2)
    unfold HR
    have e1 : (4 * i.val + 1) / 4 = i.val := by omega
    rw [e1]
    simp only [h, false_and, false_or, not_false_eq_true, true_and]
    omega

/-- If `b` takes equal values on `{4i, 4i+3}` and `{4i+1, 4i+2}`, then `⟨b, x⟩` does not see
whether block `i` is the star or `K₃+K₁`. -/
theorem dot_hardR_eq (b : Wt n) (i : Fin (n / 4)) {A A' : Finset ℕ}
    (hA : ∀ c, c ≠ i.val → (c ∈ A ↔ c ∈ A')) (hi : i.val ∉ A) (hi' : i.val ∈ A')
    (hb : b (e03 i) = b (e12 i)) : dot b (hardR n A) = dot b (hardR n A') := by
  unfold dot
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have k1 := ind_e03 A i
  have k2 := ind_e03 A' i
  have k3 := ind_e12 A i
  have k4 := ind_e12 A' i
  rw [if_neg hi] at k1 k3
  rw [if_pos hi'] at k2 k4
  have hne : e03 i ≠ e12 i := by
    intro h
    rw [h, k3] at k1
    norm_num at k1
  have key : ∀ e : Edge n, e ≠ e03 i ∧ e ≠ e12 i →
      b e * ind (hardR n A) e - b e * ind (hardR n A') e = 0 := by
    rintro ⟨z, hz⟩ ⟨h1, h2⟩
    induction z using Sym2.ind with
    | h u v =>
      rw [ind_mk, ind_mk, hardR_adj_flip i hA hi hi' u v
        (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h))]
      ring
  rw [Fintype.sum_eq_add (e03 i) (e12 i) hne key, k1, k2, k3, k4, hb]
  ring

/-- From `BlockInv`: `b` is equal on the two edges (`g₀² = (0 1)(2 3)` swaps them). -/
theorem e03_eq_e12 (b : Wt n) (i : Fin (n / 4)) (h : BlockInv b i) : b (e03 i) = b (e12 i) := by
  obtain ⟨r, hr, hrb⟩ := h g₀ g₀_pow_four
  have h1 := congrFun hrb (e12 i)
  rw [smul_wt_apply] at h1
  rw [← h1]
  congr 1
  apply Subtype.ext
  rw [smul_edge_val, ← map_inv]
  unfold e12 e03
  simp only [Sym2.map_mk, blkHom_vtx, Pi.inv_apply, hr, g₀_sq_inv_one, g₀_sq_inv_two]

/-! ## The fooling pair (PS-3 step 3.2) and the averaging (PS-3 step 3.5, Lemma F (⇐)) -/

/-- The block set `A ⊆ Fin M` as a set of block labels in `ℕ`. -/
def AN (A : Finset (Fin (n / 4))) : Finset ℕ := A.map Fin.valEmbedding

theorem mem_AN (A : Finset (Fin (n / 4))) (i : Fin (n / 4)) : i.val ∈ AN A ↔ i ∈ A := by
  unfold AN
  simp only [Finset.mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨a, ha, h⟩
    rwa [Fin.ext h] at ha
  · intro h
    exact ⟨i, h, rfl⟩

/-- Flip block `i₀`'s membership. -/
def flipB (i₀ : Fin (n / 4)) (A : Finset (Fin (n / 4))) : Finset (Fin (n / 4)) :=
  if i₀ ∈ A then A.erase i₀ else insert i₀ A

theorem flipB_invol (i₀ : Fin (n / 4)) (A : Finset (Fin (n / 4))) : flipB i₀ (flipB i₀ A) = A := by
  unfold flipB
  by_cases h : i₀ ∈ A
  · rw [if_pos h, if_neg (Finset.notMem_erase i₀ A), Finset.insert_erase h]
  · rw [if_neg h, if_pos (Finset.mem_insert_self i₀ A), Finset.erase_insert h]

theorem mem_flipB (i₀ : Fin (n / 4)) (A : Finset (Fin (n / 4))) (i : Fin (n / 4)) :
    i ∈ flipB i₀ A ↔ (i = i₀ ↔ i ∉ A) := by
  unfold flipB
  by_cases h : i₀ ∈ A
  · rw [if_pos h, Finset.mem_erase]
    by_cases hi : i = i₀
    · subst hi; simp [h]
    · simp [hi]
  · rw [if_neg h, Finset.mem_insert]
    by_cases hi : i = i₀
    · subst hi; simp [h]
    · simp [hi]

theorem card_flipB_mod (i₀ : Fin (n / 4)) (A : Finset (Fin (n / 4))) (p : ℕ) (hp : p < 2) :
    (flipB i₀ A).card % 2 = p ↔ A.card % 2 = 1 - p := by
  unfold flipB
  by_cases h : i₀ ∈ A
  · rw [if_pos h, Finset.card_erase_of_mem h]
    have := Finset.card_pos.mpr ⟨i₀, h⟩
    omega
  · rw [if_neg h, Finset.card_insert_of_notMem h]
    omega

/-- The support of the fooling pair: block types `A`, relabelling `q`. -/
abbrev Pt (n : ℕ) := Finset (Fin (n / 4)) × BG n

/-- The graph `q • G_A`. -/
def Gx (x : Pt n) : SimpleGraph (Fin n) := blkHom x.2 • hardR n (AN x.1)

/-- Indicator of the parity class `p` (the `b` of PS-3 step 3.2, up to the shift `κ`). -/
noncomputable def chi (p : ℕ) (x : Pt n) : ℝ := if x.1.card % 2 = p then 1 else 0

/-- `Σ_{x in class p} F(q • G_A)`: an unnormalised expectation under `D^p`. -/
noncomputable def Tot (F : SimpleGraph (Fin n) → ℝ) (p : ℕ) : ℝ := ∑ x : Pt n, chi p x * F (Gx x)

/-- The flipB of block `i₀` matches the two parity classes. -/
theorem tot_flip (F : SimpleGraph (Fin n) → ℝ) (i₀ : Fin (n / 4))
    (hF : ∀ (q : BG n) (A : Finset (Fin (n / 4))),
      F (blkHom q • hardR n (AN (flipB i₀ A))) = F (blkHom q • hardR n (AN A))) :
    Tot F 0 = Tot F 1 := by
  let fl : Equiv.Perm (Finset (Fin (n / 4))) :=
    Function.Involutive.toPerm (flipB i₀) (flipB_invol i₀)
  let e : Equiv.Perm (Pt n) := Equiv.prodCongr fl (Equiv.refl _)
  unfold Tot
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hc : chi 0 (e x) = chi 1 x := by
    unfold chi
    have := card_flipB_mod i₀ x.1 0 (by norm_num)
    change (if (flipB i₀ x.1).card % 2 = 0 then (1 : ℝ) else 0) = _
    by_cases h : x.1.card % 2 = 1
    · rw [if_pos (this.mpr (by omega)), if_pos h]
    · rw [if_neg (fun h' => h (by have := this.mp h'; omega)), if_neg h]
  rw [hc]
  congr 1
  exact hF x.2 x.1

theorem gate_smul_left (π : Equiv.Perm (Fin n)) (a : Wt n) (θ : ℝ) (G : SimpleGraph (Fin n)) :
    gate a θ (π • G) = gate (π⁻¹ • a) θ G := by
  have := gate_smul π⁻¹ a θ (π • G)
  rw [inv_smul_smul] at this
  exact this.symm

/-- PS-3 steps 3.4–3.5 for one gate: a gate with `BlockInv` at `i₀` has equal sums over the two
classes. -/
theorem tot_gate (a : Wt n) (θ : ℝ) (i₀ : Fin (n / 4)) (h : BlockInv a i₀) :
    Tot (gate a θ) 0 = Tot (gate a θ) 1 := by
  apply tot_flip _ i₀
  intro q A
  rw [gate_smul_left, gate_smul_left]
  have hb := e03_eq_e12 _ i₀ (blockInv_smul a i₀ h q)
  have hmem : ∀ c, c ≠ i₀.val → (c ∈ AN (flipB i₀ A) ↔ c ∈ AN A) := by
    intro c hc
    unfold AN
    simp only [Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      have := (mem_flipB i₀ A i).mp hi
      have hne : i ≠ i₀ := fun h' => hc (by rw [h'])
      tauto
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      have hne : i ≠ i₀ := fun h' => hc (by rw [h'])
      rw [mem_flipB]
      tauto
  have hf0 : i₀ ∈ flipB i₀ A ↔ i₀ ∉ A := by rw [mem_flipB]; simp
  unfold gate
  by_cases hA : i₀ ∈ A
  · have e := dot_hardR_eq _ i₀ hmem (by rw [mem_AN]; tauto) (by rw [mem_AN]; exact hA) hb
    rw [e]
  · have e := dot_hardR_eq _ i₀ (fun c hc => (hmem c hc).symm) (by rw [mem_AN]; exact hA)
      (by rw [mem_AN]; tauto) hb
    rw [e]

theorem tot_L (C : Circuit n) (p : ℕ) :
    Tot C.L p = ∑ j, C.w j * Tot (gate (C.a j) (C.θ j)) p := by
  unfold Tot Circuit.L
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

/-- The targets on the fooling support: `f(q • G_A) ↔ Odd(|A| + κ)`. -/
theorem f_Gx (f : SimpleGraph (Fin n) → Prop) (hinv : ∀ (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)), f (π • G) ↔ f G) (κ : ℕ)
    (hκ : ∀ t ≤ n / 4, (f (hard n t) ↔ Odd (t + κ))) (x : Pt n) :
    f (Gx x) ↔ Odd (x.1.card + κ) := by
  unfold Gx
  rw [hinv]
  have ht : x.1.card ≤ n / 4 := by
    have := Finset.card_le_univ x.1
    rwa [Fintype.card_fin] at this
  have hsub : AN x.1 ⊆ range (n / 4) := by
    intro b hb
    unfold AN at hb
    simp only [Finset.mem_map, Fin.valEmbedding_apply] at hb
    obtain ⟨i, _, rfl⟩ := hb
    exact Finset.mem_range.mpr i.isLt
  have hc : ((range (n / 4)).filter (· ∈ AN x.1)).card =
      ((range (n / 4)).filter (· ∈ range x.1.card)).card := by
    rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub,
      Finset.inter_eq_right.mpr (Finset.range_subset_range.mpr ht), Finset.card_range]
    unfold AN
    rw [Finset.card_map]
  obtain ⟨β, hβ⟩ := exists_blockPerm hc
  rw [← hinv (blockPerm β), blockPerm_smul β hβ, ← hard_eq_hardR]
  exact hκ _ ht

/-! ## The orbit bound -/

/-- **Orbit bound, general form.** For every `n ≥ 4` and every target `f` that is
invariant under relabelling and equals `Odd(t + κ)` on the hard family `G_t`, **every**
weighted THR∘THR circuit computing `f` (no symmetry assumed) has a bottom gate whose weight
vector has `S_n`-orbit of size `≥ 4^{⌊n/4⌋}`. -/
theorem ps4b_of_family (hn : 4 ≤ n) (C : Circuit n) (f : SimpleGraph (Fin n) → Prop)
    (hinv : ∀ (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)), f (π • G) ↔ f G)
    (hf : ∃ κ : ℕ, ∀ t ≤ n / 4, (f (hard n t) ↔ Odd (t + κ)))
    (hC : C.Computes f) :
    ∃ j, 4 ^ (n / 4) ≤ (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard := by
  by_contra hcon
  have hsmall : ∀ j, (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard < 4 ^ (n / 4) := by
    intro j
    by_contra h
    exact hcon ⟨j, by omega⟩
  obtain ⟨κ, hκ⟩ := hf
  have hM : 0 < n / 4 := by omega
  -- every gate is blind to its block (PS-3 3.3–3.4), so `L` has equal class sums (3.5)
  have hgate : ∀ j, Tot (gate (C.a j) (C.θ j)) 0 = Tot (gate (C.a j) (C.θ j)) 1 := by
    intro j
    obtain ⟨i₀, hi₀⟩ := exists_block (C.a j) (hsmall j)
    exact tot_gate _ _ i₀ (blockInv_of_index _ i₀ hi₀)
  have hL : Tot C.L 0 = Tot C.L 1 := by
    rw [tot_L, tot_L]
    exact Finset.sum_congr rfl (fun j _ => by rw [hgate j])
  have hone : Tot (fun _ : SimpleGraph (Fin n) => (1 : ℝ)) 0 = Tot (fun _ : SimpleGraph (Fin n) => (1 : ℝ)) 1 :=
    tot_flip _ ⟨0, hM⟩ (fun _ _ => rfl)
  -- the class where `f` holds, and the class where it fails
  set p₁ := (κ + 1) % 2 with hp₁
  set p₀ := κ % 2 with hp₀
  have hf1 : ∀ x : Pt n, x.1.card % 2 = p₁ → C.θtop ≤ C.L (Gx x) := by
    intro x hx
    show C.Accepts (Gx x)
    rw [hC, f_Gx f hinv κ hκ x, Nat.odd_iff]
    omega
  have hf0 : ∀ x : Pt n, x.1.card % 2 = p₀ → C.L (Gx x) < C.θtop := by
    intro x hx
    have : ¬ C.Accepts (Gx x) := by
      rw [hC, f_Gx f hinv κ hκ x, Nat.odd_iff]
      omega
    unfold Circuit.Accepts at this
    linarith
  -- `Tot (L − θ*) p₁ ≥ 0`
  have hge : C.θtop * Tot (fun _ : SimpleGraph (Fin n) => (1 : ℝ)) p₁ ≤ Tot C.L p₁ := by
    unfold Tot
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    unfold chi
    by_cases hx : x.1.card % 2 = p₁
    · rw [if_pos hx]; linarith [hf1 x hx]
    · rw [if_neg hx]; simp
  -- `Tot (L − θ*) p₀ < 0`, strictly: the point `(A*, 1)` with `|A*| ≡ p₀`
  have hlt : Tot C.L p₀ < C.θtop * Tot (fun _ : SimpleGraph (Fin n) => (1 : ℝ)) p₀ := by
    unfold Tot
    rw [Finset.mul_sum]
    let Astar : Finset (Fin (n / 4)) := if p₀ = 0 then ∅ else {⟨0, hM⟩}
    have hAstar : Astar.card % 2 = p₀ := by
      by_cases h : p₀ = 0
      · simp only [Astar, if_pos h, Finset.card_empty]; omega
      · simp only [Astar, if_neg h, Finset.card_singleton]; omega
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨(Astar, 1), Finset.mem_univ _, ?_⟩
    · unfold chi
      by_cases hx : x.1.card % 2 = p₀
      · rw [if_pos hx]; linarith [hf0 x hx]
      · rw [if_neg hx]; simp
    · unfold chi
      rw [if_pos hAstar]
      linarith [hf0 (Astar, 1) hAstar]
  have hcases : (p₀ = 0 ∧ p₁ = 1) ∨ (p₀ = 1 ∧ p₁ = 0) := by omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0] at hlt
    rw [h1] at hge
    rw [hL, hone] at hlt
    linarith
  · rw [h0] at hlt
    rw [h1] at hge
    rw [← hL, ← hone] at hlt
    linarith

theorem ps4b_ISO_general (hn : 4 ≤ n) (C : Circuit n) (hC : C.Computes ParityISO) :
    ∃ j, 4 ^ (n / 4) ≤ (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard := by
  obtain ⟨κ, hκ⟩ := hard_iso n
  exact ps4b_of_family hn C _ (fun π G => by simp [ParityISO, isoCount_smul])
    ⟨κ, fun t ht => by simp [ParityISO, hκ t ht]⟩ hC

theorem ps4b_TRI_general (hn : 4 ≤ n) (C : Circuit n) (hC : C.Computes ParityTRI) :
    ∃ j, 4 ^ (n / 4) ≤ (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard := by
  obtain ⟨κ, hκ⟩ := hard_tri n
  exact ps4b_of_family hn C _ (fun π G => by simp [ParityTRI, triCount_smul])
    ⟨κ, fun t ht => by simp [ParityTRI, hκ t ht]⟩ hC

theorem ps4b_COMP_general (hn : 4 ≤ n) (C : Circuit n) (hC : C.Computes ParityCOMP) :
    ∃ j, 4 ^ (n / 4) ≤ (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard := by
  obtain ⟨κ, hκ⟩ := hard_comp n
  exact ps4b_of_family hn C _ (fun π G => by simp [ParityCOMP, compCount_smul])
    ⟨κ, fun t ht => by simp [ParityCOMP, hκ t ht]⟩ hC

/-- **Orbit bound.** For every `n ≥ 4`, every `S_n`-symmetric weighted THR∘THR
circuit for `⊕ISO_n` has a bottom gate whose `S_n`-orbit has `≥ 4^{⌊n/4⌋}` elements. -/
theorem ps4b_ISO (hn : 4 ≤ n) (C : Circuit n) (_hsym : C.Symmetric)
    (hC : C.Computes ParityISO) :
    ∃ j, 4 ^ (n / 4) ≤ (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard :=
  ps4b_ISO_general hn C hC

theorem ps4b_TRI (hn : 4 ≤ n) (C : Circuit n) (_hsym : C.Symmetric)
    (hC : C.Computes ParityTRI) :
    ∃ j, 4 ^ (n / 4) ≤ (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard :=
  ps4b_TRI_general hn C hC

theorem ps4b_COMP (hn : 4 ≤ n) (C : Circuit n) (_hsym : C.Symmetric)
    (hC : C.Computes ParityCOMP) :
    ∃ j, 4 ^ (n / 4) ≤ (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard :=
  ps4b_COMP_general hn C hC

/-- The orbit bound, size form: `≥ 4^{⌊n/4⌋} = 2^{2⌊n/4⌋}` bottom gates. -/
theorem ps4b_size_ISO (hn : 4 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityISO) : 4 ^ (n / 4) ≤ C.s := by
  obtain ⟨j, hj⟩ := ps4b_ISO hn C hsym hC
  exact hj.trans (C.orbit_ncard_le hsym j)

theorem ps4b_size_TRI (hn : 4 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityTRI) : 4 ^ (n / 4) ≤ C.s := by
  obtain ⟨j, hj⟩ := ps4b_TRI hn C hsym hC
  exact hj.trans (C.orbit_ncard_le hsym j)

theorem ps4b_size_COMP (hn : 4 ≤ n) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes ParityCOMP) : 4 ^ (n / 4) ≤ C.s := by
  obtain ⟨j, hj⟩ := ps4b_COMP hn C hsym hC
  exact hj.trans (C.orbit_ncard_le hsym j)

end SymmetricThresholdCircuits
