import SymmetricThresholdCircuits.MainGate

/-!
# Theorem E1: a cube that fools bisection gates (`thm:E1`, with `lem:Z`)

Long version, Lemma `lem:Z` and Theorem `thm:E1`. For every even `n = 2k ≥ 8`,
every symmetric circuit computing `⊕ISO_n` has a bottom vector that has no support of size at
most `k − 1` and is not a bisection vector. This is `E1Input n` of `MainGate.lean`, proved here
for every even `n ≥ 8` (`e1Input`); `mainGate_ISO_all` is `thm:main` for `⊕ISO` at every
`n ≥ 10` with `Prim1012` (at `n = 10, 12`) as its only hypothesis.

**The cube.** Host `H = C_k` plus the chord `{0,2}` on the units `0,…,k−1` (`k ≥ 4`); host
edge `h < k` is the cycle edge `{h, h+1 mod k}`, edge `k` is the chord. Every unit is split
into two parts, and the second part goes to the copy vertex `k + t` when `t ∈ S`:
unit `0`: `{01,02} | {0,k−1}`; unit `1`: `{12} | {10}`; unit `2`: `{21,23} | {20}`; unit
`t ≥ 3`: `{t,t+1} | {t,t−1}`. These are the paper's splits (step E1.1); only which part sits on
the copy is fixed here. In Lean the moving part is always the *upper* end of one host edge: the
upper end of edge `h` moves unless `h = 1` (edge `{1,2}`, whose end at `2` stays).

**Route differences from the paper (statement unchanged).**
1. Lemma `lem:Z`'s generating function is replaced by two sign-reversing involutions on pairs
   `(S, Z)` (`S` a cube point, `Z` a vertex set of size `k`): if some unit `t` has both its
   vertices on the same side of `Z`, toggle `t` in `S` (the cut does not change); otherwise
   toggle `0, 1, 2` in `S` and swap vertices `0` and `k` in `Z` (the paper's complementation of
   the odd component `{0¹,1¹,2¹}` of `H'`, step Z:5). This gives
   `Σ_{|Z|=k} Σ_S (−1)^{|S|} φ(cut_{G_S}(Z)) = 0` for every `φ` (`cube_bisection`), which is
   what step E1.5 uses.
2. The bisection gate average (step E1.7) is handled by summing over all permutations and
   using that `S_n` is transitive on `k`-sets (`perm_sum_zero`), not by counting bisections.
3. The fooling distributions are not built; the cube sum `Σ_S (−1)^{|S|}(L(G_S) − θ*)` is used
   directly, as in Corollary `cor:cube`.
-/

namespace SymmetricThresholdCircuits

open Finset
open scoped Pointwise

variable {n : ℕ}

/-! ## Graphs given by a list of edges -/

/-- The graph on `Fin n` whose edges are `{lo h, up h}`, `h : Fin E`. -/
def EG {E : ℕ} (lo up : Fin E → Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun x y => ∃ h, x = lo h ∧ y = up h)

theorem EG_adj {E : ℕ} {lo up : Fin E → Fin n} (hne : ∀ h, lo h ≠ up h) (x y : Fin n) :
    (EG lo up).Adj x y ↔ ∃ h, s(x, y) = s(lo h, up h) := by
  unfold EG
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩⟩
    · exact ⟨h, rfl⟩
    · exact ⟨h, Sym2.eq_swap⟩
  · rintro ⟨h, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne h, Or.inl ⟨h, rfl, rfl⟩⟩
    · exact ⟨(hne h).symm, Or.inr ⟨h, rfl, rfl⟩⟩

/-- The dot product with an edge-list graph whose edges are distinct is the sum over the list. -/
theorem dot_EG {E : ℕ} {lo up : Fin E → Fin n} (hne : ∀ h, lo h ≠ up h)
    (hinj : ∀ h h', s(lo h, up h) = s(lo h', up h') → h = h') (a : Wt n) :
    dot a (EG lo up) = ∑ h, a ⟨s(lo h, up h), by simpa using hne h⟩ := by
  classical
  let f : Fin E → Edge n := fun h => ⟨s(lo h, up h), by simpa using hne h⟩
  have hf : Function.Injective f := fun h h' e => hinj h h' (congrArg Subtype.val e)
  have hmem : ∀ e : Edge n, e.1 ∈ (EG lo up).edgeSet ↔ e ∈ univ.image f := by
    intro e
    obtain ⟨z, hz⟩ := e
    revert hz
    refine Sym2.ind (fun x y => ?_) z
    intro hz
    rw [SimpleGraph.mem_edgeSet, EG_adj hne, mem_image]
    constructor
    · rintro ⟨h, he⟩
      exact ⟨h, mem_univ _, Subtype.ext he.symm⟩
    · rintro ⟨h, -, he⟩
      exact ⟨h, (congrArg Subtype.val he).symm⟩
  have hterm : ∀ e : Edge n, a e * ind (EG lo up) e = if e ∈ univ.image f then a e else 0 := by
    intro e
    unfold ind
    by_cases h : e ∈ univ.image f
    · rw [if_pos ((hmem e).mpr h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h ((hmem e).mp h')), if_neg h, mul_zero]
  unfold dot
  rw [Finset.sum_congr rfl (fun e _ => hterm e), ← Finset.sum_filter, filter_mem_eq_inter,
    univ_inter, sum_image (fun x _ y _ h => hf h)]

/-- Replacing the upper end of one listed edge by a vertex `q` that is on no edge is a `Move`. -/
theorem EG_move {E : ℕ} {lo up up' : Fin E → Fin n} (hne : ∀ h, lo h ≠ up h)
    (hne' : ∀ h, lo h ≠ up' h) (hinj : ∀ h h', s(lo h, up h) = s(lo h', up h') → h = h')
    (h0 : Fin E) (q : Fin n) (hup : ∀ h, h ≠ h0 → up' h = up h) (hq0 : up' h0 = q)
    (hq : ∀ h, lo h ≠ q ∧ up h ≠ q) (hp2 : ∃ w, w ≠ lo h0 ∧ (EG lo up).Adj (up h0) w)
    (hpq : up h0 ≠ q) :
    Move (EG lo up) (EG lo up') (up h0) q (lo h0) where
  hpq := hpq
  hap := hne h0
  haq := (hq h0).1
  hGpa := (EG_adj hne _ _).mpr ⟨h0, Sym2.eq_swap⟩
  hGq := fun w hw => by
    obtain ⟨h, he⟩ := (EG_adj hne _ _).mp hw
    rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (hq h).1 h1.symm
    · exact (hq h).2 h1.symm
  hp2 := hp2
  adj := by
    intro x y
    rw [EG_adj hne', EG_adj hne]
    constructor
    · rintro ⟨h, he⟩
      by_cases hh : h = h0
      · subst hh
        right
        rw [he, hq0, Sym2.eq_swap]
      · left
        refine ⟨⟨h, by rw [he, hup h hh]⟩, fun he2 => hh ?_⟩
        apply hinj
        calc s(lo h, up h) = s(lo h, up' h) := by rw [hup h hh]
          _ = s(x, y) := he.symm
          _ = s(up h0, lo h0) := he2
          _ = s(lo h0, up h0) := Sym2.eq_swap
    · rintro (⟨⟨h, he⟩, hne2⟩ | he)
      · have hh : h ≠ h0 := by
          rintro rfl
          exact hne2 (by rw [he, Sym2.eq_swap])
        exact ⟨h, by rw [he, hup h hh]⟩
      · exact ⟨h0, by rw [he, hq0, Sym2.eq_swap]⟩

/-! ## The host `C_k` plus the chord `{0,2}`, and its split cube -/

/-- Unit of the lower end of host edge `h`. -/
def hlo (k h : ℕ) : ℕ := if h < k then h else 0

/-- Unit of the upper end of host edge `h`. -/
def hup (k h : ℕ) : ℕ := if h < k then scc k h else 2

/-- The vertex carrying the upper end of host edge `h` when the units in `S` are split. -/
def upv (k : ℕ) (S : Finset ℕ) (h : ℕ) : ℕ :=
  if hup k h ∈ S ∧ h ≠ 1 then k + hup k h else hup k h

/-- The host edge whose upper end moves when unit `i` is split. -/
def mvE (k i : ℕ) : ℕ := if i = 2 then k else if i = 0 then k - 1 else i - 1

theorem hlo_lt {k : ℕ} (hk : 4 ≤ k) (h : ℕ) : hlo k h < k := by
  unfold hlo; split_ifs <;> omega

theorem hup_lt {k : ℕ} (hk : 4 ≤ k) (h : ℕ) : hup k h < k := by
  unfold hup
  split_ifs with h1
  · exact scc_lt h1
  · omega

theorem upv_lt {k : ℕ} (hk : 4 ≤ k) (S : Finset ℕ) (h : ℕ) : upv k S h < 2 * k := by
  have := hup_lt hk h
  unfold upv; split_ifs <;> omega

theorem upv_cases (k : ℕ) (S : Finset ℕ) (h : ℕ) :
    upv k S h = hup k h ∨ upv k S h = k + hup k h := by
  unfold upv; split_ifs <;> simp

theorem hlo_ne_hup {k : ℕ} (hk : 4 ≤ k) {h : ℕ} (hh : h ≤ k) : hlo k h ≠ hup k h := by
  unfold hlo hup scc; split_ifs <;> omega

theorem host_inj {k : ℕ} (hk : 4 ≤ k) {h h' : ℕ} (hh : h ≤ k) (hh' : h' ≤ k)
    (he : s(hlo k h, hup k h) = s(hlo k h', hup k h')) : h = h' := by
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [hlo, hup, scc] at h1 h2
    split_ifs at h1 h2 <;> omega
  · simp only [hlo, hup, scc] at h1 h2
    split_ifs at h1 h2 <;> omega

theorem mvE_le {k i : ℕ} (hi : i < k) : mvE k i ≤ k := by
  unfold mvE; split_ifs <;> omega

theorem hup_mvE {k i : ℕ} (hk : 4 ≤ k) (hi : i < k) : hup k (mvE k i) = i := by
  unfold hup mvE scc; split_ifs <;> omega

theorem mvE_ne_one {k i : ℕ} (hk : 4 ≤ k) (hi : i < k) : mvE k i ≠ 1 := by
  unfold mvE; split_ifs <;> omega

theorem eq_mvE {k i h : ℕ} (hk : 4 ≤ k) (hh : h ≤ k) (hu : hup k h = i) (h1 : h ≠ 1) :
    h = mvE k i := by
  unfold hup scc at hu
  unfold mvE
  split_ifs at hu ⊢ <;> omega

theorem upv_mvE {k i : ℕ} (hk : 4 ≤ k) (hi : i < k) {S : Finset ℕ} (hiS : i ∉ S) :
    upv k S (mvE k i) = i := by
  unfold upv
  rw [hup_mvE hk hi, if_neg (fun h => hiS h.1)]

theorem upv_mvE_insert {k i : ℕ} (hk : 4 ≤ k) (hi : i < k) (S : Finset ℕ) :
    upv k (insert i S) (mvE k i) = k + i := by
  unfold upv
  rw [hup_mvE hk hi, if_pos ⟨mem_insert_self _ _, mvE_ne_one hk hi⟩]

theorem upv_insert_of_ne {k i h : ℕ} (hk : 4 ≤ k) (hh : h ≤ k) (S : Finset ℕ)
    (hne : h ≠ mvE k i) : upv k (insert i S) h = upv k S h := by
  unfold upv
  by_cases hu : hup k h = i
  · have h1 : h = 1 := by
      by_contra h1
      exact hne (eq_mvE hk hh hu h1)
    simp [h1]
  · simp [mem_insert, hu]

theorem upv_ne_copy {k i : ℕ} (hk : 4 ≤ k) {S : Finset ℕ} (hiS : i ∉ S) (h : ℕ) :
    upv k S h ≠ k + i := by
  have := hup_lt hk h
  unfold upv
  split_ifs with hc
  · intro he
    exact hiS (by have : hup k h = i := by omega
                  exact this ▸ hc.1)
  · omega

/-- Lower end of host edge `h`, as a vertex of `Fin n` (`n = 2k`). -/
def eLo {k : ℕ} (hk : 4 ≤ k) (hkn : n = 2 * k) (h : Fin (k + 1)) : Fin n :=
  ⟨hlo k h, by have := hlo_lt hk h; omega⟩

/-- Upper end of host edge `h` in `G_S`. -/
def eUp {k : ℕ} (hk : 4 ≤ k) (hkn : n = 2 * k) (S : Finset ℕ) (h : Fin (k + 1)) : Fin n :=
  ⟨upv k S h, by have := upv_lt hk S h; omega⟩

/-- **The cube graph `G_S`** (step E1.1): the host split at the units in `S`, on `n = 2k`
vertices (units `0,…,k−1`, copies `k,…,2k−1`; an unused copy is an isolated vertex). -/
def e1G {k : ℕ} (hk : 4 ≤ k) (hkn : n = 2 * k) (S : Finset ℕ) : SimpleGraph (Fin n) :=
  EG (eLo hk hkn) (eUp hk hkn S)

section family

variable {k : ℕ} (hk : 4 ≤ k) (hkn : n = 2 * k)

include hk hkn

theorem cunit_eLo (h : Fin (k + 1)) : cunit k (eLo hk hkn h) = hlo k h := by
  have := hlo_lt hk h
  unfold cunit eLo; simp [this]

theorem cunit_eUp (S : Finset ℕ) (h : Fin (k + 1)) : cunit k (eUp hk hkn S h) = hup k h := by
  have := hup_lt hk h
  unfold cunit eUp
  rcases upv_cases k S h with h1 | h1 <;> simp only [h1] <;> split_ifs <;> omega

theorem e1_hne (S : Finset ℕ) (h : Fin (k + 1)) : eLo hk hkn h ≠ eUp hk hkn S h := by
  intro he
  have := congrArg (cunit k) he
  rw [cunit_eLo hk hkn, cunit_eUp hk hkn] at this
  exact hlo_ne_hup hk (Nat.lt_succ_iff.mp h.2) this

theorem e1_inj (S : Finset ℕ) (h h' : Fin (k + 1))
    (he : s(eLo hk hkn h, eUp hk hkn S h) = s(eLo hk hkn h', eUp hk hkn S h')) : h = h' := by
  have := congrArg (Sym2.map (cunit k)) he
  simp only [Sym2.map_mk, cunit_eLo hk hkn, cunit_eUp hk hkn] at this
  exact Fin.ext (host_inj hk (Nat.lt_succ_iff.mp h.2) (Nat.lt_succ_iff.mp h'.2) this)

/-- Splitting unit `i` moves one edge end from `i` onto the isolated copy `k + i`. -/
theorem e1_move {i : ℕ} (hi : i < k) {S : Finset ℕ} (hiS : i ∉ S) :
    Move (e1G hk hkn S) (e1G hk hkn (insert i S))
      (eUp hk hkn S ⟨mvE k i, by have := mvE_le hi; omega⟩) ⟨k + i, by omega⟩
      (eLo hk hkn ⟨mvE k i, by have := mvE_le hi; omega⟩) := by
  set h0 : Fin (k + 1) := ⟨mvE k i, by have := mvE_le hi; omega⟩
  have hp : (eUp hk hkn S h0).val = i := upv_mvE hk hi hiS
  refine EG_move (e1_hne hk hkn S) (e1_hne hk hkn _) (e1_inj hk hkn S) h0 _ ?_ ?_ ?_ ?_ ?_
  · intro h hh
    apply Fin.ext
    exact upv_insert_of_ne hk (Nat.lt_succ_iff.mp h.2) S
      (fun he => hh (Fin.ext he))
  · exact Fin.ext (upv_mvE_insert hk hi S)
  · intro h
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have h1 : hlo k h = k + i := congrArg Fin.val he
      have := hlo_lt hk h
      omega
    · exact upv_ne_copy hk hiS h (congrArg Fin.val he)
  · -- the unit `i` keeps the lower end of edge `i`
    refine ⟨eUp hk hkn S ⟨i, by omega⟩, ?_, ?_⟩
    · intro he
      have e1 : cunit k (eUp hk hkn S ⟨i, by omega⟩) = scc k i := by
        rw [cunit_eUp hk hkn]; simp [hup, hi]
      have e2 : cunit k (eLo hk hkn h0) = hlo k (mvE k i) := cunit_eLo hk hkn h0
      have := congrArg (cunit k) he
      rw [e1, e2] at this
      unfold hlo mvE scc at this
      split_ifs at this <;> omega
    · rw [EG_adj (e1_hne hk hkn S)]
      refine ⟨⟨i, by omega⟩, ?_⟩
      have : eUp hk hkn S h0 = eLo hk hkn ⟨i, by omega⟩ := by
        apply Fin.ext
        rw [hp]
        simp [eLo, hlo, hi]
      rw [this]
  · intro he
    have := congrArg Fin.val he
    simp only at this
    omega

theorem e1_flip : ∀ S ⊆ range k, ∀ i ∈ range k, i ∉ S →
    LocEq (e1G hk hkn S) (e1G hk hkn (insert i S)) (fun v => cunit k v ≠ i) := by
  intro S _ i hi hiS
  have hik := mem_range.mp hi
  have hM := e1_move hk hkn hik hiS
  have h := hM.locEq
  have hp : (eUp hk hkn S ⟨mvE k i, by have := mvE_le hik; omega⟩).val = i :=
    upv_mvE hk hik hiS
  have hX : ∀ v : Fin n, cunit k v ≠ i →
      (v ≠ eUp hk hkn S ⟨mvE k i, by have := mvE_le hik; omega⟩ ∧
        v ≠ (⟨k + i, by omega⟩ : Fin n)) := by
    intro v hv
    constructor
    · intro he
      apply hv
      rw [he]
      unfold cunit
      rw [hp, if_pos hik]
    · intro he
      apply hv
      rw [he]
      unfold cunit
      simp
  exact ⟨fun x y hx hy => h.1 x y (hX x hx) (hX y hy), fun v hv => h.2 v (hX v hv)⟩

theorem e1_ecount : ∀ S ⊆ range k, ecount (e1G hk hkn S) = ecount (e1G hk hkn ∅) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; rfl
  | insert i0 S hi0S ih =>
    intro hS
    have hS' : S ⊆ range k := (subset_insert _ _).trans hS
    have hi0 : i0 < k := mem_range.mp (hS (mem_insert_self _ _))
    rw [(e1_move hk hkn hi0 hi0S).ecount_eq, ih hS']

theorem e1_iso : ∀ S ⊆ range k, isoCount (e1G hk hkn S) + S.card = isoCount (e1G hk hkn ∅) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert i0 S hi0S ih =>
    intro hS
    have hS' : S ⊆ range k := (subset_insert _ _).trans hS
    have hi0 : i0 < k := mem_range.mp (hS (mem_insert_self _ _))
    have := (e1_move hk hkn hi0 hi0S).isoCount_add_one
    rw [card_insert_of_notMem hi0S, ← ih hS']
    omega

end family

/-! ## Lemma Z: the cube is invisible to bisection gates -/

/-- `⟨a, x_{G_S}⟩` for a bisection-type vector, read through the side set `W ⊆ ℕ`: `α` on host
edges with both ends on the same side, `β` on the others. -/
noncomputable def bval (k : ℕ) (α β : ℝ) (S W : Finset ℕ) : ℝ := by
  classical exact ∑ h ∈ range (k + 1), if (hlo k h ∈ W ↔ upv k S h ∈ W) then α else β

/-- Toggle one element. -/
def tog (t : ℕ) (S : Finset ℕ) : Finset ℕ := if t ∈ S then S.erase t else insert t S

theorem mem_tog {t x : ℕ} {S : Finset ℕ} : x ∈ tog t S ↔ (x ∈ S ↔ x ≠ t) := by
  unfold tog
  split_ifs with h
  · rw [mem_erase]
    by_cases hx : x = t
    · subst hx; simp [h]
    · simp [hx]
  · rw [mem_insert]
    by_cases hx : x = t
    · subst hx; simp [h]
    · simp [hx]

theorem tog_tog (t : ℕ) (S : Finset ℕ) : tog t (tog t S) = S := by
  ext x; rw [mem_tog, mem_tog]; tauto

theorem tog_subset {t k : ℕ} {S : Finset ℕ} (ht : t < k) (hS : S ⊆ range k) :
    tog t S ⊆ range k := by
  intro x hx
  rw [mem_tog] at hx
  by_cases h : x = t
  · rw [h]; exact mem_range.mpr ht
  · exact hS (hx.mpr h)

theorem neg_one_pow_tog (t : ℕ) (S : Finset ℕ) :
    (-1 : ℝ) ^ (tog t S).card = -(-1 : ℝ) ^ S.card := by
  unfold tog
  split_ifs with h
  · have := card_erase_add_one h
    rw [← this, pow_succ]; ring
  · rw [card_insert_of_notMem h, pow_succ]; ring

theorem tog_ne (t : ℕ) (S : Finset ℕ) : tog t S ≠ S := by
  intro he
  have := (mem_tog (t := t) (x := t) (S := S))
  rw [he] at this
  simp at this

/-- Some unit has both its vertices on the same side. -/
def Matched (k : ℕ) (W : Finset ℕ) : Prop := ∃ t, t < k ∧ (t ∈ W ↔ k + t ∈ W)

/-- The three-toggle of the second involution. -/
def tog3 (S : Finset ℕ) : Finset ℕ := tog 0 (tog 1 (tog 2 S))

/-- The swap of vertices `0` and `k`. -/
def swk (k : ℕ) (W : Finset ℕ) : Finset ℕ := W.map (Equiv.swap 0 k).toEmbedding

theorem mem_swk {k x : ℕ} {W : Finset ℕ} : x ∈ swk k W ↔ Equiv.swap 0 k x ∈ W := by
  unfold swk; rw [mem_map_equiv, Equiv.symm_swap]

theorem mem_tog3 {x : ℕ} {S : Finset ℕ} :
    x ∈ tog3 S ↔ if x = 0 ∨ x = 1 ∨ x = 2 then x ∉ S else x ∈ S := by
  unfold tog3
  rw [mem_tog, mem_tog, mem_tog]
  by_cases h0 : x = 0
  · subst h0; simp
  by_cases h1 : x = 1
  · subst h1; simp
  by_cases h2 : x = 2
  · subst h2; simp
  simp [h0, h1, h2]

theorem upv_of_mem {k h : ℕ} {S : Finset ℕ} (h1 : h ≠ 1) (hS : hup k h ∈ S) :
    upv k S h = k + hup k h := by
  unfold upv; rw [if_pos ⟨hS, h1⟩]

theorem upv_of_not_mem {k h : ℕ} {S : Finset ℕ} (hS : hup k h ∉ S) : upv k S h = hup k h := by
  unfold upv; rw [if_neg (fun h' => hS h'.1)]

theorem upv_one (k : ℕ) (S : Finset ℕ) : upv k S 1 = hup k 1 := by
  unfold upv; simp

theorem iff_not_left {a b : Prop} (h : ¬ (a ↔ b)) : (a ↔ ¬ b) := by tauto

theorem iff_not_right {a b : Prop} (h : ¬ (a ↔ b)) : (b ↔ ¬ a) := by tauto

/-- First involution: toggling a matched unit keeps every edge's side pattern. -/
theorem bval_tog {k : ℕ} (α β : ℝ) (S W : Finset ℕ) {t : ℕ} (ht : t ∈ W ↔ k + t ∈ W) :
    bval k α β (tog t S) W = bval k α β S W := by
  classical
  unfold bval
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have key : upv k (tog t S) h ∈ W ↔ upv k S h ∈ W := by
    by_cases hu : hup k h = t
    · rcases upv_cases k (tog t S) h with h1 | h1 <;> rcases upv_cases k S h with h2 | h2 <;>
        rw [h1, h2] <;> rw [hu] <;> tauto
    · have : upv k (tog t S) h = upv k S h := by
        unfold upv
        have hm : hup k h ∈ tog t S ↔ hup k h ∈ S := by rw [mem_tog]; tauto
        simp only [hm]
      rw [this]
  simp only [key]

/-- Second involution: with no matched unit, toggling `0, 1, 2` and swapping `0 ↔ k` keeps every
edge's side pattern (the odd component `{0¹, 1¹, 2¹}` of `H'` changes side). -/
theorem bval_tog3 {k : ℕ} (hk : 4 ≤ k) (α β : ℝ) (S W : Finset ℕ) (hW : ¬ Matched k W) :
    bval k α β (tog3 S) (swk k W) = bval k α β S W := by
  classical
  have u0 : ¬ ((0 : ℕ) ∈ W ↔ k ∈ W) := fun h' => hW ⟨0, by omega, by simpa using h'⟩
  have u1 : ¬ ((1 : ℕ) ∈ W ↔ k + 1 ∈ W) := fun h' => hW ⟨1, by omega, h'⟩
  have u2 : ¬ ((2 : ℕ) ∈ W ↔ k + 2 ∈ W) := fun h' => hW ⟨2, by omega, h'⟩
  clear hW
  unfold bval
  refine Finset.sum_congr rfl (fun h hh => ?_)
  have hh' : h ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hh)
  have hl := hlo_lt hk h
  have hu := hup_lt hk h
  -- the lower end flips side iff `hlo h = 0`
  have lo_side : hlo k h ∈ swk k W ↔ (if hlo k h = 0 then ¬ (hlo k h ∈ W) else hlo k h ∈ W) := by
    rw [mem_swk]
    by_cases h0 : hlo k h = 0
    · rw [if_pos h0, h0, Equiv.swap_apply_left]
      exact iff_not_right u0
    · rw [if_neg h0, Equiv.swap_apply_of_ne_of_ne h0 (by omega)]
  -- the upper end flips side iff `hlo h = 0`, too
  have up_side : upv k (tog3 S) h ∈ swk k W ↔
      (if hlo k h = 0 then ¬ (upv k S h ∈ W) else upv k S h ∈ W) := by
    have hflip : hlo k h = 0 ↔ (hup k h = 1 ∨ (hup k h = 2 ∧ h ≠ 1)) := by
      simp only [hlo, hup, scc]; split_ifs <;> simp <;> omega
    rw [mem_swk]
    have hm := mem_tog3 (x := hup k h) (S := S)
    by_cases h1 : h = 1
    · have hl0 : hlo k h ≠ 0 := by rw [h1]; simp only [hlo]; split_ifs <;> omega
      have hu2 : hup k h = 2 := by rw [h1]; simp only [hup, scc]; split_ifs <;> omega
      rw [if_neg hl0, h1, upv_one, upv_one, ← h1, hu2,
        Equiv.swap_apply_of_ne_of_ne (x := 2) (by omega) (by omega)]
    by_cases c0 : hup k h = 0
    · have hl0 : hlo k h ≠ 0 := fun e => by rcases hflip.mp e with e | e <;> omega
      rw [if_neg hl0]
      have hm0 : hup k h ∈ tog3 S ↔ hup k h ∉ S := by
        rw [hm, if_pos (show hup k h = 0 ∨ hup k h = 1 ∨ hup k h = 2 by omega)]
      by_cases hS : hup k h ∈ S
      · rw [upv_of_not_mem (fun h' => hm0.mp h' hS), upv_of_mem h1 hS, c0, add_zero,
          Equiv.swap_apply_left]
      · rw [upv_of_mem h1 (hm0.mpr hS), upv_of_not_mem hS, c0, add_zero,
          Equiv.swap_apply_right]
    by_cases c12 : hup k h = 1 ∨ hup k h = 2
    · have hl0 : hlo k h = 0 := hflip.mpr (by omega)
      rw [if_pos hl0]
      have hm0 : hup k h ∈ tog3 S ↔ hup k h ∉ S := by
        rw [hm, if_pos (show hup k h = 0 ∨ hup k h = 1 ∨ hup k h = 2 by omega)]
      have hunm : ¬ (hup k h ∈ W ↔ k + hup k h ∈ W) := by
        rcases c12 with c | c <;> rw [c] <;> assumption
      have hs1 : Equiv.swap 0 k (hup k h) = hup k h :=
        Equiv.swap_apply_of_ne_of_ne c0 (by omega)
      have hs2 : Equiv.swap 0 k (k + hup k h) = k + hup k h :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      by_cases hS : hup k h ∈ S
      · rw [upv_of_not_mem (fun h' => hm0.mp h' hS), upv_of_mem h1 hS, hs1]
        exact iff_not_left hunm
      · rw [upv_of_mem h1 (hm0.mpr hS), upv_of_not_mem hS, hs2]
        exact iff_not_right hunm
    · have hl0 : hlo k h ≠ 0 := fun e => by rcases hflip.mp e with e | e <;> omega
      rw [if_neg hl0]
      have hm0 : hup k h ∈ tog3 S ↔ hup k h ∈ S := by
        rw [hm, if_neg (show ¬ (hup k h = 0 ∨ hup k h = 1 ∨ hup k h = 2) by omega)]
      have hsame : upv k (tog3 S) h = upv k S h := by unfold upv; simp only [hm0]
      rw [hsame]
      rcases upv_cases k S h with e | e <;> rw [e]
      · rw [Equiv.swap_apply_of_ne_of_ne c0 (by omega)]
      · rw [Equiv.swap_apply_of_ne_of_ne (x := k + hup k h) (by omega) (by omega)]
  have key : (hlo k h ∈ swk k W ↔ upv k (tog3 S) h ∈ swk k W) ↔
      (hlo k h ∈ W ↔ upv k S h ∈ W) := by
    rw [lo_side, up_side]
    by_cases h0 : hlo k h = 0
    · rw [if_pos h0, if_pos h0]; exact not_iff_not
    · rw [if_neg h0, if_neg h0]
  simp only [key]

theorem matched_swk {k : ℕ} (hk : 4 ≤ k) {W : Finset ℕ} (hW : ¬ Matched k W) :
    ¬ Matched k (swk k W) := by
  unfold Matched at *
  push Not at *
  intro t ht
  rw [mem_swk, mem_swk]
  by_cases h0 : t = 0
  · subst h0
    simp only [add_zero, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have := hW 0 ht
    simp only [add_zero] at this
    tauto
  · rw [Equiv.swap_apply_of_ne_of_ne h0 (by omega),
      Equiv.swap_apply_of_ne_of_ne (x := k + t) (by omega) (by omega)]
    exact hW t ht

theorem swk_swk (k : ℕ) (W : Finset ℕ) : swk k (swk k W) = W := by
  ext x; rw [mem_swk, mem_swk, Equiv.swap_apply_self]

theorem tog3_tog3 (S : Finset ℕ) : tog3 (tog3 S) = S := by
  ext x; rw [mem_tog3, mem_tog3]; split_ifs <;> tauto

theorem neg_one_pow_tog3 (S : Finset ℕ) : (-1 : ℝ) ^ (tog3 S).card = -(-1 : ℝ) ^ S.card := by
  unfold tog3; rw [neg_one_pow_tog, neg_one_pow_tog, neg_one_pow_tog]; ring

/-- **Lemma `lem:Z` in the form step E1.5 uses.** For every function `φ` of the gate value, the
alternating cube sum over all side sets of size `k` vanishes. -/
theorem cube_bisection {k : ℕ} (hk : 4 ≤ k) (α β : ℝ) (φ : ℝ → ℝ) (R : Finset ℕ)
    (h0R : 0 ∈ R) (hkR : k ∈ R) :
    ∑ W ∈ powersetCard k R, ∑ S ∈ (range k).powerset,
      (-1 : ℝ) ^ S.card * φ (bval k α β S W) = 0 := by
  classical
  rw [← Finset.sum_product_right']
  let g : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ := fun p =>
    if hm : Matched k p.2 then (tog (Nat.find hm) p.1, p.2) else (tog3 p.1, swk k p.2)
  have hswR : ∀ W ⊆ R, swk k W ⊆ R := by
    intro W hW x hx
    rw [mem_swk] at hx
    have := hW hx
    by_cases h0 : x = 0
    · rw [h0]; exact h0R
    by_cases h1 : x = k
    · rw [h1]; exact hkR
    rwa [Equiv.swap_apply_of_ne_of_ne h0 h1] at this
  have gM : ∀ S W (hm : Matched k W), g (S, W) = (tog (Nat.find hm) S, W) :=
    fun S W hm => dif_pos hm
  have gU : ∀ S W, ¬ Matched k W → g (S, W) = (tog3 S, swk k W) :=
    fun S W hm => dif_neg hm
  refine Finset.sum_involution (fun p _ => g p) ?_ ?_ ?_ ?_
  · rintro ⟨S, W⟩ _
    by_cases hm : Matched k W
    · rw [gM S W hm]
      have ht := (Nat.find_spec hm).2
      simp only [neg_one_pow_tog, bval_tog α β S W ht]
      ring
    · rw [gU S W hm]
      simp only [neg_one_pow_tog3, bval_tog3 hk α β S W hm]
      ring
  · rintro ⟨S, W⟩ _ _
    by_cases hm : Matched k W
    · rw [gM S W hm]
      intro he
      exact tog_ne _ S (congrArg Prod.fst he)
    · rw [gU S W hm]
      intro he
      have := congrArg Prod.fst he
      simp only at this
      have h0 := (mem_tog3 (x := 0) (S := S))
      rw [this] at h0
      simp at h0
  · rintro ⟨S, W⟩ hp
    rw [mem_product, mem_powerset, mem_powersetCard] at hp
    by_cases hm : Matched k W
    · show g (S, W) ∈ _
      rw [gM S W hm, mem_product, mem_powerset, mem_powersetCard]
      exact ⟨tog_subset (Nat.find_spec hm).1 hp.1, hp.2⟩
    · show g (S, W) ∈ _
      rw [gU S W hm, mem_product, mem_powerset, mem_powersetCard]
      refine ⟨?_, hswR W hp.2.1, by rw [swk, card_map]; exact hp.2.2⟩
      unfold tog3
      exact tog_subset (by omega) (tog_subset (by omega) (tog_subset (by omega) hp.1))
  · rintro ⟨S, W⟩ _
    show g (g (S, W)) = (S, W)
    by_cases hm : Matched k W
    · rw [gM S W hm, gM _ W hm, tog_tog]
    · rw [gU S W hm, gU _ _ (matched_swk hk hm), tog3_tog3, swk_swk]

/-! ## Summing over all permutations -/

/-- `S_n` is transitive on `k`-sets, so a function with zero sum over `k`-sets has zero sum over
the `k`-sets `π⁻¹ Y`. -/
theorem perm_sum_zero (Ψ : Finset (Fin n) → ℝ) {k : ℕ} (hkn : k ≤ n) (Y : Finset (Fin n))
    (hY : Y.card = k) (h0 : ∑ Z ∈ powersetCard k univ, Ψ Z = 0) :
    ∑ π : Equiv.Perm (Fin n), Ψ (Y.map π.symm.toEmbedding) = 0 := by
  classical
  set A : Finset (Fin n) → ℝ := fun Y' => ∑ π : Equiv.Perm (Fin n),
    Ψ (Y'.map π.symm.toEmbedding)
  have := Set.powersetCard.isPretransitive (α := Fin n) (n := k)
  have hconst : ∀ Y' ∈ powersetCard k (univ : Finset (Fin n)), A Y' = A Y := by
    intro Y' hY'
    rw [mem_powersetCard] at hY'
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin n))
      (⟨Y, Set.powersetCard.mem_iff.mpr hY⟩ : Set.powersetCard (Fin n) k)
      ⟨Y', Set.powersetCard.mem_iff.mpr hY'.2⟩
    have hgY : g • Y = Y' := by
      have := congrArg Subtype.val hg
      rwa [Set.powersetCard.coe_smul] at this
    simp only [A]
    rw [← hgY, ← Equiv.sum_comp (Equiv.mulLeft g)]
    refine Finset.sum_congr rfl (fun σ _ => congrArg Ψ ?_)
    ext v
    rw [mem_map_equiv, mem_map_equiv, Equiv.symm_symm, Equiv.symm_symm, Equiv.coe_mulLeft,
      ← Finset.inv_smul_mem_iff, Equiv.Perm.smul_def, ← Equiv.Perm.mul_apply,
      inv_mul_cancel_left]
  have hsum : ∑ Y' ∈ powersetCard k (univ : Finset (Fin n)), A Y' = 0 := by
    simp only [A]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun π _ => ?_)
    rw [← h0]
    refine Finset.sum_nbij' (fun Y' => Y'.map π.symm.toEmbedding)
      (fun Z => Z.map π.toEmbedding) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro Y' hY'
      rw [mem_powersetCard] at hY' ⊢
      exact ⟨subset_univ _, (card_map _).trans hY'.2⟩
    · intro Z hZ
      rw [mem_powersetCard] at hZ ⊢
      exact ⟨subset_univ _, (card_map _).trans hZ.2⟩
    · intro Y' _
      ext v; simp [mem_map_equiv]
    · intro Z _
      ext v; simp [mem_map_equiv]
  rw [Finset.sum_congr rfl hconst, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hpos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  exact (mul_eq_zero.mp hsum).resolve_left hpos.ne'

/-! ## Step E1.7: the cube kills every support gate and every bisection gate -/

theorem gate_perm (π : Equiv.Perm (Fin n)) (a : Wt n) (θ : ℝ) (G : SimpleGraph (Fin n)) :
    gate a θ (π • G) = gate (π⁻¹ • a) θ G := by
  have := gate_smul π⁻¹ a θ (π • G)
  rw [inv_smul_smul] at this
  exact this.symm

/-- A bisection gate on `π G_S` reads only the side pattern of `π⁻¹ Y`. -/
theorem gate_bisection {k : ℕ} (hk : 4 ≤ k) (hkn : n = 2 * k) (a : Wt n) (Y : Finset (Fin n))
    (α β : ℝ) (hY : ∀ (e : Edge n) (u v : Fin n), e.1 = s(u, v) →
      a e = if (u ∈ Y ↔ v ∈ Y) then α else β) (θ : ℝ) (π : Equiv.Perm (Fin n)) (S : Finset ℕ) :
    gate a θ (π • e1G hk hkn S) = if θ ≤ bval k α β S
      ((Y.map π.symm.toEmbedding).map Fin.valEmbedding) then 1 else 0 := by
  classical
  rw [gate_perm]
  unfold gate
  congr 2
  unfold e1G
  rw [dot_EG (e1_hne hk hkn S) (e1_inj hk hkn S)]
  unfold bval
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [smul_wt_apply, inv_inv]
  rw [hY _ (π (eLo hk hkn h)) (π (eUp hk hkn S h)) (by simp [Sym2.map_mk])]
  have e1 : (hlo k h ∈ (Y.map π.symm.toEmbedding).map Fin.valEmbedding) ↔
      π (eLo hk hkn h) ∈ Y := by
    rw [show hlo k h = Fin.valEmbedding (eLo hk hkn h) from rfl, mem_map', mem_map_equiv,
      Equiv.symm_symm]
  have e2 : (upv k S h ∈ (Y.map π.symm.toEmbedding).map Fin.valEmbedding) ↔
      π (eUp hk hkn S h) ∈ Y := by
    rw [show upv k S h = Fin.valEmbedding (eUp hk hkn S h) from rfl, mem_map', mem_map_equiv,
      Equiv.symm_symm]
  simp only [e1, e2]

theorem bisection_cube {k : ℕ} (hk : 4 ≤ k) (hkn : n = 2 * k) {a : Wt n} (ha : IsBisection a)
    (θ : ℝ) : ∑ S ∈ (range k).powerset,
      (-1 : ℝ) ^ S.card * ∑ π : Equiv.Perm (Fin n), gate a θ (π • e1G hk hkn S) = 0 := by
  classical
  obtain ⟨Y, hY2, α, β, -, hY⟩ := ha
  have hYk : Y.card = k := by omega
  simp_rw [gate_bisection hk hkn a Y α β hY θ, Finset.mul_sum]
  rw [Finset.sum_comm]
  set φ : ℝ → ℝ := fun x => if θ ≤ x then 1 else 0
  have := perm_sum_zero (fun Z => ∑ S ∈ (range k).powerset,
      (-1 : ℝ) ^ S.card * φ (bval k α β S (Z.map Fin.valEmbedding))) (k := k) (by omega) Y hYk ?_
  · simpa [φ] using this
  · have hR := cube_bisection hk α β φ ((univ : Finset (Fin n)).map Fin.valEmbedding)
      (mem_map.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩)
      (mem_map.mpr ⟨⟨k, by omega⟩, mem_univ _, rfl⟩)
    rw [powersetCard_map, sum_map] at hR
    simpa using hR

/-- **Theorem `thm:E1`, circuit form**: for every `k ≥ 4` (`n = 2k ≥ 8`), every symmetric
circuit computing `⊕ISO_n` has a bottom vector that has no support of size at most `k − 1` and
is not a bisection vector. -/
theorem thmE1_circuits {k : ℕ} (hk : 4 ≤ k) (hkn : n = 2 * k) (C : Circuit n)
    (hsym : C.Symmetric) (hC : C.Computes ParityISO) :
    ∃ j, (∀ S, IsSupport (C.a j) S → k ≤ S.card) ∧ ¬ IsBisection (C.a j) := by
  classical
  by_contra hcon
  push Not at hcon
  set G := e1G hk hkn
  set P := (range k).powerset
  -- every gate's permutation average has alternating cube sum zero
  have hgate : ∀ j, ∑ S ∈ P, (-1 : ℝ) ^ S.card *
      ∑ π : Equiv.Perm (Fin n), gate (C.a j) (C.θ j) (π • G S) = 0 := by
    intro j
    by_cases hsm : ∃ T, IsSupport (C.a j) T ∧ T.card < k
    · obtain ⟨T, hT, hTk⟩ := hsm
      obtain ⟨F, hF⟩ := lemmaA2 (C.a j) (C.θ j) T hT (ecount (G ∅))
      have := cube_orth k G (cunit k) (e1_flip hk hkn) (Fin T.card) (by simpa using hTk) F
      rw [← this]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [hF _ (e1_ecount hk hkn S (mem_powerset.mp hS))]
      rfl
    · push Not at hsm
      exact bisection_cube hk hkn (hcon j hsm) (C.θ j)
  -- so the top sum has alternating cube sum zero
  set K := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹
  have hL : ∑ S ∈ P, (-1 : ℝ) ^ S.card * C.L (G S) = 0 := by
    have e : ∀ S, (-1 : ℝ) ^ S.card * C.L (G S) = K * ∑ j, C.w j *
        ((-1 : ℝ) ^ S.card * ∑ π : Equiv.Perm (Fin n), gate (C.a j) (C.θ j) (π • G S)) := by
      intro S
      rw [C.L_eq_avg hsym, Finset.sum_comm]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun π _ => ?_))
      ring
    rw [Finset.sum_congr rfl (fun S _ => e S), ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_eq_zero (fun j _ => by rw [hgate j, mul_zero]), mul_zero]
  have h1 : ∑ S ∈ P, (-1 : ℝ) ^ S.card = 0 := by
    have := cube_orth k G (cunit k) (e1_flip hk hkn) (Fin 0) (by simp; omega) (fun _ _ => 1)
    simpa [localSum, card_embedding_fin_zero] using this
  have h2 : ∑ S ∈ P, (-1 : ℝ) ^ S.card * (C.L (G S) - C.θtop) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hL, ← Finset.sum_mul, h1]
    ring
  -- the sign of each term is fixed by the parity of the number of isolated vertices
  set I0 := isoCount (G ∅)
  have hpow : ∀ S ∈ P, (-1 : ℝ) ^ I0 * (-1 : ℝ) ^ S.card = (-1 : ℝ) ^ isoCount (G S) := by
    intro S hS
    have hi : isoCount (G S) + S.card = I0 := e1_iso hk hkn S (mem_powerset.mp hS)
    rw [← hi, pow_add, mul_assoc, ← pow_add, ← two_mul,
      pow_mul]
    norm_num
  set u : Finset ℕ → ℝ := fun S => -((-1 : ℝ) ^ I0) * ((-1 : ℝ) ^ S.card * (C.L (G S) - C.θtop))
  have hu0 : ∑ S ∈ P, u S = 0 := by
    simp only [u]
    rw [← Finset.mul_sum, h2, mul_zero]
  have hu : ∀ S ∈ P, u S = -((-1 : ℝ) ^ isoCount (G S)) * (C.L (G S) - C.θtop) := by
    intro S hS
    simp only [u]
    rw [← hpow S hS]
    ring
  have hnn : ∀ S ∈ P, 0 ≤ u S := by
    intro S hS
    rw [hu S hS]
    rcases Nat.even_or_odd (isoCount (G S)) with he | ho
    · have hr : ¬ C.Accepts (G S) := fun h => (Nat.not_odd_iff_even.mpr he) ((hC _).mp h)
      unfold Circuit.Accepts at hr
      push Not at hr
      rw [he.neg_one_pow]
      linarith
    · have ha : C.Accepts (G S) := (hC _).mpr ho
      unfold Circuit.Accepts at ha
      rw [ho.neg_one_pow]
      linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hu0
  -- a cube point with an even number of isolated vertices gives a strictly positive term
  obtain ⟨S0, hS0, hev⟩ : ∃ S0 ∈ P, Even (isoCount (G S0)) := by
    rcases Nat.even_or_odd I0 with he | ho
    · exact ⟨∅, by simp [P], by simpa using he⟩
    · refine ⟨{0}, by simp [P]; omega, ?_⟩
      have : isoCount (G {0}) + ({0} : Finset ℕ).card = I0 := e1_iso hk hkn {0} (by simp; omega)
      rw [card_singleton] at this
      rcases ho with ⟨r, hr⟩
      exact ⟨r, by omega⟩
  have hr : ¬ C.Accepts (G S0) := fun h => (Nat.not_odd_iff_even.mpr hev) ((hC _).mp h)
  unfold Circuit.Accepts at hr
  push Not at hr
  have hz := hall S0 hS0
  rw [hu S0 hS0, hev.neg_one_pow] at hz
  linarith

/-- **`E1Input n` for every even `n ≥ 8`** (`thm:E1`). -/
theorem e1Input (hn : 8 ≤ n) (he : Even n) : E1Input n := by
  intro C hsym hC
  obtain ⟨r, hr⟩ := he
  obtain ⟨j, hj, hb⟩ := thmE1_circuits (k := r) (by omega) (by omega) C hsym hC
  exact ⟨j, fun S hS => by have := hj S hS; omega, hb⟩

/-- **`thm:main` for `⊕ISO`, every `n ≥ 10`**, with `lem:prim1012` at `n = 10, 12` as the only
hypothesis (vacuous for every other `n`). -/
theorem mainGate_ISO_all (hn : 10 ≤ n) (hP : n = 10 ∨ n = 12 → Prim1012 n) (C : Circuit n)
    (hsym : C.Symmetric) (hC : C.Computes ParityISO) : n.choose (n / 2) ≤ C.s :=
  mainGate_ISO hn hP (fun he => e1Input (by omega) he) C hsym hC

/-- **`thm:main` for `⊕ISO`, every `n ≥ 10` except `n = 10, 12`. Unconditional.** -/
theorem mainGate_ISO_uncond (hn : 10 ≤ n) (h10 : n ≠ 10) (h12 : n ≠ 12) (C : Circuit n)
    (hsym : C.Symmetric) (hC : C.Computes ParityISO) : n.choose (n / 2) ≤ C.s :=
  mainGate_ISO_all hn (fun h => by omega) C hsym hC

end SymmetricThresholdCircuits
