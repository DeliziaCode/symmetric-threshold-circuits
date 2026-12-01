import SymmetricThresholdCircuits.TheoremM
import SymmetricThresholdCircuits.QuarterGateBound

/-!
# Orbits of edge vectors: Corollary O (`cor:O`), Lemma B2, Corollaries M2 and M3

Long version, `\label{cor:O}`, `\label{lem:B2}`, `\label{cor:M2}`,
`\label{cor:M3}`, `\label{lem:prim1012}`, and Lemma `lem:twin`(e) for bisection vectors.

* `IsBisection a`: `a = α` on the pairs inside `Y` and inside `V∖Y`, `a = β` on the pairs across,
  for some `Y` with `2|Y| = n` and some reals `α ≠ β` (Definition `def:twin`).
* `bisection_fix_iff`, `bisection_orbit`: a bisection vector's stabiliser is `W_Y`, and
  `2·|Orb(a)| = C(n, n/2)` (`lem:twin`(e), the orbit part), for every `n ≥ 2`.
* `Prim1012 n` — **an isolated hypothesis, not proved in Lean** — is `lem:prim1012` for one `n`:
  every non-constant `a ∈ ℝ^{E_n}` whose stabiliser is primitive on the vertices has
  `|Orb(a)| > C(n, n/2)`. The paper proves it for `n = 10, 12` by exhaustive computer enumeration
  of regular graphs (`geng`, `countg --a`); that computation is not checked here. Every theorem
  below that needs it takes `n = 10 ∨ n = 12 → Prim1012 n` as an explicit hypothesis, so for
  `n = 11` and every `n ≥ 13` it is vacuous.
* `orbit_bound_O` (Corollary O): `n ≥ 10`, `1 ≤ k ≤ n/2`, no support of size `< k` ⇒
  `|Orb(a)| ≥ C(n,k)` unless `a` is a bisection vector, and then `2·|Orb(a)| = C(n,n/2)`.
* `corM2` (every `n ≥ 9`, `1 ≤ k ≤ n/4`, unconditional), `corM3` (odd `n ≥ 11`, unconditional),
  `lemB2` (even `n ≥ 10`).

The proofs go through `theoremM`, plus `lem:altsupp` (`exists_support_of_alt`) to turn case (i) into a small
support. The paper's proof of `cor:O` first splits on the largest twin class (step O:1); here
Theorem M is applied directly at the given `k`, so step O:1 is not needed.
-/

namespace SymmetricThresholdCircuits

open Nat Equiv MulAction
open scoped Classical Pointwise

variable {n : ℕ}

/-! ## Bisection vectors -/

/-- `a` is a bisection vector (Definition `def:twin`). -/
def IsBisection (a : Wt n) : Prop :=
  ∃ Y : Finset (Fin n), 2 * Y.card = n ∧ ∃ α β : ℝ, α ≠ β ∧
    ∀ (e : Edge n) (u v : Fin n), e.1 = s(u, v) → a e = if (u ∈ Y ↔ v ∈ Y) then α else β

/-- **`lem:prim1012` for one `n`, as a hypothesis** (not proved in Lean; see the header). -/
def Prim1012 (n : ℕ) : Prop :=
  ∀ a : Wt n, (∃ e e' : Edge n, a e ≠ a e') →
    IsPreprimitive (stabilizer (Perm (Fin n)) a) (Fin n) →
      n.choose (n / 2) < (orbit (Perm (Fin n)) a).ncard

theorem edge_mk (e : Edge n) : ∃ u v : Fin n, e.1 = s(u, v) := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | h u v => exact ⟨u, v, rfl⟩

theorem wt_eq_abar (a : Wt n) (e : Edge n) : a e = abar a e.1 := by
  unfold abar; rw [dif_neg e.2]

theorem abar_fix {a : Wt n} {σ : Perm (Fin n)} (h : σ • a = a) (u v : Fin n) :
    abar a s(σ u, σ v) = abar a s(u, v) := by
  have := abar_smul σ a s(σ u, σ v)
  rw [h, Sym2.map_mk] at this
  simpa using this

theorem swap_pres (Y : Finset (Fin n)) {p q : Fin n} (h : p ∈ Y ↔ q ∈ Y) :
    ∀ x, Equiv.swap p q x ∈ Y ↔ x ∈ Y := by
  intro x
  by_cases hxp : x = p
  · subst hxp; rw [Equiv.swap_apply_left]; exact h.symm
  by_cases hxq : x = q
  · subst hxq; rw [Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]

theorem mul_pres {Y : Finset (Fin n)} {σ τ : Perm (Fin n)} (hσ : ∀ x, σ x ∈ Y ↔ x ∈ Y)
    (hτ : ∀ x, τ x ∈ Y ↔ x ∈ Y) : ∀ x, (σ * τ) x ∈ Y ↔ x ∈ Y := fun x => by
  rw [Perm.mul_apply, hσ, hτ]

/-- A constant vector has the empty support. -/
theorem isSupport_empty_of_const (a : Wt n) (h : ∀ e e' : Edge n, a e = a e') :
    IsSupport a ∅ := by
  intro π _
  funext e
  rw [smul_wt_apply]
  exact h _ _

/-- Some permutation exchanges `Y` and its complement when `2|Y| = n`. -/
theorem exists_swapper (Y : Finset (Fin n)) (hY : 2 * Y.card = n) :
    ∃ σ : Perm (Fin n), ∀ x, σ x ∈ Y ↔ x ∉ Y := by
  have hc : Fintype.card {x // x ∈ Y} = Fintype.card {x // x ∉ Y} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]; omega
  let e := Fintype.equivOfCardEq hc
  let σ : Perm (Fin n) := (Equiv.sumCompl (· ∈ Y)).symm.trans
    ((Equiv.sumComm _ _).trans ((Equiv.sumCongr e.symm e).trans (Equiv.sumCompl (· ∈ Y))))
  refine ⟨σ, fun x => ?_⟩
  by_cases hx : x ∈ Y
  · have : σ x = (e ⟨x, hx⟩ : Fin n) := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]
    rw [this]
    exact iff_of_false (e ⟨x, hx⟩).2 (not_not.mpr hx)
  · have : σ x = (e.symm ⟨x, hx⟩ : Fin n) := by
      simp [σ, Equiv.sumCompl_symm_apply_of_neg hx]
    rw [this]
    exact iff_of_true (e.symm ⟨x, hx⟩).2 hx

/-- A vector fixed by every permutation preserving `Y` and by one exchanging `Y` with its
complement takes one value on the pairs inside a half and one on the pairs across. -/
theorem bisection_of_W (a : Wt n) (Y : Finset (Fin n)) (hY : 2 * Y.card = n) (hn4 : 4 ≤ n)
    (hW : ∀ σ : Perm (Fin n), (∀ x, σ x ∈ Y ↔ x ∈ Y) → σ • a = a)
    (h₀ : Perm (Fin n)) (h₀a : h₀ • a = a) (h₀s : ∀ x, h₀ x ∈ Y ↔ x ∉ Y) :
    ∃ α β : ℝ, ∀ (e : Edge n) (u v : Fin n), e.1 = s(u, v) →
      a e = if (u ∈ Y ↔ v ∈ Y) then α else β := by
  obtain ⟨y0, hy0, y1, hy1, hy01⟩ := Finset.one_lt_card.mp (show 1 < Y.card by omega)
  obtain ⟨w0, hw0⟩ : ∃ w, w ∉ Y := by
    by_contra hcon
    push Not at hcon
    have : Y = Finset.univ := Finset.eq_univ_of_forall hcon
    rw [this, Finset.card_univ, Fintype.card_fin] at hY
    omega
  refine ⟨abar a s(y0, y1), abar a s(y0, w0), ?_⟩
  have hin : ∀ u v, u ∈ Y → v ∈ Y → u ≠ v → abar a s(u, v) = abar a s(y0, y1) := by
    intro u v hu hv huv
    set τ := Equiv.swap y0 u with hτ
    have hτY : ∀ x, τ x ∈ Y ↔ x ∈ Y := swap_pres Y (iff_of_true hy0 hu)
    have hτ1 : τ y1 ∈ Y := (hτY y1).mpr hy1
    have hσY := mul_pres (swap_pres Y (iff_of_true hτ1 hv)) hτY
    have hne : u ≠ τ y1 := by
      intro h
      have : τ (τ y1) = τ u := by rw [← h]
      rw [hτ, Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact hy01 this.symm
    have e0 : (Equiv.swap (τ y1) v * τ) y0 = u := by
      rw [Perm.mul_apply, hτ, Equiv.swap_apply_left, ← hτ,
        Equiv.swap_apply_of_ne_of_ne hne huv]
    have e1 : (Equiv.swap (τ y1) v * τ) y1 = v := by
      rw [Perm.mul_apply, Equiv.swap_apply_left]
    have := abar_fix (hW _ hσY) y0 y1
    rwa [e0, e1] at this
  have hcross : ∀ u v, u ∈ Y → v ∉ Y → abar a s(u, v) = abar a s(y0, w0) := by
    intro u v hu hv
    have h1 := swap_pres Y (iff_of_true hy0 hu)
    have h2 := swap_pres Y (iff_of_false hw0 hv)
    have hσY := mul_pres h2 h1
    have huw : u ≠ w0 := fun h => hw0 (h ▸ hu)
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    have hwy : w0 ≠ y0 := fun h => hw0 (h ▸ hy0)
    have hwu : w0 ≠ u := fun h => hw0 (h ▸ hu)
    have e0 : (Equiv.swap w0 v * Equiv.swap y0 u) y0 = u := by
      rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huw huv]
    have e1 : (Equiv.swap w0 v * Equiv.swap y0 u) w0 = v := by
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwy hwu, Equiv.swap_apply_left]
    have := abar_fix (hW _ hσY) y0 w0
    rwa [e0, e1] at this
  have hout : ∀ u v, u ∉ Y → v ∉ Y → u ≠ v → abar a s(u, v) = abar a s(y0, y1) := by
    intro u v hu hv huv
    have hu' : h₀⁻¹ u ∈ Y := by
      by_contra h
      have := (h₀s (h₀⁻¹ u)).mpr h
      rw [show h₀ (h₀⁻¹ u) = u by simp] at this
      exact hu this
    have hv' : h₀⁻¹ v ∈ Y := by
      by_contra h
      have := (h₀s (h₀⁻¹ v)).mpr h
      rw [show h₀ (h₀⁻¹ v) = v by simp] at this
      exact hv this
    have hne : h₀⁻¹ u ≠ h₀⁻¹ v := fun h => huv (h₀⁻¹.injective h)
    have := abar_fix h₀a (h₀⁻¹ u) (h₀⁻¹ v)
    rw [show h₀ (h₀⁻¹ u) = u by simp, show h₀ (h₀⁻¹ v) = v by simp] at this
    rw [this]
    exact hin _ _ hu' hv' hne
  intro e u v he
  have huv : u ≠ v := by
    intro h
    apply e.2
    rw [he, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  rw [wt_eq_abar a e, he]
  by_cases hu : u ∈ Y <;> by_cases hv : v ∈ Y
  · simp only [hu, hv, iff_self, if_true]; exact hin u v hu hv huv
  · simp only [hu, hv, iff_false, not_true_eq_false, if_false]; exact hcross u v hu hv
  · simp only [hu, hv, false_iff, not_true_eq_false, if_false]
    rw [abar_comm]; exact hcross v u hv hu
  · simp only [hu, hv, iff_self, if_true]; exact hout u v hu hv huv

theorem bisection_val {a : Wt n} {Y : Finset (Fin n)} {α β : ℝ}
    (h : ∀ (e : Edge n) (u v : Fin n), e.1 = s(u, v) → a e = if (u ∈ Y ↔ v ∈ Y) then α else β)
    (u v : Fin n) (huv : u ≠ v) : abar a s(u, v) = if (u ∈ Y ↔ v ∈ Y) then α else β := by
  have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by
    rw [Sym2.mk_isDiag_iff]; exact huv
  have := h ⟨s(u, v), hnd⟩ u v rfl
  rw [wt_eq_abar a ⟨s(u, v), hnd⟩] at this
  exact this

/-- `lem:twin`(e), stabiliser part: the stabiliser of a bisection vector is `W_Y`. -/
theorem bisection_fix_iff {a : Wt n} {Y : Finset (Fin n)} {α β : ℝ} (hαβ : α ≠ β)
    (hY1 : 1 ≤ Y.card)
    (h : ∀ (e : Edge n) (u v : Fin n), e.1 = s(u, v) → a e = if (u ∈ Y ↔ v ∈ Y) then α else β)
    (σ : Perm (Fin n)) :
    σ • a = a ↔ ((∀ x, σ x ∈ Y ↔ x ∈ Y) ∨ (∀ x, σ x ∈ Y ↔ x ∉ Y)) := by
  have hval := bisection_val h
  constructor
  · intro hfix
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    have key : ∀ x, x ≠ y0 → ((σ y0 ∈ Y ↔ σ x ∈ Y) ↔ (y0 ∈ Y ↔ x ∈ Y)) := by
      intro x hx
      have := abar_fix hfix y0 x
      rw [hval _ _ (σ.injective.ne (Ne.symm hx)), hval _ _ (Ne.symm hx)] at this
      split_ifs at this with h1 h2 h2
      · exact iff_of_true h1 h2
      · exact absurd this hαβ
      · exact absurd this.symm hαβ
      · exact iff_of_false h1 h2
    by_cases hs : σ y0 ∈ Y
    · left
      intro x
      by_cases hx : x = y0
      · subst hx; exact iff_of_true hs hy0
      · have := key x hx; tauto
    · right
      intro x
      by_cases hx : x = y0
      · subst hx; exact iff_of_false hs (not_not.mpr hy0)
      · have := key x hx; tauto
  · intro hσ
    have hinv : (∀ x, σ⁻¹ x ∈ Y ↔ x ∈ Y) ∨ (∀ x, σ⁻¹ x ∈ Y ↔ x ∉ Y) := by
      rcases hσ with h | h
      · left; intro x
        have := h (σ⁻¹ x)
        rw [show σ (σ⁻¹ x) = x by simp] at this
        exact this.symm
      · right; intro x
        have := h (σ⁻¹ x)
        rw [show σ (σ⁻¹ x) = x by simp] at this
        tauto
    apply wt_eq_of_abar
    intro z
    rw [abar_smul]
    induction z using Sym2.ind with
    | h u v =>
      rw [Sym2.map_mk]
      by_cases huv : u = v
      · subst huv; rw [abar_diag, abar_diag]
      · rw [hval _ _ (σ⁻¹.injective.ne huv), hval _ _ huv]
        have key : (σ⁻¹ u ∈ Y ↔ σ⁻¹ v ∈ Y) ↔ (u ∈ Y ↔ v ∈ Y) := by
          rcases hinv with h | h <;> rw [h u, h v] <;> tauto
        by_cases hc : (u ∈ Y ↔ v ∈ Y)
        · rw [if_pos (key.mpr hc), if_pos hc]
        · rw [if_neg (fun h' => hc (key.mp h')), if_neg hc]

/-- `lem:twin`(e), orbit part: a bisection vector has `2·|Orb(a)| = C(n, n/2)`. -/
theorem bisection_orbit {a : Wt n} (ha : IsBisection a) (hn : 2 ≤ n) :
    2 * (orbit (Perm (Fin n)) a).ncard = n.choose (n / 2) := by
  obtain ⟨Y, hY, α, β, hαβ, h⟩ := ha
  have hY1 : 1 ≤ Y.card := by omega
  set H := stabilizer (Perm (Fin n)) a with hH
  have hiff := bisection_fix_iff hαβ hY1 h
  have hmemH : ∀ σ, σ ∈ H ↔ ((∀ x, σ x ∈ Y ↔ x ∈ Y) ∨ (∀ x, σ x ∈ Y ↔ x ∉ Y)) := fun σ => by
    rw [hH, mem_stabilizer_iff]; exact hiff σ
  obtain ⟨h₀, h₀s⟩ := exists_swapper Y hY
  have hc := card_eq_two_mul_inf H Y hY1 (fun σ hσ => (hmemH σ).mp hσ) h₀
    ((hmemH h₀).mpr (Or.inr h₀s)) h₀s
  have hPH : stabilizer (Perm (Fin n)) (Y : Set (Fin n)) ≤ H := fun σ hσ =>
    (hmemH σ).mpr (Or.inl ((mem_stab_set_iff Y σ).mp hσ))
  rw [inf_eq_right.mpr hPH, card_stab_set, show n - Y.card = Y.card by omega] at hc
  have hcard : Nat.card H * H.index = n ! := by
    rw [Subgroup.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hmid : n.choose Y.card * Y.card ! * Y.card ! = n ! := by
    have := Nat.choose_mul_factorial_mul_factorial (show Y.card ≤ n by omega)
    rwa [show n - Y.card = Y.card by omega] at this
  rw [← index_stabilizer, ← hH, show n / 2 = Y.card by omega]
  have hpos : 0 < Y.card ! * Y.card ! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc 2 * H.index * (Y.card ! * Y.card !) = Nat.card H * H.index := by rw [hc]; ring
    _ = n.choose Y.card * (Y.card ! * Y.card !) := by rw [hcard, ← hmid]; ring

/-- A bisection vector has a support of size `n/2` (one half). -/
theorem bisection_support {a : Wt n} (ha : IsBisection a) :
    ∃ S : Finset (Fin n), IsSupport a S ∧ 2 * S.card = n := by
  obtain ⟨Y, hY, α, β, hαβ, h⟩ := ha
  by_cases hY0 : Y.card = 0
  · -- `n = 0`: there are no edges
    refine ⟨Y, fun π _ => ?_, hY⟩
    funext e
    exfalso
    have : n = 0 := by omega
    subst this
    obtain ⟨u, _, _⟩ := edge_mk e
    exact Fin.elim0 u
  refine ⟨Y, fun π hπ => ?_, hY⟩
  apply (bisection_fix_iff hαβ (by omega) h π).mpr
  left
  intro x
  by_cases hx : x ∈ Y
  · rw [hπ x hx]
  · refine iff_of_false ?_ hx
    intro hpx
    have : π (π x) = π x := hπ _ hpx
    exact hx (π.injective this ▸ hpx)

theorem not_bisection_of_support {a : Wt n} (h : ∀ S, IsSupport a S → n / 2 + 1 ≤ S.card) :
    ¬ IsBisection a := by
  intro hb
  obtain ⟨S, hS, hS2⟩ := bisection_support hb
  have := h S hS
  omega

theorem even_of_bisection {a : Wt n} (h : IsBisection a) : Even n := by
  obtain ⟨Y, hY, -⟩ := h
  exact ⟨Y.card, by omega⟩

/-! ## Corollary O, Lemma B2, Corollaries M2 and M3 -/

/-- Theorem M applied to a stabiliser: the three cases, with case (i) already turned into a
contradiction by `lem:altsupp`. -/
theorem stab_cases {n k : ℕ} (hn : 9 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (a : Wt n)
    (ha : ∀ S, IsSupport a S → k ≤ S.card)
    (hlt : (orbit (Perm (Fin n)) a).ncard < n.choose k) :
    (n.choose (n / 2) < 2 * n.choose k ∧ IsBisection a) ∨
    (IsPreprimitive (stabilizer (Perm (Fin n)) a) (Fin n) ∧ (∃ e e' : Edge n, a e ≠ a e') ∧
      (n - n / 2)! ≤ (orbit (Perm (Fin n)) a).ncard) := by
  have hnc : ∃ e e' : Edge n, a e ≠ a e' := by
    by_contra hcon
    push Not at hcon
    have := ha ∅ (isSupport_empty_of_const a hcon)
    simp at this; omega
  have hI : (stabilizer (Perm (Fin n)) a).index < n.choose k := by
    rwa [index_stabilizer]
  rcases theoremM hn hk hkn _ hI with ⟨T, hT, hle⟩ | ⟨_, hlt2, _, Y, hY, hiff⟩ | ⟨hprim, _, hidx⟩
  · exfalso
    obtain ⟨S, hS, hSc⟩ := exists_support_of_alt a T hle (by omega)
    have := ha S hS
    omega
  · left
    refine ⟨hlt2, ?_⟩
    have hW : ∀ σ : Perm (Fin n), (∀ x, σ x ∈ Y ↔ x ∈ Y) → σ • a = a := fun σ hσ =>
      mem_stabilizer_iff.mp ((hiff σ).mpr (Or.inl hσ))
    obtain ⟨h₀, h₀s⟩ := exists_swapper Y hY
    have h₀a : h₀ • a = a := mem_stabilizer_iff.mp ((hiff h₀).mpr (Or.inr h₀s))
    obtain ⟨α, β, hab⟩ := bisection_of_W a Y hY (by omega) hW h₀ h₀a h₀s
    refine ⟨Y, hY, α, β, ?_, hab⟩
    intro hαβ
    obtain ⟨e, e', hee⟩ := hnc
    apply hee
    obtain ⟨u, v, huv⟩ := edge_mk e
    obtain ⟨u', v', huv'⟩ := edge_mk e'
    rw [hab e u v huv, hab e' u' v' huv']
    split_ifs <;> simp [hαβ]
  · right
    exact ⟨hprim, hnc, by rwa [← index_stabilizer]⟩

/-- **Corollary O** (`cor:O`): for every `n ≥ 10`, every `1 ≤ k ≤ n/2` and every `a` with no
support of size less than `k`, `|Orb(a)| ≥ C(n,k)` unless `a` is a bisection vector (then `n`
is even and `|Orb(a)| = ½·C(n,n/2)`). Uses `lem:prim1012` only at `n = 10, 12`. -/
theorem orbit_bound_O {n k : ℕ} (hn : 10 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (hP : n = 10 ∨ n = 12 → Prim1012 n) (a : Wt n) (ha : ∀ S, IsSupport a S → k ≤ S.card) :
    (¬ IsBisection a → n.choose k ≤ (orbit (Perm (Fin n)) a).ncard) ∧
      (IsBisection a → Even n ∧ 2 * (orbit (Perm (Fin n)) a).ncard = n.choose (n / 2)) := by
  refine ⟨fun hnb => ?_, fun hb => ⟨even_of_bisection hb, bisection_orbit hb (by omega)⟩⟩
  by_contra hlt
  push Not at hlt
  rcases stab_cases (by omega) hk hkn a ha hlt with ⟨_, hb⟩ | ⟨hprim, hnc, hidx⟩
  · exact hnb hb
  · have hkmid : n.choose k ≤ n.choose (n / 2) := Nat.choose_le_middle k n
    by_cases h1012 : n = 10 ∨ n = 12
    · have := hP h1012 a hnc hprim
      omega
    · have := choose_le_half_factorial (n := n) (k := k) (by omega)
      omega

/-- **Corollary M1** (`cor:M1`): every `n ≥ 9`, every `1 ≤ k ≤ n/4`, every `H ≤ S_n` with
`[S_n : H] < C(n,k)` contains `A_(T) = Fix(T) ∩ A_n` for some `|T| < k`. Unconditional. -/
theorem corM1 {n k : ℕ} (hn : 9 ≤ n) (hk : 1 ≤ k) (hk4 : 4 * k ≤ n)
    (H : Subgroup (Perm (Fin n))) (hI : H.index < n.choose k) :
    ∃ T : Set (Fin n), T.ncard < k ∧
      fixingSubgroup (Perm (Fin n)) T ⊓ alternatingGroup (Fin n) ≤ H := by
  rcases theoremM hn hk (by omega) H hI with h | ⟨_, hlt2, _⟩ | ⟨_, _, hidx⟩
  · exact h
  · exfalso
    have h1 := Lax461425Proofs.DM.choose_ge (n := n) (r := k) (δ := n / 4) (by omega) (by omega)
    have h2 := two_mul_choose_quarter_le (n := n) (by omega)
    omega
  · exfalso
    have := choose_le_half_factorial_quarter hn hk4
    omega

/-- **Corollary M2** (`cor:M2`): every `n ≥ 9`, `1 ≤ k ≤ n/4`. Unconditional. -/
theorem corM2 {n k : ℕ} (hn : 9 ≤ n) (hk : 1 ≤ k) (hk4 : 4 * k ≤ n) (a : Wt n)
    (ha : ∀ S, IsSupport a S → k ≤ S.card) :
    n.choose k ≤ (orbit (Perm (Fin n)) a).ncard := by
  by_contra hlt
  push Not at hlt
  rcases stab_cases hn hk (by omega) a ha hlt with ⟨hlt2, _⟩ | ⟨_, _, hidx⟩
  · have h1 := Lax461425Proofs.DM.choose_ge (n := n) (r := k) (δ := n / 4) (by omega) (by omega)
    have h2 := two_mul_choose_quarter_le (n := n) (by omega)
    omega
  · have := choose_le_half_factorial_quarter hn hk4
    omega

/-- **Corollary M3** (`cor:M3`): every odd `n ≥ 11`. Unconditional. -/
theorem corM3 {n : ℕ} (hn : 11 ≤ n) (hodd : Odd n) (a : Wt n)
    (ha : ∀ S, IsSupport a S → n / 2 ≤ S.card) :
    n.choose (n / 2) ≤ (orbit (Perm (Fin n)) a).ncard := by
  have hev : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  refine (orbit_bound_O (k := n / 2) (by omega) (by omega) (by omega) ?_ a ha).1
    (fun hb => hev (even_of_bisection hb))
  rintro (rfl | rfl) <;> exact absurd (by decide) hev

/-- **Lemma B2** (`lem:B2`): for every even `n = 2k ≥ 10`, a vector with no support of size
`< k` and `|Orb(a)| < C(n,k)` is a bisection vector with `2·|Orb(a)| = C(n,k)`. -/
theorem lemB2 {n k : ℕ} (hn : 10 ≤ n) (hnk : n = 2 * k) (hP : n = 10 ∨ n = 12 → Prim1012 n)
    (a : Wt n) (ha : ∀ S, IsSupport a S → k ≤ S.card)
    (hlt : (orbit (Perm (Fin n)) a).ncard < n.choose k) :
    IsBisection a ∧ 2 * (orbit (Perm (Fin n)) a).ncard = n.choose k := by
  have hO := orbit_bound_O (k := k) hn (by omega) (by omega) hP a ha
  have hb : IsBisection a := by
    by_contra hnb
    have := hO.1 hnb
    omega
  refine ⟨hb, ?_⟩
  have := (hO.2 hb).2
  rwa [show n / 2 = k by omega] at this

end SymmetricThresholdCircuits
