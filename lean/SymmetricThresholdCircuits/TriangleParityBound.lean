import SymmetricThresholdCircuits.DisjointUnion

/-!
# Theorem E3: `c*(⊕TRI_n) ≥ 7⌊n/10⌋ + max(0, (n mod 10) − 3)` for every `n ≥ 4`

Theorem `thm:E3` (marked as a computation in the paper). Steps E3.2–E3.5 and Lemma P
are proved in Lean (`DisjointUnion.lean`). Step E3.1, the exact fooling certificates for `p = 4,…,10`
found by linear programming and re-checked by `verify.py` (paper, Appendix on computations),
is **not** checked inside Lean for `p = 5,…,10`: those six certificates are the single named
hypothesis `TriBaseCertificates`, an explicit argument of every theorem below (not an `axiom`).
The case `p = 4` (level 0) is proved in Lean (`triBase_four`), from the hard family
`K₃+K₁` / `K_{1,3}`.

In ℕ, `n % 10 - 3` is truncated subtraction, which equals `max(0, (n mod 10) − 3)`.
-/

namespace SymmetricThresholdCircuits

open Finset

/-- **Hypothesis (step E3.1 for `p ≥ 5`, computer-checked outside Lean).** For each
`p = 5, …, 10` there is
a fooling pair for `⊕TRI_p` at level `p − 4`: a nonzero real signed measure on labelled graphs
on `p` vertices, supported on one edge-count slice, positive only on graphs with an odd number
of triangles and negative only on graphs with an even number, with
`Σ_G ρ(G) · Σ_{ι : α ↪ [p]} F(G[ι], d_G ∘ ι) = 0` for every finite `α` with `|α| ≤ p − 4` and
every `F`. (Equivalently `Σ_G ρ(G) p_{p−4}(G) = 0` for the profile vector `p_{p−4}`; the
certificates are stated in that form, in the slices `m = 4, 5, 8, 9, 10` for `p = 5,…,9` and
`m = 15` for `p = 10`.) -/
def TriBaseCertificates : Prop :=
  ∀ p : ℕ, 5 ≤ p → p ≤ 10 →
    ∃ ρ : SimpleGraph (Fin p) → ℝ, IsFooling (ParityTRI (n := p)) (p - 4) ρ

/-- There is a fooling pair for `⊕TRI_n` at level `c`. -/
def FoolTRI (n c : ℕ) : Prop := ∃ ρ : SimpleGraph (Fin n) → ℝ, IsFooling (ParityTRI (n := n)) c ρ

/-- Step E3.1 for `p = 4`, proved: `K₃+K₁` against `K_{1,3}` (a cube of dimension 1). -/
theorem triBase_four : FoolTRI 4 0 := by
  obtain ⟨κ, hκ⟩ := hard_tri 4
  have h := cube_fooling (ParityTRI (n := 4)) 1 le_rfl (fun S => hard 4 S.card) (fun _ => 0)
    (fun S _ i hi _ => by
      have : i = 0 := by simpa using hi
      subst this
      exact ⟨fun _ _ hx => absurd rfl hx, fun _ hv => absurd rfl hv⟩)
    (ecount (hard 4 0)) (fun S _ => hard_ecount 4 S.card) κ
    (fun S hS => by
      have : S.card ≤ 1 := by simpa using card_le_card hS
      unfold ParityTRI
      rw [hκ S.card (by simpa using this)])
  unfold FoolTRI
  simpa using h

theorem foolTRI_cast {a b c d : ℕ} (h : a = b) (hc : c = d) (hf : FoolTRI a c) : FoolTRI b d := by
  subst h hc; exact hf

/-- Lemma P for triangles. -/
theorem foolTRI_add {n₁ n₂ c₁ c₂ : ℕ} (h₁ : FoolTRI n₁ c₁) (h₂ : FoolTRI n₂ c₂) :
    FoolTRI (n₁ + n₂) (c₁ + c₂ + 1) := by
  obtain ⟨ρ₁, hρ₁⟩ := h₁
  obtain ⟨ρ₂, hρ₂⟩ := h₂
  exact lemmaP_parity triCount triCount triCount (fun G₁ G₂ => triCount_dsum G₁ G₂) hρ₁ hρ₂

/-- Step E3.2: padding with an isolated vertex. -/
theorem foolTRI_pad {n c : ℕ} (h : FoolTRI n c) : FoolTRI (n + 1) c := by
  obtain ⟨ρ, hρ⟩ := h
  exact pad_parity triCount triCount
    (fun G₁ G₂ => by rw [triCount_dsum, triCount_fin_one, add_zero]) hρ

theorem foolTRI_pads {n c : ℕ} (h : FoolTRI n c) (j : ℕ) : FoolTRI (n + j) c := by
  induction j with
  | zero => exact h
  | succ j ih => exact foolTRI_pad ih

theorem foolTRI_base (hb : TriBaseCertificates) {p : ℕ} (h4 : 4 ≤ p) (h10 : p ≤ 10) :
    FoolTRI p (p - 4) := by
  by_cases hp : p = 4
  · subst hp; exact triBase_four
  · exact hb p (by omega) h10

theorem foolTRI_mul (hb : TriBaseCertificates) (q : ℕ) (hq : 1 ≤ q) :
    FoolTRI (10 * q) (7 * q - 1) := by
  induction q, hq using Nat.le_induction with
  | base => exact foolTRI_cast (by norm_num) (by norm_num) (foolTRI_base hb (by norm_num) le_rfl)
  | succ q hq ih =>
    exact foolTRI_cast (by ring) (by omega) (foolTRI_add ih (foolTRI_base hb (by norm_num) le_rfl))

/-- The fooling pair behind Theorem E3 (step E3.3). -/
theorem thmE3_fooling (hb : TriBaseCertificates) {n : ℕ} (hn : 4 ≤ n) :
    FoolTRI n (7 * (n / 10) + (n % 10 - 3) - 1) := by
  have hdm : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
  have hr : n % 10 < 10 := Nat.mod_lt n (by norm_num)
  by_cases hq : n / 10 = 0
  · exact foolTRI_cast rfl (by omega) (foolTRI_base hb hn (by omega))
  · by_cases hr4 : 4 ≤ n % 10
    · exact foolTRI_cast hdm (by omega)
        (foolTRI_add (foolTRI_mul hb (n / 10) (by omega)) (foolTRI_base hb hr4 (by omega)))
    · exact foolTRI_cast hdm (by omega) (foolTRI_pads (foolTRI_mul hb (n / 10) (by omega)) _)

/-- **Theorem `thm:E3`, circuit form**, given the base certificates: for every `n ≥ 4`, every
symmetric circuit computing `⊕TRI_n` has a bottom vector with no support of fewer than
`7⌊n/10⌋ + max(0, (n mod 10) − 3)` vertices. -/
theorem thmE3_circuits (hb : TriBaseCertificates) {n : ℕ} (hn : 4 ≤ n) (C : Circuit n)
    (hs : C.Symmetric) (hc : C.Computes ParityTRI) :
    ∃ j, ∀ S, IsSupport (C.a j) S → 7 * (n / 10) + (n % 10 - 3) ≤ S.card := by
  obtain ⟨ρ, hρ⟩ := thmE3_fooling hb hn
  obtain ⟨j, hj⟩ := support_gt_of_fooling hρ C hs hc
  refine ⟨j, fun S hS => ?_⟩
  have := hj S hS
  have : 1 ≤ 7 * (n / 10) + (n % 10 - 3) := by omega
  omega

/-- **Theorem `thm:E3`**, given the base certificates: `c*(⊕TRI_n) ≥ 7⌊n/10⌋ +
max(0, (n mod 10) − 3)` for every `n ≥ 4`. -/
theorem thmE3 (hb : TriBaseCertificates) {n : ℕ} (hn : 4 ≤ n) :
    7 * (n / 10) + (n % 10 - 3) ≤ cstar (ParityTRI (n := n)) :=
  le_cstar ⟨_, levelOK_TRI⟩ (fun C hs hc => thmE3_circuits hb hn C hs hc)

/-- **Corollary of `thm:E3`**: `c*(⊕TRI_n) ≥ ⌊n/2⌋ + 1` for every `n ≥ 10`. -/
theorem thmE3_half (hb : TriBaseCertificates) {n : ℕ} (hn : 10 ≤ n) :
    n / 2 + 1 ≤ cstar (ParityTRI (n := n)) := by
  have := thmE3 hb (by omega : 4 ≤ n)
  omega

/-- **Corollary of `thm:E3`**: `c*(⊕TRI_n) ≥ 0.7·n − 2.1` for every `n ≥ 4`. -/
theorem thmE3_linear (hb : TriBaseCertificates) {n : ℕ} (hn : 4 ≤ n) :
    (0.7 : ℝ) * n - 2.1 ≤ cstar (ParityTRI (n := n)) := by
  have h := thmE3 hb hn
  have h1 : 7 * n ≤ 10 * cstar (ParityTRI (n := n)) + 21 := by omega
  have h2 : (7 : ℝ) * n ≤ 10 * (cstar (ParityTRI (n := n)) : ℝ) + 21 := by exact_mod_cast h1
  norm_num
  linarith

/-! ## Theorem C: the reduction to a fooling pair (the fooling pair itself is not in Lean) -/

/-- **Theorem `thm:C` reduced to its fooling pair.** If `⊕COMP_n` has a fooling pair at level
`n − 4` (the paper's `ρ_n`, steps C.1–C.3 with Lemma Y, which are **not** formalized), then
`c*(⊕COMP_n) ≥ n − 3`. This is only the last line of the paper's proof. -/
theorem thmC_of_fooling {n : ℕ} (hn : 4 ≤ n)
    (h : ∃ ρ : SimpleGraph (Fin n) → ℝ, IsFooling (ParityCOMP (n := n)) (n - 4) ρ) :
    n - 3 ≤ cstar (ParityCOMP (n := n)) := by
  obtain ⟨ρ, hρ⟩ := h
  have := succ_le_cstar_of_fooling ⟨_, levelOK_COMP⟩ hρ
  omega

end SymmetricThresholdCircuits
