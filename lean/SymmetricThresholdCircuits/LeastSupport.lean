import SymmetricThresholdCircuits.Lemma2
import SymmetricThresholdCircuits.Guards
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The least support level `c*` and fooling pairs (Definition `def:cstar`, Lemma E)

Long version, Section 2, Definition `def:cstar`: `c*(f_n)` is the least `c ≥ 0` such that
some symmetric circuit computes `f` on every `n`-vertex graph with every bottom vector having a
support of size at most `c`.

Lemma E (`lem:E`) is used only in the direction (i) ⇒ (iii): a circuit with small supports
admits no fooling pair. Profiles are replaced by *local sums*: for a finite index type `α`,
`localSum α F G = Σ_{ι : α ↪ V} F(G[ι], d_G ∘ ι)`. A signed measure `ρ` on graphs is
*orthogonal at level `c`* if `Σ_G ρ(G)·localSum α F G = 0` for every `α` with `|α| ≤ c` and
every `F`. This is equivalent to the paper's `Σ_G ρ(G) p_c(G) = 0` (each local sum with
`|α| = c` is a fixed linear function of `p_c`, and conversely each coordinate of `p_c` is a
multiple of one local sum; lower levels follow by step P.1). The Lean statements below use only
the local form, so that equivalence is not needed inside Lean.
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n : ℕ}

/-! ## Local sums and fooling pairs -/

/-- `Σ_{ι : α ↪ V} F(G[ι], d_G ∘ ι)`: what a symmetric circuit with supports of size `|α|` can
read, summed over all placements. -/
noncomputable def localSum (α : Type) [Fintype α] [DecidableEq α]
    (F : SimpleGraph α → (α → ℕ) → ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ ι : α ↪ Fin n, F (G.comap ⇑ι) (fun i => deg G (ι i))

/-- Orthogonality to every local sum with exactly `k` read vertices. -/
def OrthAt (n k : ℕ) (ρ : SimpleGraph (Fin n) → ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = k →
    ∀ F : SimpleGraph α → (α → ℕ) → ℝ, ∑ G, ρ G * localSum α F G = 0

/-- Orthogonality at level `c`: to every local sum reading at most `c` vertices. -/
def Orth (n c : ℕ) (ρ : SimpleGraph (Fin n) → ℝ) : Prop := ∀ k ≤ c, OrthAt n k ρ

/-- A fooling pair for `f` at level `c` (Definition `def:fooling`), written as the signed
measure `ρ = μ₁ − μ₀` (unnormalised): nonzero, supported on one edge-count slice, positive only
on yes-graphs, negative only on no-graphs, and orthogonal at level `c`. -/
structure IsFooling (f : SimpleGraph (Fin n) → Prop) (c : ℕ) (ρ : SimpleGraph (Fin n) → ℝ) :
    Prop where
  ne : ∃ G, ρ G ≠ 0
  slice : ∃ m, ∀ G, ρ G ≠ 0 → ecount G = m
  pos : ∀ G, 0 < ρ G → f G
  neg : ∀ G, ρ G < 0 → ¬ f G
  orth : Orth n c ρ

/-! ## The least support level -/

/-- Some symmetric circuit computes `f` with every bottom vector having a support of size at
most `c`. -/
def LevelOK (f : SimpleGraph (Fin n) → Prop) (c : ℕ) : Prop :=
  ∃ C : Circuit n, C.Symmetric ∧ C.Computes f ∧
    ∀ j, ∃ S : Finset (Fin n), IsSupport (C.a j) S ∧ S.card ≤ c

/-- **`c*(f_n)`** (Definition `def:cstar`): the least `c` with `LevelOK f c`. (`sInf ∅ = 0`
never arises for the properties below: `levelOK_of_invariant` gives `LevelOK f n` for every
relabelling-invariant `f`.) -/
noncomputable def cstar (f : SimpleGraph (Fin n) → Prop) : ℕ := sInf {c | LevelOK f c}

/-- Every vector has the support `V`. -/
theorem isSupport_univ (a : Wt n) : IsSupport a univ := by
  intro π hπ
  have : π = 1 := Equiv.ext fun v => hπ v (mem_univ v)
  rw [this, one_smul]

theorem levelOK_of_invariant (f : SimpleGraph (Fin n) → Prop)
    (hf : ∀ (π : Equiv.Perm (Fin n)) G, f (π • G) ↔ f G) : LevelOK f n := by
  obtain ⟨C, -, hs, hc⟩ := exists_symmetric_circuit f hf
  exact ⟨C, hs, hc, fun j => ⟨univ, isSupport_univ _, by simp⟩⟩

theorem cstar_le {f : SimpleGraph (Fin n) → Prop} {c : ℕ} (h : LevelOK f c) : cstar f ≤ c :=
  Nat.sInf_le h

theorem levelOK_cstar {f : SimpleGraph (Fin n) → Prop} (hne : ∃ c, LevelOK f c) :
    LevelOK f (cstar f) :=
  Nat.sInf_mem (s := {c | LevelOK f c}) hne

/-- Lower bounds on `c*`: if every symmetric circuit for `f` has a bottom vector with no
support of size less than `c`, then `c ≤ c*(f)`. -/
theorem le_cstar {f : SimpleGraph (Fin n) → Prop} {c : ℕ} (hne : ∃ c, LevelOK f c)
    (h : ∀ C : Circuit n, C.Symmetric → C.Computes f →
      ∃ j, ∀ S, IsSupport (C.a j) S → c ≤ S.card) : c ≤ cstar f := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hs, hc, hS⟩ := levelOK_cstar hne
  obtain ⟨j, hj⟩ := h C hs hc
  obtain ⟨S, hSs, hSc⟩ := hS j
  have := hj S hSs
  omega

/-- The "equivalently" clause of Definition `def:cstar`: when `c*(f) ≥ 1`, every symmetric
circuit for `f` has a bottom vector with no support of size less than `c*(f)`. (For `c* = 0`
the clause would fail only for a circuit with no gates.) -/
theorem cstar_lower {f : SimpleGraph (Fin n) → Prop} (hpos : 0 < cstar f) (C : Circuit n)
    (hs : C.Symmetric) (hc : C.Computes f) :
    ∃ j, ∀ S, IsSupport (C.a j) S → cstar f ≤ S.card := by
  by_contra hcon
  push Not at hcon
  have hOK : LevelOK f (cstar f - 1) := by
    refine ⟨C, hs, hc, fun j => ?_⟩
    obtain ⟨S, hS, hlt⟩ := hcon j
    exact ⟨S, hS, by omega⟩
  have := cstar_le hOK
  omega

/-! ## Lemma E, direction (i) ⇒ (iii): small supports admit no fooling pair -/

theorem card_embedding_fin_zero : Fintype.card (Fin 0 ↪ Fin n) = 1 := by
  rw [Fintype.card_embedding_eq]; simp

theorem sum_eq_zero_of_orthAt_zero {ρ : SimpleGraph (Fin n) → ℝ} (h : OrthAt n 0 ρ) :
    ∑ G, ρ G = 0 := by
  have := h (Fin 0) (by simp) (fun _ _ => 1)
  simpa [localSum, card_embedding_fin_zero] using this

/-- On one edge-count slice, the top sum of a symmetric circuit whose gates have the supports
`S j` is a combination of local sums reading `|S j|` vertices (Lemma 1 with step A.2). -/
theorem L_local (C : Circuit n) (hsym : C.Symmetric) (S : Fin C.s → Finset (Fin n))
    (hS : ∀ j, IsSupport (C.a j) (S j)) (m : ℕ) :
    ∃ F : ∀ j, SimpleGraph (Fin (S j).card) → (Fin (S j).card → ℕ) → ℝ,
      ∀ G, ecount G = m → C.L G = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ j, C.w j * localSum (Fin (S j).card) (F j) G := by
  have h := fun j => lemmaA2 (C.a j) (C.θ j) (S j) (hS j) m
  choose F hF using h
  refine ⟨F, fun G hG => ?_⟩
  rw [C.L_eq_avg hsym G, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.mul_sum, hF j G hG]
  rfl

/-- **Lemma E, (i) ⇒ (iii), in contrapositive form.** If `ρ` is a fooling pair for `f` at
level `c`, then every symmetric circuit computing `f` has a bottom vector with no support of
size at most `c`. -/
theorem support_gt_of_fooling {f : SimpleGraph (Fin n) → Prop} {c : ℕ}
    {ρ : SimpleGraph (Fin n) → ℝ} (hρ : IsFooling f c ρ) (C : Circuit n) (hsym : C.Symmetric)
    (hC : C.Computes f) : ∃ j, ∀ S, IsSupport (C.a j) S → c < S.card := by
  by_contra hcon
  push Not at hcon
  choose S hS hSc using hcon
  obtain ⟨m, hm⟩ := hρ.slice
  obtain ⟨F, hF⟩ := L_local C hsym S hS m
  set K := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹
  have h1 : ∑ G, ρ G * C.L G = 0 := by
    have e : ∀ G, ρ G * C.L G =
        ∑ j, K * C.w j * (ρ G * localSum (Fin (S j).card) (F j) G) := by
      intro G
      by_cases h : ρ G = 0
      · simp [h]
      · rw [hF G (hm G h), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    rw [Finset.sum_congr rfl (fun G _ => e G), Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [← Finset.mul_sum, hρ.orth (S j).card (hSc j) (Fin (S j).card) (by simp) (F j),
      mul_zero]
  have h0 : ∑ G, ρ G = 0 := sum_eq_zero_of_orthAt_zero (hρ.orth 0 (Nat.zero_le _))
  have h2 : ∑ G, ρ G * (C.L G - C.θtop) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, h1, ← Finset.sum_mul, h0]
    ring
  have hnn : ∀ G, 0 ≤ ρ G * (C.L G - C.θtop) := by
    intro G
    rcases lt_trichotomy (ρ G) 0 with h | h | h
    · have hna : ¬ C.Accepts G := fun ha => hρ.neg G h ((hC G).mp ha)
      unfold Circuit.Accepts at hna
      push Not at hna
      nlinarith
    · simp [h]
    · have ha : C.Accepts G := (hC G).mpr (hρ.pos G h)
      unfold Circuit.Accepts at ha
      nlinarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => hnn G)).mp h2
  have hpos : ∀ G, 0 ≤ ρ G := by
    intro G
    by_contra hneg
    push Not at hneg
    have hz := hall G (mem_univ _)
    have hna : ¬ C.Accepts G := fun ha => hρ.neg G hneg ((hC G).mp ha)
    unfold Circuit.Accepts at hna
    push Not at hna
    have : 0 < ρ G * (C.L G - C.θtop) := mul_pos_of_neg_of_neg hneg (by linarith)
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => hpos G)).mp h0
  obtain ⟨G, hG⟩ := hρ.ne
  exact hG (hz G (mem_univ _))

/-- A fooling pair at level `c` gives `c* ≥ c + 1`. -/
theorem succ_le_cstar_of_fooling {f : SimpleGraph (Fin n) → Prop} {c : ℕ}
    {ρ : SimpleGraph (Fin n) → ℝ} (hne : ∃ c, LevelOK f c) (hρ : IsFooling f c ρ) :
    c + 1 ≤ cstar f :=
  le_cstar hne fun C hs hc => by
    obtain ⟨j, hj⟩ := support_gt_of_fooling hρ C hs hc
    exact ⟨j, fun S hS => hj S hS⟩

/-! ## The three targets are relabelling invariant, so `c*` is attained -/

theorem levelOK_ISO : LevelOK (ParityISO (n := n)) n :=
  levelOK_of_invariant _ (fun π G => by simp [ParityISO, isoCount_smul])

theorem levelOK_TRI : LevelOK (ParityTRI (n := n)) n :=
  levelOK_of_invariant _ (fun π G => by simp [ParityTRI, triCount_smul])

theorem levelOK_COMP : LevelOK (ParityCOMP (n := n)) n :=
  levelOK_of_invariant _ (fun π G => by simp [ParityCOMP, compCount_smul])

end SymmetricThresholdCircuits
