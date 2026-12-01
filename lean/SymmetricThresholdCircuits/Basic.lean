import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Definitions and the averaging lemma

The model (edges, weight vectors, graphs and the `S_n` actions; weighted THR∘THR circuits;
symmetry; supports; `⊕ISO`, `⊕TRI`, `⊕COMP`; the hard family `hard n t`) and Lemma 1
(invariance of the top sum, the averaging identity, the orbit-size bound; `lem:avg` of the paper).
The rest of the proof is in `Family.lean`, `Lemma2.lean`, `Lemma4.lean` and `TheoremA.lean`.
-/

namespace SymmetricThresholdCircuits

open Finset

variable {n : ℕ}

/-! ## Edges, weight vectors, graphs, and the action of `S_n` -/

/-- The `C(n,2)` edge slots: unordered pairs of distinct vertices of `Fin n`. -/
abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  simpa using Sym2.card_subtype_not_diag (α := Fin n)

/-- `π {u,v} = {π u, π v}`. -/
def permEdge (π : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨e.1.map π, by rw [Sym2.isDiag_map π.injective]; exact e.2⟩

instance edgeAction : MulAction (Equiv.Perm (Fin n)) (Edge n) where
  smul := permEdge
  one_smul e := by
    apply Subtype.ext
    change Sym2.map (⇑(1 : Equiv.Perm (Fin n))) e.1 = e.1
    simp
  mul_smul π σ e := by
    apply Subtype.ext
    change Sym2.map (⇑(π * σ)) e.1 = Sym2.map π (Sym2.map σ e.1)
    rw [Sym2.map_map]
    rfl

@[simp] theorem smul_edge_val (π : Equiv.Perm (Fin n)) (e : Edge n) :
    (π • e).1 = e.1.map π := rfl

/-- Weight vectors `a ∈ ℝ^{E_n}`. -/
abbrev Wt (n : ℕ) := Edge n → ℝ

/-- `(π a)(e) = a(π⁻¹ e)` (Section 2 of the paper). -/
instance wtAction : MulAction (Equiv.Perm (Fin n)) (Wt n) := arrowAction

@[simp] theorem smul_wt_apply (π : Equiv.Perm (Fin n)) (a : Wt n) (e : Edge n) :
    (π • a) e = a (π⁻¹ • e) := rfl

/-- `π G` has the edge `{π u, π v}` iff `G` has `{u, v}`. -/
instance graphAction : MulAction (Equiv.Perm (Fin n)) (SimpleGraph (Fin n)) where
  smul π G := G.comap ⇑π⁻¹
  one_smul G := by
    ext u v
    change G.Adj ((1 : Equiv.Perm (Fin n))⁻¹ u) ((1 : Equiv.Perm (Fin n))⁻¹ v) ↔ G.Adj u v
    simp
  mul_smul π σ G := by
    ext u v
    change G.Adj ((π * σ)⁻¹ u) ((π * σ)⁻¹ v) ↔ G.Adj (σ⁻¹ (π⁻¹ u)) (σ⁻¹ (π⁻¹ v))
    simp [mul_inv_rev, Equiv.Perm.mul_apply]

@[simp] theorem smul_graph_adj (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (π • G).Adj u v ↔ G.Adj (π⁻¹ u) (π⁻¹ v) := Iff.rfl

/-- The edge-indicator vector `x_G`. -/
noncomputable def ind (G : SimpleGraph (Fin n)) (e : Edge n) : ℝ := by
  classical exact if e.1 ∈ G.edgeSet then 1 else 0

/-- `⟨a, x_G⟩`. -/
noncomputable def dot (a : Wt n) (G : SimpleGraph (Fin n)) : ℝ := ∑ e, a e * ind G e

/-- A bottom gate `[⟨a, x_G⟩ ≥ θ]`, as a real 0/1 value. -/
noncomputable def gate (a : Wt n) (θ : ℝ) (G : SimpleGraph (Fin n)) : ℝ := by
  classical exact if θ ≤ dot a G then 1 else 0

/-- Degree, edge count. -/
noncomputable def deg (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical exact (univ.filter fun u => G.Adj v u).card

noncomputable def ecount (G : SimpleGraph (Fin n)) : ℕ := by
  classical exact (univ.filter fun e : Edge n => e.1 ∈ G.edgeSet).card

/-! ## Weighted depth-2 threshold circuits (Section 2 of the paper) -/

/-- A weighted THR∘THR circuit: `s` bottom gates with weight vectors `a j`, thresholds
`θ j`, top weights `w j`, and a top threshold `θtop`. Arbitrary real weights; no uniformity. -/
structure Circuit (n : ℕ) where
  s : ℕ
  a : Fin s → Wt n
  θ : Fin s → ℝ
  w : Fin s → ℝ
  θtop : ℝ

namespace Circuit

/-- `L(x) = Σ_j w_j [⟨a_j, x⟩ ≥ θ_j]`. -/
noncomputable def L (C : Circuit n) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ j, C.w j * gate (C.a j) (C.θ j) G

/-- Output `[L(x) ≥ θ*]`. -/
def Accepts (C : Circuit n) (G : SimpleGraph (Fin n)) : Prop := C.θtop ≤ C.L G

/-- Correct on every `n`-vertex (labelled) graph. -/
def Computes (C : Circuit n) (f : SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ G, C.Accepts G ↔ f G

/-- `S_n`-symmetric (Section 2 of the paper): for every `π` there is a permutation `σ` of the bottom gates
with `a_{σ j} = π a_j`, `θ_{σ j} = θ_j`, `w_{σ j} = w_j`. -/
def Symmetric (C : Circuit n) : Prop :=
  ∀ π : Equiv.Perm (Fin n), ∃ σ : Equiv.Perm (Fin C.s), ∀ j,
    C.a (σ j) = π • C.a j ∧ C.θ (σ j) = C.θ j ∧ C.w (σ j) = C.w j

end Circuit

/-- `S` is a support of `a`: `Sym(V∖S) ≤ Stab(a)`, i.e. every permutation fixing `S`
pointwise fixes `a`. -/
def IsSupport (a : Wt n) (S : Finset (Fin n)) : Prop :=
  ∀ π : Equiv.Perm (Fin n), (∀ v ∈ S, π v = v) → π • a = a

/-! ## Target properties -/

noncomputable def isoCount (G : SimpleGraph (Fin n)) : ℕ := by
  classical exact (univ.filter fun v => ∀ u, ¬ G.Adj v u).card

noncomputable def triCount (G : SimpleGraph (Fin n)) : ℕ := by
  classical exact (G.cliqueFinset 3).card

noncomputable def compCount (G : SimpleGraph (Fin n)) : ℕ := Nat.card G.ConnectedComponent

/-- `⊕ISO_n`: an odd number of isolated vertices. -/
def ParityISO (G : SimpleGraph (Fin n)) : Prop := Odd (isoCount G)
/-- `⊕TRI_n`: an odd number of triangles. -/
def ParityTRI (G : SimpleGraph (Fin n)) : Prop := Odd (triCount G)
/-- `⊕COMP_n`: an odd number of connected components. -/
def ParityCOMP (G : SimpleGraph (Fin n)) : Prop := Odd (compCount G)

/-! ## The hard family `G_t = t·(K₃+K₁) + (T−t)·K_{1,3} + P_ρ` (Lemma 4, step A.1)

Vertices `0 … 4T−1` (`T = n/4`) form `T` blocks of four; block `b` is `K₃+K₁` (triangle on
positions 0,1,2, position 3 isolated) when `b < t`, and the star `K_{1,3}` centred at
position 0 otherwise. The `ρ = n − 4T ≤ 3` remaining vertices form a path. -/

/-- Within-block adjacency for distinct positions: `true` = `K₃+K₁`, `false` = `K_{1,3}`. -/
def blockAdj : Bool → ℕ → ℕ → Prop
  | true, p, q => p < 3 ∧ q < 3
  | false, p, q => p = 0 ∨ q = 0

theorem blockAdj_comm (b : Bool) (p q : ℕ) : blockAdj b p q ↔ blockAdj b q p := by
  cases b <;> simp [blockAdj, and_comm, or_comm]

def hardAdj (n t : ℕ) (u v : Fin n) : Prop :=
  u ≠ v ∧
    ((u.val < 4 * (n / 4) ∧ v.val < 4 * (n / 4) ∧ u.val / 4 = v.val / 4 ∧
        blockAdj (decide (u.val / 4 < t)) (u.val % 4) (v.val % 4)) ∨
      (4 * (n / 4) ≤ u.val ∧ 4 * (n / 4) ≤ v.val ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)))

/-- `G_t` on `Fin n` (meaningful for `t ≤ n/4`). -/
def hard (n t : ℕ) : SimpleGraph (Fin n) where
  Adj := hardAdj n t
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · left
      refine ⟨h2, h1, h3.symm, ?_⟩
      rw [← h3, blockAdj_comm]
      exact h4
    · right
      exact ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ## Lemma 1 (averaging), proved -/

/-- Step 1.1 ingredient: `x_{πG}(π e) = x_G(e)`. -/
theorem ind_smul (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (e : Edge n) :
    ind (π • G) (π • e) = ind G e := by
  obtain ⟨e, he⟩ := e
  revert he
  refine Sym2.ind (fun u v => ?_) e
  intro _
  have hiff : s(π u, π v) ∈ (π • G).edgeSet ↔ s(u, v) ∈ G.edgeSet := by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, smul_graph_adj]
    simp
  classical
  unfold ind
  change (if s(π u, π v) ∈ (π • G).edgeSet then (1 : ℝ) else 0) = _
  by_cases h : s(u, v) ∈ G.edgeSet
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- Step 1.1: `⟨π a, x_{πG}⟩ = ⟨a, x_G⟩`. -/
theorem dot_smul (π : Equiv.Perm (Fin n)) (a : Wt n) (G : SimpleGraph (Fin n)) :
    dot (π • a) (π • G) = dot a G := by
  unfold dot
  rw [← Equiv.sum_comp (MulAction.toPerm π : Equiv.Perm (Edge n))]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp [MulAction.toPerm_apply, ind_smul]

theorem gate_smul (π : Equiv.Perm (Fin n)) (a : Wt n) (θ : ℝ) (G : SimpleGraph (Fin n)) :
    gate (π • a) θ (π • G) = gate a θ G := by
  simp only [gate, dot_smul]

namespace Circuit

/-- Step 1.2: `L(πG) = L(G)` for a symmetric circuit. -/
theorem L_smul (C : Circuit n) (hsym : C.Symmetric) (π : Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) : C.L (π • G) = C.L G := by
  obtain ⟨σ, hσ⟩ := hsym π
  unfold L
  conv_lhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  obtain ⟨ha, hθ, hw⟩ := hσ j
  rw [ha, hθ, hw, gate_smul]

/-- Lemma 1: `L(G) = E_π Σ_j w_j [⟨a_j, x_{πG}⟩ ≥ θ_j]`, `π` uniform in `S_n`. -/
theorem L_eq_avg (C : Circuit n) (hsym : C.Symmetric) (G : SimpleGraph (Fin n)) :
    C.L G = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin n), ∑ j, C.w j * gate (C.a j) (C.θ j) (π • G) := by
  have h : ∀ π : Equiv.Perm (Fin n),
      (∑ j, C.w j * gate (C.a j) (C.θ j) (π • G)) = C.L G := fun π => C.L_smul hsym π G
  rw [Finset.sum_congr rfl (fun π _ => h π), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Lemma 1, size claim: `s ≥ |Orb(a_j)|`. -/
theorem orbit_ncard_le (C : Circuit n) (hsym : C.Symmetric) (j : Fin C.s) :
    (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard ≤ C.s := by
  have hsub : MulAction.orbit (Equiv.Perm (Fin n)) (C.a j) ⊆ C.a '' Set.univ := by
    rintro _ ⟨π, rfl⟩
    obtain ⟨σ, hσ⟩ := hsym π
    exact ⟨σ j, Set.mem_univ _, (hσ j).1⟩
  calc (MulAction.orbit (Equiv.Perm (Fin n)) (C.a j)).ncard
      ≤ (C.a '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (Set.univ : Set (Fin C.s)).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = C.s := by simp

end Circuit

end SymmetricThresholdCircuits
