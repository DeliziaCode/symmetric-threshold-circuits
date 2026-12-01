import SymmetricThresholdCircuits.Lemma2

/-!
# Satisfiability guards for `⊕TRI` and `⊕COMP` (and a generic one)

`ExplicitIsolatedCircuit.lean` shows the hypotheses of `theoremA_ISO` are satisfiable (the circuit with
`2^n − 1` gates). This file does the same for `theoremA_TRI` and `theoremA_COMP`, so none of
the three statements is vacuous.

The construction is the trivial symmetric one, valid for any relabelling-invariant property
`f`: one bottom gate per graph `H` with `f H`, weight `+1` on the edges of `H` and `−1` on the
other edges, threshold `|E(H)|`. That gate fires exactly on `G = H`, so with top weights `1`
and top threshold `1` the circuit accepts exactly the graphs with `f`. Relabelling permutes
the gates, so the circuit is `S_n`-symmetric. Its size is the number of `n`-vertex labelled
graphs with `f`, at most `2^C(n,2)`.
-/

namespace SymmetricThresholdCircuits

open Finset
open scoped Classical

variable {n : ℕ}

/-- Weight vector of the gate for graph `H`: `+1` on edges of `H`, `−1` elsewhere. -/
noncomputable def ptWt (H : SimpleGraph (Fin n)) : Wt n := by
  classical exact fun e => if e.1 ∈ H.edgeSet then 1 else -1

theorem ecount_eq_sum_ind (H : SimpleGraph (Fin n)) :
    (ecount H : ℝ) = ∑ e, ind H e := by
  classical
  unfold ecount ind
  rw [Finset.sum_boole]

theorem graph_eq_of_edges {G H : SimpleGraph (Fin n)}
    (h : ∀ e : Edge n, e.1 ∈ G.edgeSet ↔ e.1 ∈ H.edgeSet) : G = H := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · have hne : ¬ (s(u, v)).IsDiag := by simpa using huv
    exact h ⟨s(u, v), hne⟩

/-- The gate for `H` fires on `G` iff `G = H`. -/
theorem gate_ptWt (H G : SimpleGraph (Fin n)) :
    gate (ptWt H) (ecount H) G = if G = H then 1 else 0 := by
  classical
  have hle : ∀ e, ptWt H e * ind G e ≤ ind H e := by
    intro e
    unfold ptWt ind
    split_ifs <;> norm_num
  have key : ((ecount H : ℝ) ≤ dot (ptWt H) G) ↔ G = H := by
    rw [ecount_eq_sum_ind]
    unfold dot
    constructor
    · intro h
      have heq : ∑ e, ptWt H e * ind G e = ∑ e, ind H e :=
        le_antisymm (Finset.sum_le_sum (fun e _ => hle e)) h
      have hall := (Finset.sum_eq_sum_iff_of_le (fun e _ => hle e)).mp heq
      apply graph_eq_of_edges
      intro e
      have := hall e (mem_univ _)
      unfold ptWt ind at this
      by_cases hG : e.1 ∈ G.edgeSet <;> by_cases hH : e.1 ∈ H.edgeSet <;>
        simp [hG, hH] at this ⊢
    · rintro rfl
      refine le_of_eq (Finset.sum_congr rfl (fun e _ => ?_))
      unfold ptWt ind
      split_ifs <;> norm_num
  unfold gate
  by_cases h : G = H
  · rw [ite_eq_left (key.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (key.mp h')), ite_eq_right h]

theorem ptWt_smul (π : Equiv.Perm (Fin n)) (H : SimpleGraph (Fin n)) :
    ptWt (π • H) = π • ptWt H := by
  classical
  funext e
  rw [smul_wt_apply]
  unfold ptWt
  by_cases h : (π⁻¹ • e).1 ∈ H.edgeSet
  · rw [ite_eq_left ((mem_edgeSet_smul π H e).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((mem_edgeSet_smul π H e).mp h')), ite_eq_right h]

/-- The gate index type for property `f`: the graphs with `f`. -/
abbrev PtIdx (f : SimpleGraph (Fin n) → Prop) := {H : SimpleGraph (Fin n) // f H}

noncomputable def ptEquiv (f : SimpleGraph (Fin n) → Prop) :
    PtIdx f ≃ Fin (Fintype.card (PtIdx f)) := by
  classical exact Fintype.equivFin _

/-- The trivial circuit for `f`: one gate per graph with `f`. -/
noncomputable def ptCircuit (f : SimpleGraph (Fin n) → Prop) : Circuit n := by
  classical exact
  { s := Fintype.card (PtIdx f)
    a := fun j => ptWt ((ptEquiv f).symm j).1
    θ := fun j => (ecount ((ptEquiv f).symm j).1 : ℝ)
    w := fun _ => 1
    θtop := 1 }

theorem ptCircuit_symmetric (f : SimpleGraph (Fin n) → Prop)
    (hf : ∀ (π : Equiv.Perm (Fin n)) G, f (π • G) ↔ f G) : (ptCircuit f).Symmetric := by
  classical
  intro π
  let τ : Equiv.Perm (PtIdx f) :=
    (MulAction.toPerm π : Equiv.Perm (SimpleGraph (Fin n))).subtypePerm
      (fun G => by simp [MulAction.toPerm_apply, hf])
  let σ : Equiv.Perm (Fin (Fintype.card (PtIdx f))) :=
    (ptEquiv f).symm.trans (τ.trans (ptEquiv f))
  refine ⟨σ, fun j => ?_⟩
  have hj : (ptEquiv f).symm (σ j) = τ ((ptEquiv f).symm j) :=
    (ptEquiv f).symm_apply_apply _
  have hval : ((ptEquiv f).symm (σ j)).1 = π • ((ptEquiv f).symm j).1 := by
    rw [hj]; rfl
  refine ⟨?_, ?_, rfl⟩
  · show ptWt ((ptEquiv f).symm (σ j)).1 = π • ptWt ((ptEquiv f).symm j).1
    rw [hval, ptWt_smul]
  · show (ecount ((ptEquiv f).symm (σ j)).1 : ℝ) = ecount ((ptEquiv f).symm j).1
    rw [hval, ecount_smul]

theorem ptCircuit_computes (f : SimpleGraph (Fin n) → Prop) :
    (ptCircuit f).Computes f := by
  classical
  intro G
  have hL : (ptCircuit f).L G = if f G then 1 else 0 := by
    show (∑ j, (1 : ℝ) * gate (ptWt ((ptEquiv f).symm j).1)
      (ecount ((ptEquiv f).symm j).1) G) = _
    simp only [one_mul, gate_ptWt]
    rw [← Equiv.sum_comp (ptEquiv f)]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_boole]
    by_cases hG : f G
    · have : (univ.filter fun H : PtIdx f => G = H.1) = {⟨G, hG⟩} := by
        ext H; simp [Subtype.ext_iff, eq_comm]
      rw [this]; simp [hG]
    · have : (univ.filter fun H : PtIdx f => G = H.1) = ∅ := by
        ext H
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro rfl; exact hG H.2
      rw [this]; simp [hG]
  unfold Circuit.Accepts
  rw [hL]
  show (1 : ℝ) ≤ _ ↔ _
  by_cases hG : f G <;> simp [hG]

theorem ptCircuit_s_le (f : SimpleGraph (Fin n) → Prop) :
    (ptCircuit f).s ≤ Fintype.card (SimpleGraph (Fin n)) := by
  classical
  exact Fintype.card_subtype_le _

/-- **Generic guard.** Any relabelling-invariant property of `n`-vertex graphs is computed by
some `S_n`-symmetric weighted THR∘THR circuit (with at most as many bottom gates as there are
labelled graphs on `Fin n`). -/
theorem exists_symmetric_circuit (f : SimpleGraph (Fin n) → Prop)
    (hf : ∀ (π : Equiv.Perm (Fin n)) G, f (π • G) ↔ f G) :
    ∃ C : Circuit n, C.s ≤ Fintype.card (SimpleGraph (Fin n)) ∧ C.Symmetric ∧ C.Computes f :=
  ⟨ptCircuit f, ptCircuit_s_le f, ptCircuit_symmetric f hf, ptCircuit_computes f⟩

/-! ## Invariance of the three counts under relabelling -/

/-- `π • G` is the image of `G` under `π`. -/
theorem smul_eq_map (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    π • G = G.map (π : Fin n ≃ Fin n).toEmbedding := by
  ext u v
  rw [smul_graph_adj, SimpleGraph.map_adj]
  constructor
  · intro h
    exact ⟨π⁻¹ u, π⁻¹ v, h, by simp, by simp⟩
  · rintro ⟨u', v', h, rfl, rfl⟩
    simpa using h

theorem triCount_smul (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    triCount (π • G) = triCount G := by
  classical
  unfold triCount
  rw [smul_eq_map]
  convert Finset.card_map _ using 2
  convert SimpleGraph.cliqueFinset_map_of_equiv G (π : Fin n ≃ Fin n) 3

/-- `π` is an isomorphism `G ≃g π • G`. -/
def smulIso (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) : G ≃g π • G :=
  ⟨π, by intro u v; simp⟩

theorem compCount_smul (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    compCount (π • G) = compCount G := by
  unfold compCount
  exact (Nat.card_congr (smulIso π G).connectedComponentEquiv).symm

theorem isoCount_smul (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    isoCount (π • G) = isoCount G := by
  classical
  unfold isoCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr ((π⁻¹ : Equiv.Perm (Fin n)).subtypeEquiv (fun v => ?_))
  simp only [smul_graph_adj]
  constructor
  · intro h u huv
    exact h (π u) (by simpa using huv)
  · intro h u huv
    exact h (π⁻¹ u) huv

/-! ## The guards -/

/-- **Satisfiability guard for the least-support bound** (`⊕TRI`): for every `n` the hypotheses of
`theoremA_TRI` hold for some circuit. -/
theorem theoremA_TRI_hyps_satisfiable (n : ℕ) :
    ∃ C : Circuit n, C.s ≤ Fintype.card (SimpleGraph (Fin n)) ∧ C.Symmetric ∧
      C.Computes ParityTRI :=
  exists_symmetric_circuit _ (fun π G => by simp [ParityTRI, triCount_smul])

/-- **Satisfiability guard for the least-support bound** (`⊕COMP`): for every `n` the hypotheses of
`theoremA_COMP` hold for some circuit. -/
theorem theoremA_COMP_hyps_satisfiable (n : ℕ) :
    ∃ C : Circuit n, C.s ≤ Fintype.card (SimpleGraph (Fin n)) ∧ C.Symmetric ∧
      C.Computes ParityCOMP :=
  exists_symmetric_circuit _ (fun π G => by simp [ParityCOMP, compCount_smul])

end SymmetricThresholdCircuits
