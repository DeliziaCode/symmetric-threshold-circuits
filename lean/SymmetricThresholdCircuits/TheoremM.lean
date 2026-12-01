import SymmetricThresholdCircuits.SmallIndexInequalities
import SymmetricThresholdCircuits.DixonMortimerPort.DixonMortimerMain

/-!
# Theorem M (the small-index theorem) for every `n ≥ 9` and every `1 ≤ k ≤ n/2`

Long version: `\label{thm:M}`, with `B = C(n,k)`.

**`theoremM`.** Let `n ≥ 9`, `1 ≤ k`, `2k ≤ n`, and `H ≤ S_n` with `[S_n : H] < C(n,k)`. Then
(i) `A_(T) := Fix(T) ∩ A_n ≤ H` for some `T` with `|T| < k`; or
(ii) `n` is even, `½·C(n,n/2) < C(n,k)`, `[S_n : H] = ½·C(n,n/2)`, and `H = W_Y` for a bisection
`{Y, V∖Y}` (`σ ∈ H` iff `σ` maps `Y` to `Y` or to `V∖Y`); or
(iii) `H` is primitive on `V`, does not contain `A_n`, and `[S_n : H] ≥ ⌈n/2⌉!`.

The numerical conditions (A1)ₛ, (A2)ₛ and (A3)ₛ for `s ≥ 1` of the paper's Theorem M are proved
inside (`SmallIndexInequalities.lean`), so they are not hypotheses. The paper's "(A3)₀ excludes (iii)" is the
index bound in (iii) together with `choose_le_half_factorial`.

**Route (differs from the paper's in two places).**
* Big orbit `Δ` with `|Δ| > n − k`, `Δ ≠ V`: the Lax archive's core step on `K = H_(V∖Δ)`
  restricted to `Δ` (normal in a transitive group): `K` contains `Alt(Δ)` (Jordan's 3-cycle
  theorem, Mathlib), or `K` has no 3-cycle and Bochert's base argument (Lax `exists_base_half`)
  gives `|K|·⌈d/2⌉! ≤ d!`, or `K` is imprimitive or intransitive with the block and orbit counts.
  The paper instead uses simplicity of `A_d` and Bochert on the image `H^Δ`.
* No orbit bigger than `n − k`: every orbit has at most `n − k` points, so `|H| ≤ (n−k)!·k!`
  (Lax `card_le_of_orbits_le`) and the index is `≥ C(n,k)`. This replaces the paper's steps M:1
  and M:2 (invariant sets and the three-parts lemma).
* `H` transitive: primitive with a 3-cycle gives `A_n ≤ H` (case (i) with `T = ∅`); primitive
  without one is (iii), with Bochert's base bound; imprimitive with `b ≥ 3` blocks is excluded by
  `imprim3`; two blocks give (ii), where `H = W_Y` is shown by counting
  (`|Sym(Y) × Sym(V∖Y)| = (n/2)!²` from Mathlib's `DomMulAct.stabilizer_ncard`).

`imprim_card_le_block` and `core_any` are copies of the Lax archive's `imprim_card_le` and
`core_dichotomy` (tseppelt/lax-symmetric-depth-reduction @ 54683d1, `DixonMortimerBlockSystems.lean`,
`DixonMortimerCore.lean`) with the final statement changed: the block count and size are exposed, and the
numerics are left out.
-/

namespace SymmetricThresholdCircuits

open Nat Equiv MulAction Lax461425Proofs.DM
open scoped Classical Pointwise

/-! ## Structural lemmas (copied from the Lax archive with changed conclusions) -/

/-- Lax `imprim_card_le`, with `b = |orbit of B|` and `m = |B|` exposed. -/
theorem imprim_card_le_block {Γ : Type*} [Fintype Γ] (K : Subgroup (Perm Γ))
    [IsPretransitive K Γ] {B : Set Γ} (hB : IsBlock K B) (hne : B.Nonempty)
    (hnt : ¬ B.Subsingleton) (huniv : B ≠ Set.univ) :
    2 ≤ (orbit K B).ncard ∧ 2 ≤ B.ncard ∧ (orbit K B).ncard * B.ncard = Fintype.card Γ ∧
      Nat.card K ≤ (orbit K B).ncard ! * (B.ncard !) ^ (orbit K B).ncard := by
  set O : Set (Set Γ) := orbit K B with hO
  have hOfin : O.Finite := Set.toFinite O
  haveI : Fintype O := hOfin.fintype
  have uniq : ∀ T ∈ O, ∀ T' ∈ O, ∀ x, x ∈ T → x ∈ T' → T = T' := by
    intro T hT T' hT' x hx hx'
    obtain ⟨k, rfl⟩ := hT
    obtain ⟨k', rfl⟩ := hT'
    by_contra hne'
    exact Set.disjoint_left.mp (hB hne') hx hx'
  have exist : ∀ x : Γ, ∃ T ∈ O, x ∈ T := by
    intro x
    obtain ⟨b0, hb0⟩ := hne
    obtain ⟨k, hk⟩ := exists_smul_eq K b0 x
    exact ⟨k • B, mem_orbit B k, hk ▸ Set.smul_mem_smul_set hb0⟩
  let c : Γ → O := fun x => ⟨(exist x).choose, (exist x).choose_spec.1⟩
  have hc1 : ∀ x, x ∈ (c x : Set Γ) := fun x => (exist x).choose_spec.2
  have hc2 : ∀ x (T : O), x ∈ (T : Set Γ) → c x = T := by
    intro x T hT
    exact Subtype.ext (uniq _ (c x).2 _ T.2 x (hc1 x) hT)
  let ρ : K →* Perm O := MulAction.toPermHom K O
  have hker : ∀ k ∈ ρ.ker, c ∘ (k : Perm Γ) = c := by
    intro k hk
    funext x
    have h1 : ρ k = 1 := hk
    have h2 : k • (c x) = c x := by
      have := congrArg (fun e : Perm O => e (c x)) h1
      simpa [ρ] using this
    have h3 : (k : Perm Γ) x ∈ ((c x : O) : Set Γ) := by
      have : k • x ∈ k • ((c x : O) : Set Γ) := Set.smul_mem_smul_set (hc1 x)
      have h4 : k • ((c x : O) : Set Γ) = ((c x : O) : Set Γ) := congrArg Subtype.val h2
      rw [h4] at this
      exact this
    exact hc2 _ _ h3
  have hker_card : Nat.card ρ.ker ≤ Set.ncard {g : Perm Γ | c ∘ g = c} := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective
      (fun k : ρ.ker => (⟨((k : K) : Perm Γ), hker k k.2⟩ : {g : Perm Γ | c ∘ g = c})) ?_
    intro a b hab
    have := congrArg (Subtype.val : {g : Perm Γ | c ∘ g = c} → Perm Γ) hab
    exact Subtype.ext (Subtype.ext this)
  rw [DomMulAct.stabilizer_ncard c] at hker_card
  have hfib : ∀ i : O, Set.ncard {a | c a = i} = B.ncard := by
    intro i
    have : {a | c a = i} = (i : Set Γ) := by
      ext a
      constructor
      · intro h; rw [Set.mem_ofPred_eq] at h; rw [← h]; exact hc1 a
      · intro h; exact hc2 a i h
    rw [this]
    obtain ⟨k, hk⟩ := i.2
    rw [← hk, Set.ncard_smul_set]
  simp only [hfib, Finset.prod_const, Finset.card_univ] at hker_card
  have hcardO : Fintype.card O = O.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hcardO] at hker_card
  have hmain : Nat.card K ≤ (B.ncard ! ) ^ O.ncard * O.ncard ! := by
    refine (card_le_ker_mul ρ).trans ?_
    have : Nat.card (Perm O) = O.ncard ! := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, hcardO]
    rw [this]
    exact Nat.mul_le_mul_right _ hker_card
  have hprod := hB.ncard_block_mul_ncard_orbit_eq hne
  rw [Nat.card_eq_fintype_card] at hprod
  have hmlt : B.ncard < Fintype.card Γ := by
    have h1 : B ⊂ Set.univ := Set.ssubset_univ_iff.mpr huniv
    have := Set.ncard_lt_ncard h1 (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at this
  have hm2 : 2 ≤ B.ncard := by
    by_contra hlt
    apply hnt
    have : B.ncard ≤ 1 := by omega
    exact (Set.ncard_le_one_iff_subsingleton).mp this
  have hb2 : 2 ≤ O.ncard := by
    by_contra hlt
    have hO1 : O.ncard ≤ 1 := by omega
    interval_cases h : O.ncard
    · rw [mul_zero] at hprod; omega
    · rw [mul_one] at hprod; omega
  exact ⟨hb2, hm2, by rw [mul_comm]; exact hprod, by rw [mul_comm]; exact hmain⟩

/-- Lax `core_dichotomy` without the numerics: a subgroup `K` of `Perm Γ` normalised by a
transitive set of permutations contains `Alt Γ`, or has a base of size `≤ |Γ|/2` (no 3-cycle;
Bochert's argument), or is transitive with a nontrivial block system, or has all orbits of
size `≤ |Γ|/2`. -/
theorem core_any {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (K : Subgroup (Perm Γ))
    (hK : ∀ x y : Γ, ∃ ψ : Perm Γ, ψ x = y ∧ ∀ k ∈ K, ψ * k * ψ⁻¹ ∈ K) :
    alternatingGroup Γ ≤ K ∨
      Nat.card K * (Fintype.card Γ - Fintype.card Γ / 2)! ≤ (Fintype.card Γ)! ∨
      (∃ b m : ℕ, 2 ≤ b ∧ 2 ≤ m ∧ b * m = Fintype.card Γ ∧ Nat.card K ≤ b ! * (m !) ^ b) ∨
      Nat.card K ≤ (Fintype.card Γ - Fintype.card Γ / 2)! * (Fintype.card Γ / 2)! := by
  by_cases htrans : ∀ x y : Γ, ∃ k : K, k • x = y
  · haveI : IsPretransitive K Γ := ⟨htrans⟩
    by_cases hprim : IsPreprimitive K Γ
    · by_cases h3 : ∃ t ∈ K, t.IsThreeCycle
      · obtain ⟨t, htK, ht3⟩ := h3
        exact Or.inl
          (Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim ht3 htK)
      · push Not at h3
        right; left
        obtain ⟨S, hS2, hS⟩ := exists_base_half K h3
        have h1 := card_mul_factorial_le_of_base K S hS
        have h2 : (Fintype.card Γ - Fintype.card Γ / 2)! ≤ (Fintype.card Γ - S.card)! :=
          Nat.factorial_le (by omega)
        exact (Nat.mul_le_mul_left _ h2).trans h1
    · right; right; left
      have : ¬ ∀ {B : Set Γ}, IsBlock K B → IsTrivialBlock B := fun h =>
        hprim ⟨fun {B} hB => h hB⟩
      push Not at this
      obtain ⟨B, hB, hBt⟩ := this
      unfold IsTrivialBlock at hBt
      push Not at hBt
      obtain ⟨hnt', huniv⟩ := hBt
      have hnt : ¬ B.Subsingleton := Set.not_subsingleton_iff.mpr hnt'
      have hne : B.Nonempty := hnt'.nonempty
      exact imprim_card_le K hB hne hnt huniv
  · right; right; right
    push Not at htrans
    obtain ⟨x, y, hxy⟩ := htrans
    have hle : ∀ u v : Γ, (orbit K u).ncard ≤ (orbit K v).ncard := by
      intro u v
      obtain ⟨ψ, hψ, hψK⟩ := hK u v
      apply Set.ncard_le_ncard_of_injOn (fun z => ψ z)
      · intro z hz
        obtain ⟨k, rfl⟩ := hz
        refine ⟨⟨ψ * (k : Perm Γ) * ψ⁻¹, hψK k k.2⟩, ?_⟩
        show (ψ * (k : Perm Γ) * ψ⁻¹) v = ψ ((k : Perm Γ) u)
        rw [← hψ]
        simp [Perm.mul_apply]
      · exact ψ.injective.injOn
    have hEq : ∀ u v : Γ, (orbit K u).ncard = (orbit K v).ncard :=
      fun u v => le_antisymm (hle u v) (hle v u)
    have hdisj : Disjoint (orbit K x) (orbit K y) := by
      rcases orbit.eq_or_disjoint (G := K) x y with h | h
      · exfalso
        have : y ∈ orbit K x := by
          rw [h]; exact mem_orbit_self y
        obtain ⟨k, hk⟩ := this
        exact hxy k hk
      · exact h
    have h2 : 2 * (orbit K x).ncard ≤ Fintype.card Γ := by
      have h1 := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      have h3 := Set.ncard_le_card (orbit K x ∪ orbit K y)
      rw [Nat.card_eq_fintype_card] at h3
      rw [← hEq x y] at h1
      omega
    have hB : Fintype.card Γ - Fintype.card Γ / 2 ≤ Fintype.card Γ := Nat.sub_le _ _
    have := card_le_of_orbits_le K (Fintype.card Γ - Fintype.card Γ / 2) hB (by
      intro u
      rw [hEq u x]
      omega)
    rwa [show Fintype.card Γ - (Fintype.card Γ - Fintype.card Γ / 2) = Fintype.card Γ / 2 by omega]
      at this

/-! ## Bisection stabilisers -/

variable {n : ℕ}

theorem mem_stab_set_iff (Y : Finset (Fin n)) (σ : Perm (Fin n)) :
    σ ∈ stabilizer (Perm (Fin n)) (Y : Set (Fin n)) ↔ ∀ x, σ x ∈ Y ↔ x ∈ Y := by
  rw [mem_stabilizer_iff]
  constructor
  · intro h x
    have := Set.smul_mem_smul_set_iff (a := σ) (x := x) (s := (Y : Set (Fin n)))
    rw [h] at this
    simpa [Perm.smul_def] using this
  · intro h
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    have := h (σ⁻¹ y)
    simp only [Perm.smul_def, Finset.mem_coe]
    rw [← this]
    simp

theorem smul_coe_compl_of_swap (Y : Finset (Fin n)) (σ : Perm (Fin n))
    (h : ∀ x, σ x ∈ Y ↔ x ∉ Y) : σ • (Y : Set (Fin n)) = (Y : Set (Fin n))ᶜ := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have := h (σ⁻¹ y)
  simp only [Perm.smul_def, Finset.mem_coe, Set.mem_compl_iff]
  rw [show σ (σ⁻¹ y) = y by simp] at this
  tauto

/-- `|Sym(Y) × Sym(V∖Y)| = |Y|!·(n − |Y|)!` (Mathlib's `DomMulAct.stabilizer_ncard`). -/
theorem card_stab_set (Y : Finset (Fin n)) :
    Nat.card (stabilizer (Perm (Fin n)) (Y : Set (Fin n))) = Y.card ! * (n - Y.card)! := by
  let f : Fin n → Bool := fun x => decide (x ∈ Y)
  have h := DomMulAct.stabilizer_ncard f
  have hset : {g : Perm (Fin n) | f ∘ g = f} =
      ((stabilizer (Perm (Fin n)) (Y : Set (Fin n)) : Subgroup _) : Set (Perm (Fin n))) := by
    ext g
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_stab_set_iff]
    constructor
    · intro hg x
      have := congrFun hg x
      simpa [f] using this
    · intro hg; funext x; simp [f, hg x]
  have h1 : {a | f a = true} = (Y : Set (Fin n)) := by ext a; simp [f]
  have h2 : {a | f a = false} = ((Yᶜ : Finset (Fin n)) : Set (Fin n)) := by ext a; simp [f]
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, ← hset, h, Fintype.prod_bool, h1, h2,
    Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_compl, Fintype.card_fin]

/-- If `H` maps `Y` to `Y` or to its complement, and some element of `H` swaps them, then
`|H| = 2·|H ∩ Sym(Y)×Sym(V∖Y)|`. -/
theorem card_eq_two_mul_inf (H : Subgroup (Perm (Fin n))) (Y : Finset (Fin n))
    (hY1 : 1 ≤ Y.card)
    (hblock : ∀ h ∈ H, (∀ x, h x ∈ Y ↔ x ∈ Y) ∨ (∀ x, h x ∈ Y ↔ x ∉ Y))
    (h₀ : Perm (Fin n)) (h₀H : h₀ ∈ H) (h₀s : ∀ x, h₀ x ∈ Y ↔ x ∉ Y) :
    Nat.card H = 2 * Nat.card (H ⊓ stabilizer (Perm (Fin n)) (Y : Set (Fin n)) : Subgroup _) := by
  set P := stabilizer (Perm (Fin n)) (Y : Set (Fin n)) with hP
  have hrel := Subgroup.relIndex_mul_card (H := P) (K := H)
  have hsub : P.subgroupOf H = stabilizer H (Y : Set (Fin n)) := by
    ext h
    rw [Subgroup.mem_subgroupOf, mem_stabilizer_iff, mem_stabilizer_iff]
    rfl
  have horb : orbit H (Y : Set (Fin n)) = {(Y : Set (Fin n)), (Y : Set (Fin n))ᶜ} := by
    ext A
    rw [mem_orbit_iff]
    constructor
    · rintro ⟨h, rfl⟩
      rcases hblock h h.2 with hp | hs
      · left
        exact (mem_stabilizer_iff.mp ((mem_stab_set_iff Y h).mpr hp))
      · right
        exact smul_coe_compl_of_swap Y h hs
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨⟨h₀, h₀H⟩, smul_coe_compl_of_swap Y h₀ h₀s⟩
  have hne : (Y : Set (Fin n)) ≠ (Y : Set (Fin n))ᶜ := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    intro h
    have : y ∈ (Y : Set (Fin n)) := hy
    rw [h] at this
    exact this hy
  have h2 : P.relIndex H = 2 := by
    rw [Subgroup.relIndex, hsub, index_stabilizer, horb, Set.ncard_pair hne]
  rw [h2, inf_comm] at hrel
  exact hrel.symm

/-- **`H = W_Y` by counting.** If `H` maps `Y` (with `2|Y| = n`) to `Y` or to its complement,
contains an element swapping them, and `|H| > (n/2)!²`, then `H` is exactly the set of
permutations mapping `Y` to `Y` or to its complement, and `|H| = 2·(n/2)!²`. -/
theorem bisection_group (H : Subgroup (Perm (Fin n))) (Y : Finset (Fin n))
    (hY : 2 * Y.card = n) (hY1 : 1 ≤ Y.card)
    (hblock : ∀ h ∈ H, (∀ x, h x ∈ Y ↔ x ∈ Y) ∨ (∀ x, h x ∈ Y ↔ x ∉ Y))
    (h₀ : Perm (Fin n)) (h₀H : h₀ ∈ H) (h₀s : ∀ x, h₀ x ∈ Y ↔ x ∉ Y)
    (hbig : Y.card ! * Y.card ! < Nat.card H) :
    (∀ σ : Perm (Fin n), σ ∈ H ↔ ((∀ x, σ x ∈ Y ↔ x ∈ Y) ∨ (∀ x, σ x ∈ Y ↔ x ∉ Y))) ∧
      Nat.card H = 2 * (Y.card ! * Y.card !) := by
  set P := stabilizer (Perm (Fin n)) (Y : Set (Fin n)) with hP
  have hc : Nat.card H = 2 * Nat.card (H ⊓ P : Subgroup _) :=
    card_eq_two_mul_inf H Y hY1 hblock h₀ h₀H h₀s
  have hPc : Nat.card P = Y.card ! * Y.card ! := by
    rw [hP, card_stab_set, show n - Y.card = Y.card by omega]
  have hrel := Subgroup.relIndex_mul_card (H := H) (K := P)
  have hPpos : 0 < Nat.card P := Nat.card_pos
  have hr1 : H.relIndex P = 1 := by
    rcases Nat.lt_trichotomy (H.relIndex P) 1 with h | h | h
    · have : H.relIndex P = 0 := by omega
      rw [this, zero_mul] at hrel; omega
    · exact h
    · exfalso
      have : 2 * Nat.card (H ⊓ P : Subgroup _) ≤ Nat.card P := by
        rw [← hrel]; exact Nat.mul_le_mul_right _ h
      omega
  have hPH : P ≤ H := Subgroup.relIndex_eq_one.mp hr1
  have hinf : (H ⊓ P : Subgroup _) = P := inf_eq_right.mpr hPH
  refine ⟨fun σ => ⟨hblock σ, ?_⟩, by rw [hc, hinf, hPc]⟩
  rintro (hp | hs)
  · exact hPH ((mem_stab_set_iff Y σ).mpr hp)
  · have hmem : h₀⁻¹ * σ ∈ P := by
      rw [mem_stab_set_iff]
      intro x
      have h1 := h₀s (h₀⁻¹ (σ x))
      have h2 := hs x
      rw [show h₀ (h₀⁻¹ (σ x)) = σ x by simp] at h1
      show h₀⁻¹ (σ x) ∈ Y ↔ x ∈ Y
      tauto
    have := H.mul_mem h₀H (hPH hmem)
    rwa [mul_inv_cancel_left] at this

/-! ## Theorem M -/

/-- **Theorem M** (`thm:M`, with `B = C(n,k)`), for every `n ≥ 9` and `1 ≤ k ≤ n/2`. -/
theorem theoremM {n k : ℕ} (hn : 9 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (H : Subgroup (Perm (Fin n))) (hI : H.index < n.choose k) :
    (∃ T : Set (Fin n), T.ncard < k ∧
        fixingSubgroup (Perm (Fin n)) T ⊓ alternatingGroup (Fin n) ≤ H) ∨
    (Even n ∧ n.choose (n / 2) < 2 * n.choose k ∧ 2 * H.index = n.choose (n / 2) ∧
        ∃ Y : Finset (Fin n), 2 * Y.card = n ∧
          ∀ σ : Perm (Fin n), σ ∈ H ↔ ((∀ x, σ x ∈ Y ↔ x ∈ Y) ∨ (∀ x, σ x ∈ Y ↔ x ∉ Y))) ∨
    (IsPreprimitive H (Fin n) ∧ ¬ alternatingGroup (Fin n) ≤ H ∧ (n - n / 2)! ≤ H.index) := by
  have hcard : Nat.card H * H.index = n ! := by
    rw [Subgroup.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hkmid : n.choose k ≤ n.choose (n / 2) := Nat.choose_le_middle k n
  have hcontra : ∀ X : ℕ, Nat.card H ≤ X → n.choose k * X ≤ n ! → False := by
    intro X hX hb
    have : n.choose k * Nat.card H ≤ H.index * Nat.card H := by
      calc n.choose k * Nat.card H ≤ n.choose k * X := Nat.mul_le_mul_left _ hX
        _ ≤ n ! := hb
        _ = H.index * Nat.card H := by rw [← hcard, mul_comm]
    have := Nat.le_of_mul_le_mul_right this hHpos
    omega
  by_cases htrans : ∀ x y : Fin n, ∃ h : H, h • x = y
  · haveI : IsPretransitive H (Fin n) := ⟨htrans⟩
    by_cases hprim : IsPreprimitive H (Fin n)
    · by_cases h3 : ∃ t ∈ H, t.IsThreeCycle
      · obtain ⟨t, htH, ht3⟩ := h3
        left
        refine ⟨∅, by simp; omega, ?_⟩
        exact inf_le_right.trans
          (Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim ht3 htH)
      · push Not at h3
        right; right
        refine ⟨hprim, ?_, ?_⟩
        · intro hA
          have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
          have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
          have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
          have hc := Equiv.Perm.isThreeCycle_swap_mul_swap_same h01 h02 h12
          exact h3 _ (hA hc.mem_alternatingGroup) hc
        · obtain ⟨S, hS2, hS⟩ := exists_base_half H h3
          have h1 := card_mul_factorial_le_of_base H S hS
          rw [Fintype.card_fin] at h1 hS2
          have h2 : (n - n / 2)! ≤ (n - S.card)! := Nat.factorial_le (by omega)
          have : Nat.card H * (n - n / 2)! ≤ Nat.card H * H.index := by
            calc Nat.card H * (n - n / 2)! ≤ Nat.card H * (n - S.card)! :=
                  Nat.mul_le_mul_left _ h2
              _ ≤ n ! := h1
              _ = Nat.card H * H.index := hcard.symm
          exact Nat.le_of_mul_le_mul_left this hHpos
    · have : ¬ ∀ {B : Set (Fin n)}, IsBlock H B → IsTrivialBlock B := fun h =>
        hprim ⟨fun {B} hB => h hB⟩
      push Not at this
      obtain ⟨B, hB, hBt⟩ := this
      unfold IsTrivialBlock at hBt
      push Not at hBt
      obtain ⟨hnt', huniv⟩ := hBt
      have hnt : ¬ B.Subsingleton := Set.not_subsingleton_iff.mpr hnt'
      have hne : B.Nonempty := hnt'.nonempty
      obtain ⟨hb2, hm2, hbm, hbound⟩ := imprim_card_le_block H hB hne hnt huniv
      rw [Fintype.card_fin] at hbm
      by_cases hb3 : 3 ≤ (orbit H B).ncard
      · exfalso
        apply hcontra _ hbound
        calc n.choose k * ((orbit H B).ncard ! * (B.ncard !) ^ (orbit H B).ncard)
            ≤ n.choose (n / 2) * ((orbit H B).ncard ! * (B.ncard !) ^ (orbit H B).ncard) :=
              Nat.mul_le_mul_right _ hkmid
          _ ≤ n ! := by
              have := imprim3 hb3 hm2 (by omega)
              rwa [hbm] at this
      · -- two blocks: the bisection case
        have hb : (orbit H B).ncard = 2 := by omega
        rw [hb] at hbm
        set m := B.ncard with hm
        set Y : Finset (Fin n) := B.toFinset with hYdef
        have hYc : Y.card = m := by rw [hYdef, hm, Set.ncard_eq_toFinset_card']
        have hmemY : ∀ x, x ∈ Y ↔ x ∈ B := fun x => Set.mem_toFinset
        have hBc : Bᶜ.ncard = m := by
          rw [Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]; omega
        have hblock : ∀ h ∈ H, (∀ x, h x ∈ Y ↔ x ∈ Y) ∨ (∀ x, h x ∈ Y ↔ x ∉ Y) := by
          intro h hh
          have hmem : ∀ x, h x ∈ (⟨h, hh⟩ : H) • B ↔ x ∈ B := fun x =>
            Set.smul_mem_smul_set_iff (a := (⟨h, hh⟩ : H)) (x := x) (s := B)
          rcases hB.smul_eq_or_disjoint ⟨h, hh⟩ with he | hd
          · left
            intro x
            rw [hmemY, hmemY]
            have := hmem x
            rwa [he] at this
          · right
            have hsub : (⟨h, hh⟩ : H) • B ⊆ Bᶜ := fun z hz hzB =>
              Set.disjoint_left.mp hd hz hzB
            have hcardS : ((⟨h, hh⟩ : H) • B).ncard = m := Set.ncard_smul_set _ _
            have heq : (⟨h, hh⟩ : H) • B = Bᶜ :=
              Set.eq_of_subset_of_ncard_le hsub (by rw [hcardS, hBc]) (Set.toFinite _)
            intro x
            have := hmem x
            rw [heq, Set.mem_compl_iff] at this
            rw [hmemY, hmemY]
            tauto
        obtain ⟨x0, hx0⟩ := hne
        obtain ⟨y0, hy0⟩ : ∃ y, y ∉ B := by
          by_contra hcon
          push Not at hcon
          exact huniv (Set.eq_univ_of_forall hcon)
        obtain ⟨h₀, hh₀⟩ := htrans x0 y0
        have h₀s : ∀ x, (h₀ : Perm (Fin n)) x ∈ Y ↔ x ∉ Y := by
          rcases hblock h₀ h₀.2 with hp | hs
          · exfalso
            have := (hp x0).mpr ((hmemY x0).mpr hx0)
            have e : (h₀ : Perm (Fin n)) x0 = y0 := hh₀
            rw [e, hmemY] at this
            exact hy0 this
          · exact hs
        have hmid : n.choose m * m ! * m ! = n ! := by
          have := Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega)
          rwa [show n - m = m by omega] at this
        have hmn : n / 2 = m := by omega
        have hbig : Y.card ! * Y.card ! < Nat.card H := by
          rw [hYc]
          have hpos : 0 < n.choose m := Nat.choose_pos (by omega)
          have : n.choose m * (m ! * m !) < n.choose m * Nat.card H := by
            calc n.choose m * (m ! * m !) = Nat.card H * H.index := by rw [hcard, ← hmid]; ring
              _ < Nat.card H * n.choose m := by
                  apply Nat.mul_lt_mul_of_pos_left _ hHpos
                  rw [← hmn]; omega
              _ = n.choose m * Nat.card H := mul_comm _ _
          exact Nat.lt_of_mul_lt_mul_left this
        obtain ⟨hiff, hcH⟩ := bisection_group H Y (by omega) (by omega) hblock h₀ h₀.2 h₀s hbig
        rw [hYc] at hcH
        have h2I : 2 * H.index = n.choose (n / 2) := by
          rw [hmn]
          have hpos : 0 < m ! * m ! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc 2 * H.index * (m ! * m !) = Nat.card H * H.index := by rw [hcH]; ring
            _ = n.choose m * (m ! * m !) := by rw [hcard, ← hmid]; ring
        right; left
        exact ⟨⟨m, by omega⟩, by omega, h2I, Y, by omega, hiff⟩
  · -- `H` intransitive
    have horbit : ∀ x : Fin n, ∀ h ∈ H, ∀ y, (h y ∈ orbit H x ↔ y ∈ orbit H x) := by
      intro x h hh y
      have hmem : ∀ (h : Perm (Fin n)), h ∈ H → ∀ y, y ∈ orbit H x → h y ∈ orbit H x := by
        intro h hh y ⟨a, ha⟩
        have ha' : a • x = y := ha
        exact ⟨⟨h, hh⟩ * a, by
          show ((⟨h, hh⟩ : H) * a) • x = h y
          rw [mul_smul, ha']; rfl⟩
      constructor
      · intro hy
        have := hmem h⁻¹ (H.inv_mem hh) _ hy
        simpa using this
      · exact hmem h hh y
    by_cases hbig : ∃ x : Fin n, n - k < (orbit H x).ncard
    · obtain ⟨x, hx⟩ := hbig
      let p : Fin n → Prop := fun y => y ∈ orbit H x
      have hinv : ∀ h ∈ H, ∀ y, p (h y) ↔ p y := horbit x
      have hg : Fintype.card (Subtype p) = (orbit H x).ncard := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      have hδ : Fintype.card {y // ¬ p y} + Fintype.card (Subtype p) = n := by
        have h1 : Fintype.card {y // ¬ p y} = Fintype.card (Fin n) - Fintype.card (Subtype p) :=
          Fintype.card_subtype_compl p
        have h2 : Fintype.card (Subtype p) ≤ Fintype.card (Fin n) := Fintype.card_subtype_le p
        rw [Fintype.card_fin] at h1 h2
        omega
      have hs1 : 1 ≤ Fintype.card {y // ¬ p y} := by
        by_contra h0
        apply htrans
        have hall : ∀ y, p y := by
          intro y
          by_contra hy
          have : 0 < Fintype.card {y // ¬ p y} := Fintype.card_pos_iff.mpr ⟨⟨y, hy⟩⟩
          omega
        intro u v
        obtain ⟨a, ha⟩ := hall u
        obtain ⟨b, hb⟩ := hall v
        refine ⟨b * a⁻¹, ?_⟩
        have ha' : a • x = u := ha
        have hb' : b • x = v := hb
        rw [mul_smul, ← ha', inv_smul_smul, hb']
      have hres := card_le_restrict (H := H) hinv
      have hK : ∀ u v : Subtype p, ∃ ψ : Perm (Subtype p), ψ u = v ∧
          ∀ k ∈ restrictSub p H, ψ * k * ψ⁻¹ ∈ restrictSub p H := by
        intro u v
        obtain ⟨a, ha⟩ := u.2
        obtain ⟨b, hb⟩ := v.2
        have hh : ((b * a⁻¹ : H) : Perm (Fin n)) ∈ H := (b * a⁻¹ : H).2
        have hu : ((b * a⁻¹ : H) : Perm (Fin n)) (u : Fin n) = (v : Fin n) := by
          have : (b * a⁻¹ : H) • (u : Fin n) = (v : Fin n) := by
            rw [← ha, ← hb, ← mul_smul]; simp
          exact this
        refine ⟨Equiv.Perm.subtypePerm _ (hinv _ hh), Subtype.ext hu, ?_⟩
        intro k hk
        exact restrict_conj hh (hinv _ hh) hk
      set s := Fintype.card {y // ¬ p y} with hsdef
      set d := Fintype.card (Subtype p) with hddef
      have hsk : s < k := by omega
      have hsd : s + d = n := hδ
      rcases core_any (restrictSub p H) hK with hA | hbase | hblk | horb
      · left
        refine ⟨{y | ¬ p y}, ?_, fixing_le hA⟩
        have : ({y | ¬ p y} : Set (Fin n)).ncard = s := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          try rfl
        rw [this]; exact hsk
      · exfalso
        exact hcontra _ hres (num_reduce hsk.le hsd (num_base (by omega) hs1 hsk (by omega) hbase))
      · exfalso
        obtain ⟨b, m, hb, hm, hbm, hX⟩ := hblk
        exact hcontra _ hres (num_reduce hsk.le hsd (num_block hs1 hsk hb hm hbm hX))
      · exfalso
        exact hcontra _ hres (num_reduce hsk.le hsd (num_orbits hsk.le horb))
    · exfalso
      push Not at hbig
      have h1 := card_le_of_orbits_le H (n - k) (by rw [Fintype.card_fin]; omega) hbig
      rw [Fintype.card_fin, show n - (n - k) = k by omega] at h1
      have := contra_set hcard h1 (show k + (n - k) = n by omega)
      omega

end SymmetricThresholdCircuits
