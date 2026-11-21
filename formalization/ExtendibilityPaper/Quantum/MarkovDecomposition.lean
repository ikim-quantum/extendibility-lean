import ExtendibilityPaper.Quantum.ConditionalInformation
import QICLean.Entropy.MarkovChain

/-!
# Structure theorem for quantum Markov chains, in the form used for extendible states

Manuscript reference: `main.tex`, proof of
`thm:decomposition-extendible` (Decomposition into locally purifiable states).  There,
`ρ = σ̄|_{Ã B₁ B₂}` satisfies `I(Ã:B₂|B₁) = 0`, and the Hayden--Jozsa--Petz--Winter
structure theorem (`hayden2004structure`) is quoted to obtain orthogonal projections
`Pᵢ ∈ Alg_{B₁}` with `ρ = ∑ᵢ pᵢ ρⁱ`, `ρⁱ = pᵢ⁻¹ Pᵢ ρ Pᵢ`, `pᵢ = Tr(ρ Pᵢ) > 0` and
`I(Ã:B₂)_{ρⁱ} = 0`.

With `A = Ã`, `B = B₁`, `C = B₂` this file proves exactly that statement for an arbitrary
finite tripartite state (`exists_markovSectorDecomposition`), starting from QICLean's
Hayashi / HJPW decomposition `HayashiMarkovDecomposition`
(`QICLean/Entropy/MarkovChain.lean`).  Data of the conclusion
(`MarkovSectorDecomposition`):

* weights `pᵢ > 0`, `∑ pᵢ = 1`, `pᵢ = Tr((1 ⊗ Pᵢ ⊗ 1) ρ)`;
* projections `Pᵢ` on `B` (`Pᵢᴴ = Pᵢ`, `Pᵢ Pᵢ = Pᵢ`, `Pᵢ Pⱼ = 0` for `i ≠ j`, `∑ Pᵢ = 1`),
  acting as `midOp Pᵢ = 1_A ⊗ Pᵢ ⊗ 1_C`, hence in the algebra of `B`;
* states `ρⁱ = pᵢ⁻¹ Pᵢ ρ Pᵢ` with `ρ = ∑ pᵢ ρⁱ` and `ρⁱ ρʲ = 0` for `i ≠ j`;
* `marginalAC ρⁱ = αᵢ ⊗ γᵢ` is a product with trace-one factors, hence
  `I(A:C)_{ρⁱ} = 0` (`MarkovSectorDecomposition.mutualInfoAC_state_eq_zero`).

Method: QICLean's decomposition is only stated on `Fin` factors, with an explicit unitary `U`
on `B` and a block-diagonal conjugate.  We extract from it the sector data
(`SectorData`, `sectorDataOfHayashi`), transport it to arbitrary finite types along the
canonical bases (`SectorData.relabel`), and build the projections `Pⱼ = Uᴴ Eⱼ U`.
Sectors of zero weight are absorbed into one positive sector (`SectorData.proj`), which
does not change `Pᵢ ρ Pᵢ` because `ρ` vanishes on them.

Not covered here (separate steps of the manuscript proof): the monotonicity step
`I(Ã:C)_{σ̄ⁱ} = 0` for a subregion `C ⊂ B₂`, and the geometric/locality statements
(local extendibility and mutual orthogonality of the `σⁱ|_L`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

noncomputable section

namespace ExtendibilityPaper.MarkovDecomposition

open Matrix
open scoped Kronecker ComplexOrder

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- `1_A ⊗ X ⊗ 1_C`. -/
def midOp (X : Operator B) : Operator (A × B × C) :=
  (1 : Operator A) ⊗ₖ (X ⊗ₖ (1 : Operator C))

theorem midOp_apply (X : Operator B) (a a' : A) (b b' : B) (c c' : C) :
    (midOp X : Operator (A × B × C)) (a, b, c) (a', b', c') =
      (if a = a' then 1 else 0) * X b b' * (if c = c' then 1 else 0) := by
  simp [midOp, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_assoc]

theorem midOp_mul (X Y : Operator B) :
    (midOp (X * Y) : Operator (A × B × C)) = midOp X * midOp Y := by
  unfold midOp
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, one_mul]

theorem midOp_one : (midOp (1 : Operator B) : Operator (A × B × C)) = 1 := by
  simp [midOp]

theorem midOp_add (X Y : Operator B) :
    (midOp (X + Y) : Operator (A × B × C)) = midOp X + midOp Y := by
  unfold midOp
  rw [Matrix.add_kronecker, Matrix.kronecker_add]

theorem midOp_zero : (midOp (0 : Operator B) : Operator (A × B × C)) = 0 := by
  simp [midOp]

theorem midOp_conjTranspose (X : Operator B) :
    (midOp Xᴴ : Operator (A × B × C)) = (midOp X)ᴴ := by
  unfold midOp
  simp [Matrix.conjTranspose_kronecker]

theorem midOp_sum {ι : Type*} (s : Finset ι) (f : ι → Operator B) :
    (midOp (∑ i ∈ s, f i) : Operator (A × B × C)) = ∑ i ∈ s, midOp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [midOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, midOp_add, ih]

/-- Entry formula for `1 ⊗ W ⊗ 1` conjugation. -/
def conjB (W : Operator B) (ρ : Operator (A × B × C)) : Operator (A × B × C) :=
  fun x y => ∑ β : B, ∑ β' : B,
    W x.2.1 β * ρ (x.1, β, x.2.2) (y.1, β', y.2.2) * star (W y.2.1 β')

theorem midOp_mul_apply (X : Operator B) (M : Operator (A × B × C)) (a a' : A)
    (b b' : B) (c c' : C) :
    ((midOp X : Operator (A × B × C)) * M) (a, b, c) (a', b', c') = ∑ β : B, X b β * M (a, β, c) (a', b', c') := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single c]
    · simp [midOp_apply]
    · intro c'' _ hc''
      simp [midOp_apply, Ne.symm hc'']
    · simp
  · intro a'' _ ha''
    refine Finset.sum_eq_zero fun x _ => ?_
    obtain ⟨β, γ⟩ := x
    simp [midOp_apply, Ne.symm ha'']
  · simp

theorem mul_midOp_apply (X : Operator B) (M : Operator (A × B × C)) (a a' : A)
    (b b' : B) (c c' : C) :
    (M * (midOp X : Operator (A × B × C))) (a, b, c) (a', b', c') = ∑ β : B, M (a, b, c) (a', β, c') * X β b' := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a']
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single c']
    · simp [midOp_apply]
    · intro c'' _ hc''
      simp [midOp_apply, hc'']
    · simp
  · intro a'' _ ha''
    refine Finset.sum_eq_zero fun x _ => ?_
    obtain ⟨β, γ⟩ := x
    simp [midOp_apply, ha'']
  · simp

theorem midOp_conj_eq (W : Operator B) (ρ : Operator (A × B × C)) :
    (midOp W : Operator (A × B × C)) * ρ * midOp Wᴴ = conjB W ρ := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [mul_midOp_apply]
  simp only [midOp_mul_apply, conjB, Finset.sum_mul, Matrix.conjTranspose_apply]
  exact Finset.sum_comm


/-- The `AC` marginal of an operator on `A ⊗ B ⊗ C`. -/
def marginalAC (M : Operator (A × B × C)) : Operator (A × C) :=
  fun x y => ∑ b : B, M (x.1, b, x.2) (y.1, b, y.2)

theorem trace_eq_marginalAC (M : Operator (A × B × C)) :
    M.trace = ∑ a : A, ∑ c : C, marginalAC M (a, c) (a, c) := by
  simp only [Matrix.trace, Matrix.diag_apply, marginalAC, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm

theorem marginalAC_conj (W : Operator B) (hW : Wᴴ * W = 1) (N : Operator (A × B × C)) :
    marginalAC ((midOp Wᴴ : Operator (A × B × C)) * N * midOp W) = marginalAC N := by
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  ext ⟨a, c⟩ ⟨a', c'⟩
  simp only [marginalAC]
  simp only [mul_midOp_apply, midOp_mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
  have : ∀ β β' : B, (∑ b : B, star (W β b) * W β' b) = if β = β' then 1 else 0 := by
    intro β β'
    have h := congrFun (congrFun hW' β') β
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    rw [← (by simp [eq_comm] : (if β' = β then (1:ℂ) else 0) = if β = β' then 1 else 0), ← h]
    exact Finset.sum_congr rfl fun b _ => by ring
  have comm3 : ∀ f : B → B → B → ℂ, ∑ x, ∑ x1, ∑ i, f x x1 i = ∑ i, ∑ x1, ∑ x, f x x1 i := by
    intro f
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x1 _ => Finset.sum_comm, Finset.sum_comm]
  rw [comm3]
  calc ∑ i, ∑ x1, ∑ x, star (W i x) * N (a, i, c) (a', x1, c') * W x1 x
      = ∑ i, ∑ x1, N (a, i, c) (a', x1, c') * (if i = x1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x1 _ => ?_
        rw [← this i x1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, N (a, x, c) (a', x, c') := by simp


/-- Sector data extracted from a Hayden--Jozsa--Petz--Winter decomposition, phrased with
generic finite types: a unitary `W` on `B`, a sector label `s : B → Fin m`, such that
`W ρ Wᴴ` is block diagonal in the sector labels (`off`) and its `AC` marginal on each
sector is `p_j α_j ⊗ γ_j` (`marg`). -/
structure SectorData (ρ : Operator (A × B × C)) where
  m : ℕ
  W : Operator B
  hW : Wᴴ * W = 1
  s : B → Fin m
  p : Fin m → ℝ
  p_nonneg : ∀ j, 0 ≤ p j
  α : Fin m → Operator A
  γ : Fin m → Operator C
  trace_α : ∀ j, (α j).trace = 1
  trace_γ : ∀ j, (γ j).trace = 1
  off : ∀ a b c a' b' c', s b ≠ s b' → conjB W ρ (a, b, c) (a', b', c') = 0
  marg : ∀ j a a' c c',
    ∑ b : B, (if s b = j then conjB W ρ (a, b, c) (a', b, c') else 0) =
      (p j : ℂ) * α j a a' * γ j c c'

namespace SectorData

variable {ρ : Operator (A × B × C)} (D : SectorData ρ)

/-- The coordinate projection onto sector `j`. -/
def E (j : Fin D.m) : Operator B := Matrix.diagonal fun b => if D.s b = j then 1 else 0

/-- The sector projection `Wᴴ E_j W`. -/
def P (j : Fin D.m) : Operator B := D.Wᴴ * D.E j * D.W

/-- The unnormalised sector component `P_j ρ P_j`. -/
def Q (j : Fin D.m) : Operator (A × B × C) :=
  (midOp (D.P j) : Operator (A × B × C)) * ρ * midOp (D.P j)

theorem hW' : D.W * D.Wᴴ = 1 := mul_eq_one_comm.mp D.hW

theorem E_mul (j k : Fin D.m) : D.E j * D.E k = if j = k then D.E j else 0 := by
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, E, Matrix.diagonal_mul_diagonal]
    congr 1
    funext b
    split_ifs <;> simp
  · rw [if_neg h, E, E, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1
    funext b
    by_cases h1 : D.s b = j
    · have : D.s b ≠ k := fun h2 => h (h1.symm.trans h2)
      simp [h1, this, h]
    · simp [h1]

theorem E_herm (j : Fin D.m) : (D.E j)ᴴ = D.E j := by
  simp [E, Matrix.diagonal_conjTranspose]

theorem sum_E : ∑ j, D.E j = 1 := by
  ext b b'
  simp only [E, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : b = b' <;> simp [h]

theorem P_herm (j : Fin D.m) : (D.P j)ᴴ = D.P j := by
  simp [P, Matrix.conjTranspose_mul, E_herm, mul_assoc]

theorem P_mul (j k : Fin D.m) : D.P j * D.P k = if j = k then D.P j else 0 := by
  have key : ∀ X Y : Operator B, (D.Wᴴ * X * D.W) * (D.Wᴴ * Y * D.W) =
      D.Wᴴ * (X * Y) * D.W := by
    intro X Y
    calc _ = D.Wᴴ * X * (D.W * D.Wᴴ) * Y * D.W := by simp only [mul_assoc]
      _ = _ := by rw [D.hW', mul_one]; simp only [mul_assoc]
  unfold P
  rw [key, E_mul]
  split_ifs <;> simp

theorem sum_P : ∑ j, D.P j = 1 := by
  have : ∑ j, D.P j = D.Wᴴ * (∑ j, D.E j) * D.W := by
    simp only [P, Finset.mul_sum, Finset.sum_mul]
  rw [this, sum_E, mul_one, D.hW]

theorem midOp_Wh_W : (midOp D.Wᴴ : Operator (A × B × C)) * midOp D.W = 1 := by
  rw [← midOp_mul, D.hW, midOp_one]

theorem midOp_W_Wh : (midOp D.W : Operator (A × B × C)) * midOp D.Wᴴ = 1 := by
  rw [← midOp_mul, D.hW', midOp_one]

theorem cross (j k : Fin D.m) :
    (midOp (D.P j) : Operator (A × B × C)) * ρ * midOp (D.P k) =
      midOp D.Wᴴ * (midOp (D.E j) * conjB D.W ρ * midOp (D.E k)) * midOp D.W := by
  rw [← midOp_conj_eq]
  simp only [P, midOp_mul, mul_assoc]

theorem midOp_diag_apply (d d' : B → ℂ) (M : Operator (A × B × C)) (a a' : A)
    (b b' : B) (c c' : C) :
    (((midOp (Matrix.diagonal d) : Operator (A × B × C)) * M *
        midOp (Matrix.diagonal d') : Operator (A × B × C))) (a, b, c) (a', b', c') =
      d b * M (a, b, c) (a', b', c') * d' b' := by
  rw [mul_midOp_apply]
  simp only [midOp_mul_apply, Matrix.diagonal_apply]
  simp

theorem N_apply (j k : Fin D.m) (a a' : A) (b b' : B) (c c' : C) :
    (((midOp (D.E j) : Operator (A × B × C)) * conjB D.W ρ * midOp (D.E k) :
        Operator (A × B × C))) (a, b, c) (a', b', c') =
      (if D.s b = j then 1 else 0) * conjB D.W ρ (a, b, c) (a', b', c') *
        (if D.s b' = k then 1 else 0) :=
  midOp_diag_apply _ _ _ _ _ _ _ _ _

theorem N_cross_zero {j k : Fin D.m} (h : j ≠ k) :
    (midOp (D.E j) : Operator (A × B × C)) * conjB D.W ρ * midOp (D.E k) = 0 := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [N_apply]
  by_cases h1 : D.s b = j
  · by_cases h2 : D.s b' = k
    · have : D.s b ≠ D.s b' := fun h3 => h (h1.symm.trans (h3.trans h2))
      simp [D.off a b c a' b' c' this]
    · simp [h2]
  · simp [h1]

theorem Q_eq (j : Fin D.m) :
    D.Q j = midOp D.Wᴴ * (midOp (D.E j) * conjB D.W ρ * midOp (D.E j)) * midOp D.W :=
  D.cross j j

theorem Q_cross_zero {j k : Fin D.m} (h : j ≠ k) :
    (midOp (D.P j) : Operator (A × B × C)) * ρ * midOp (D.P k) = 0 := by
  rw [D.cross, D.N_cross_zero h]
  simp

theorem sum_Q : ∑ j, D.Q j = ρ := by
  have h1 : (∑ j, (midOp (D.P j) : Operator (A × B × C))) = 1 := by
    rw [← midOp_sum, D.sum_P, midOp_one]
  calc ∑ j, D.Q j
      = ∑ j, ∑ k, (midOp (D.P j) : Operator (A × B × C)) * ρ * midOp (D.P k) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · rfl
        · intro k _ hk
          exact D.Q_cross_zero (Ne.symm hk)
        · simp
    _ = (∑ j, (midOp (D.P j) : Operator (A × B × C))) * ρ *
          ∑ k, (midOp (D.P k) : Operator (A × B × C)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ρ := by rw [h1]; simp

theorem marginalAC_Q (j : Fin D.m) (a a' : A) (c c' : C) :
    marginalAC (D.Q j) (a, c) (a', c') = (D.p j : ℂ) * D.α j a a' * D.γ j c c' := by
  rw [D.Q_eq, marginalAC_conj _ D.hW]
  rw [← D.marg j a a' c c']
  simp only [marginalAC, N_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : D.s b = j <;> simp [h]

theorem trace_Q (j : Fin D.m) : (D.Q j).trace = (D.p j : ℂ) := by
  rw [trace_eq_marginalAC]
  simp only [marginalAC_Q]
  have hγ := D.trace_γ j
  have hα := D.trace_α j
  simp only [Matrix.trace, Matrix.diag_apply] at hγ hα
  have : ∀ a : A, ∑ c : C, (D.p j : ℂ) * D.α j a a * D.γ j c c = (D.p j : ℂ) * D.α j a a := by
    intro a
    rw [← Finset.mul_sum, hγ, mul_one]
  simp only [this]
  rw [← Finset.mul_sum, hα, mul_one]

theorem Q_psd (hρ : ρ.PosSemidef) (j : Fin D.m) : (D.Q j).PosSemidef := by
  have := hρ.mul_mul_conjTranspose_same (midOp (D.P j) : Operator (A × B × C))
  rwa [← midOp_conjTranspose, D.P_herm] at this

theorem Q_eq_zero (hρ : ρ.PosSemidef) {j : Fin D.m} (hj : D.p j = 0) : D.Q j = 0 :=
  ((D.Q_psd hρ j).trace_eq_zero_iff).mp (by rw [D.trace_Q, hj]; simp)


section Absorb

open Classical

/-- The total projection onto the sectors of zero weight. -/
def R : Operator B := ∑ z ∈ Finset.univ.filter (fun z => ¬ 0 < D.p z), D.P z

theorem R_mul_P {k : Fin D.m} (hk : 0 < D.p k) : D.R * D.P k = 0 := by
  rw [R, Finset.sum_mul]
  refine Finset.sum_eq_zero fun z hz => ?_
  have : z ≠ k := by
    rintro rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact hz hk
  rw [D.P_mul, if_neg this]

theorem P_mul_R {k : Fin D.m} (hk : 0 < D.p k) : D.P k * D.R = 0 := by
  rw [R, Finset.mul_sum]
  refine Finset.sum_eq_zero fun z hz => ?_
  have : k ≠ z := by
    rintro rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact hz hk
  rw [D.P_mul, if_neg this]

theorem R_mul_R : D.R * D.R = D.R := by
  rw [R, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single z]
  · rw [D.P_mul, if_pos rfl]
  · intro z' _ hz'
    rw [D.P_mul, if_neg (Ne.symm hz')]
  · intro h
    exact absurd hz h

theorem R_herm : D.Rᴴ = D.R := by
  simp [R, Matrix.conjTranspose_sum, D.P_herm]

theorem midOp_R_mul (hρ : ρ.PosSemidef) :
    (midOp D.R : Operator (A × B × C)) * ρ = 0 := by
  calc (midOp D.R : Operator (A × B × C)) * ρ
      = midOp D.R * ∑ k, D.Q k := by rw [D.sum_Q]
    _ = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 0 < D.p k
      · rw [Q, ← mul_assoc, ← mul_assoc, ← midOp_mul, D.R_mul_P hk, midOp_zero, zero_mul,
          zero_mul]
      · rw [D.Q_eq_zero hρ (le_antisymm (not_lt.mp hk) (D.p_nonneg k))]
        simp

theorem mul_midOp_R (hρ : ρ.PosSemidef) :
    ρ * (midOp D.R : Operator (A × B × C)) = 0 := by
  calc ρ * (midOp D.R : Operator (A × B × C))
      = (∑ k, D.Q k) * midOp D.R := by rw [D.sum_Q]
    _ = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 0 < D.p k
      · rw [Q, mul_assoc, mul_assoc, ← midOp_mul, D.P_mul_R hk, midOp_zero]
        simp
      · rw [D.Q_eq_zero hρ (le_antisymm (not_lt.mp hk) (D.p_nonneg k))]
        simp

/-- `P_j` plus, for the distinguished sector `j0`, the zero-weight projection. -/
def proj (j0 j : Fin D.m) : Operator B := D.P j + if j = j0 then D.R else 0

theorem proj_herm (j0 j : Fin D.m) : (D.proj j0 j)ᴴ = D.proj j0 j := by
  unfold proj
  split_ifs <;> simp [Matrix.conjTranspose_add, D.P_herm, D.R_herm]

theorem proj_mul {j0 j k : Fin D.m} (hj : 0 < D.p j) (hk : 0 < D.p k) :
    D.proj j0 j * D.proj j0 k = if j = k then D.proj j0 j else 0 := by
  unfold proj
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl]
    by_cases h : j = j0
    · simp only [if_pos h]
      rw [add_mul, mul_add, mul_add, D.P_mul, if_pos rfl, D.P_mul_R hj, D.R_mul_P hj,
        D.R_mul_R]
      simp
    · simp only [if_neg h, add_zero]
      rw [D.P_mul, if_pos rfl]
  · rw [if_neg hjk]
    have hP := D.P_mul j k
    rw [if_neg hjk] at hP
    by_cases h1 : j = j0
    · have h2 : k ≠ j0 := fun h2 => hjk (h1.trans h2.symm)
      simp only [if_pos h1, if_neg h2, add_zero]
      rw [add_mul, hP, D.R_mul_P hk, add_zero]
    · by_cases h2 : k = j0
      · simp only [if_neg h1, if_pos h2, add_zero]
        rw [mul_add, hP, D.P_mul_R hj]
        simp
      · simp only [if_neg h1, if_neg h2, add_zero]
        exact hP

theorem midOp_proj_conj (hρ : ρ.PosSemidef) {j0 j : Fin D.m} :
    (midOp (D.proj j0 j) : Operator (A × B × C)) * ρ * midOp (D.proj j0 j) = D.Q j := by
  have e2 := D.midOp_R_mul hρ
  have e3 := D.mul_midOp_R hρ
  unfold proj
  by_cases h : j = j0
  · simp only [if_pos h]
    rw [midOp_add]
    simp only [add_mul, mul_add]
    have a1 : (midOp (D.P j) : Operator (A × B × C)) * ρ * midOp D.R = 0 := by
      rw [mul_assoc, e3, mul_zero]
    have a2 : (midOp D.R : Operator (A × B × C)) * ρ * midOp (D.P j) = 0 := by
      rw [e2, zero_mul]
    have a3 : (midOp D.R : Operator (A × B × C)) * ρ * midOp D.R = 0 := by
      rw [e2, zero_mul]
    rw [a1, a2, a3]
    simp [Q]
  · simp [Q, h]

end Absorb


theorem sum_pos_subtype {M : Type*} [AddCommMonoid M] (f : Fin D.m → M)
    (hf : ∀ j, ¬ 0 < D.p j → f j = 0) :
    ∑ i : {j : Fin D.m // 0 < D.p j}, f i.1 = ∑ j, f j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => 0 < D.p j) (by simp) f,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by
    by_cases h : 0 < D.p j
    · simp [h]
    · simp [h, hf j h]

theorem exists_pos_weight (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) : ∃ j, 0 < D.p j := by
  by_contra h
  push Not at h
  have h0 : ρ = 0 := by
    rw [← D.sum_Q]
    exact Finset.sum_eq_zero fun j _ =>
      D.Q_eq_zero hρ (le_antisymm (h j) (D.p_nonneg j))
  rw [h0] at ht
  simp at ht

end SectorData

/-- The decomposition of a Markov state used in the proof of
`thm:decomposition-extendible`: `ρ = ∑ᵢ pᵢ ρⁱ` with `ρⁱ = pᵢ⁻¹ Pᵢ ρ Pᵢ`, where the `Pᵢ` are
mutually orthogonal projections on the middle factor `B`, summing to one, and each `ρⁱ`
has product `A C` marginal. -/
structure MarkovSectorDecomposition (ρ : QState (A × B × C)) (ι : Type) [Fintype ι] where
  weight : ι → ℝ
  proj : ι → Operator B
  state : ι → QState (A × B × C)
  weight_pos : ∀ i, 0 < weight i
  sum_weight : ∑ i, weight i = 1
  proj_isHermitian : ∀ i, (proj i)ᴴ = proj i
  proj_mul_self : ∀ i, proj i * proj i = proj i
  proj_mul_proj : ∀ i j, i ≠ j → proj i * proj j = 0
  sum_proj : ∑ i, proj i = 1
  weight_eq_trace : ∀ i,
    (weight i : ℂ) = ((midOp (proj i) : Operator (A × B × C)) * ρ.val).trace
  state_val : ∀ i, (state i).val = (((weight i)⁻¹ : ℝ) : ℂ) •
    ((midOp (proj i) : Operator (A × B × C)) * ρ.val * midOp (proj i))
  sum_state : ρ.val = ∑ i, (weight i : ℂ) • (state i).val
  state_mul_state : ∀ i j, i ≠ j → (state i).val * (state j).val = 0
  independent : ∀ i, ∃ (α : Operator A) (γ : Operator C), α.trace = 1 ∧ γ.trace = 1 ∧
    marginalAC (state i).val = α ⊗ₖ γ

theorem exists_decomposition (ρ : QState (A × B × C)) (D : SectorData ρ.val) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (MarkovSectorDecomposition ρ ι) := by
  classical
  obtain ⟨j0, hj0⟩ := D.exists_pos_weight ρ.positive ρ.trace_one
  let ι := {j : Fin D.m // 0 < D.p j}
  refine ⟨ι, inferInstance, ?_⟩
  have hQ : ∀ i : ι, (midOp (D.proj j0 i.1) : Operator (A × B × C)) * ρ.val *
      midOp (D.proj j0 i.1) = D.Q i.1 := fun i => D.midOp_proj_conj ρ.positive
  have hpm : ∀ i k : ι, D.proj j0 i.1 * D.proj j0 k.1 =
      if i = k then D.proj j0 i.1 else 0 := by
    intro i k
    rw [D.proj_mul i.2 k.2]
    by_cases h : i = k
    · subst h; simp
    · have : i.1 ≠ k.1 := fun e => h (Subtype.ext e)
      simp [h, this]
  have hmid : ∀ i k : ι, (midOp (D.proj j0 i.1) : Operator (A × B × C)) *
      midOp (D.proj j0 k.1) = if i = k then midOp (D.proj j0 i.1) else 0 := by
    intro i k
    rw [← midOp_mul, hpm]
    split_ifs <;> simp [midOp_zero]
  have hinv : ∀ i : ι, 0 ≤ (((D.p i.1)⁻¹ : ℝ) : ℂ) := fun i =>
    Complex.zero_le_real.2 (inv_nonneg.2 (D.p_nonneg _))
  have hne : ∀ i : ι, (D.p i.1 : ℂ) ≠ 0 := fun i => by exact_mod_cast i.2.ne'
  have hmul : ∀ i : ι, (((D.p i.1)⁻¹ : ℝ) : ℂ) * (D.p i.1 : ℂ) = 1 := fun i => by
    rw [Complex.ofReal_inv]; exact inv_mul_cancel₀ (hne i)
  let st : ι → QState (A × B × C) := fun i =>
    ⟨(((D.p i.1)⁻¹ : ℝ) : ℂ) • D.Q i.1, (D.Q_psd ρ.positive i.1).smul (hinv i), by
      rw [Matrix.trace_smul, D.trace_Q, smul_eq_mul, hmul]⟩
  have hst : ∀ i : ι, (st i).val = (((D.p i.1)⁻¹ : ℝ) : ℂ) • D.Q i.1 := fun i => rfl
  have hmid_self : ∀ i : ι, (midOp (D.proj j0 i.1) : Operator (A × B × C)) *
      midOp (D.proj j0 i.1) = midOp (D.proj j0 i.1) := fun i => by simpa using hmid i i
  refine ⟨{
    weight := fun i => D.p i.1
    proj := fun i => D.proj j0 i.1
    state := st
    weight_pos := fun i => i.2
    sum_weight := ?_
    proj_isHermitian := fun i => D.proj_herm j0 i.1
    proj_mul_self := fun i => by
      have := hpm i i
      rwa [if_pos rfl] at this
    proj_mul_proj := fun i k hik => by
      have := hpm i k
      rwa [if_neg hik] at this
    sum_proj := ?_
    weight_eq_trace := fun i => ?_
    state_val := fun i => ?_
    sum_state := ?_
    state_mul_state := fun i k hik => ?_
    independent := fun i => ?_ }⟩
  · -- sum of weights
    have h1 : (∑ j, (D.p j : ℂ)) = 1 := by
      rw [← ρ.trace_one]
      conv_rhs => rw [← D.sum_Q]
      rw [Matrix.trace_sum]
      simp [D.trace_Q]
    have h2 : ∑ i : ι, D.p i.1 = ∑ j, D.p j :=
      D.sum_pos_subtype (fun j => D.p j) (fun j hj =>
        le_antisymm (not_lt.mp hj) (D.p_nonneg j))
    show ∑ i : ι, D.p i.1 = 1
    rw [h2]
    exact_mod_cast h1
  · -- sum of projections
    have e1 : ∑ i : ι, D.P i.1 = ∑ j ∈ Finset.univ.filter (fun j => 0 < D.p j), D.P j :=
      (Finset.sum_subtype _ (by simp) _).symm
    have e2 : ∑ i : ι, (if i.1 = j0 then D.R else 0) = D.R := by
      rw [Finset.sum_eq_single ⟨j0, hj0⟩]
      · simp
      · intro b _ hb
        have : b.1 ≠ j0 := fun h => hb (Subtype.ext h)
        simp [this]
      · simp
    show ∑ i : ι, D.proj j0 i.1 = 1
    simp only [SectorData.proj]
    rw [Finset.sum_add_distrib, e1, e2]
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < D.p j) D.P
    rw [D.sum_P] at this
    exact this
  · -- weight = trace
    show (D.p i.1 : ℂ) = ((midOp (D.proj j0 i.1) : Operator (A × B × C)) * ρ.val).trace
    calc (D.p i.1 : ℂ) = (D.Q i.1).trace := (D.trace_Q _).symm
      _ = ((midOp (D.proj j0 i.1) : Operator (A × B × C)) * ρ.val *
            midOp (D.proj j0 i.1)).trace := by rw [hQ i]
      _ = ((midOp (D.proj j0 i.1) : Operator (A × B × C)) * midOp (D.proj j0 i.1) *
            ρ.val).trace := Matrix.trace_mul_cycle _ _ _
      _ = _ := by rw [hmid_self i]
  · -- state value
    show (st i).val = _
    rw [hst, hQ]
  · -- sum of states
    have : ∀ i : ι, (D.p i.1 : ℂ) • (st i).val = D.Q i.1 := fun i => by
      rw [hst, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ (hne i), one_smul]
    calc ρ.val = ∑ j, D.Q j := D.sum_Q.symm
      _ = ∑ i : ι, D.Q i.1 :=
        (D.sum_pos_subtype (fun j => D.Q j) (fun j hj =>
          D.Q_eq_zero ρ.positive (le_antisymm (not_lt.mp hj) (D.p_nonneg j)))).symm
      _ = _ := Finset.sum_congr rfl fun i _ => (this i).symm
  · -- orthogonality
    show (st i).val * (st k).val = 0
    rw [hst, hst, smul_mul_assoc, mul_smul_comm, ← hQ i, ← hQ k]
    have : (midOp (D.proj j0 i.1) : Operator (A × B × C)) * ρ.val * midOp (D.proj j0 i.1) *
        ((midOp (D.proj j0 k.1) : Operator (A × B × C)) * ρ.val * midOp (D.proj j0 k.1)) = 0 := by
      calc _ = ((midOp (D.proj j0 i.1) : Operator (A × B × C)) * ρ.val) *
            (midOp (D.proj j0 i.1) * midOp (D.proj j0 k.1)) *
            (ρ.val * midOp (D.proj j0 k.1)) := by simp only [mul_assoc]
        _ = 0 := by
          rw [hmid i k, if_neg (fun h => hik (by simpa using h))]
          simp
    rw [this]
    simp
  · -- product marginal
    refine ⟨D.α i.1, D.γ i.1, D.trace_α _, D.trace_γ _, ?_⟩
    ext ⟨a, c⟩ ⟨a', c'⟩
    have h1 : marginalAC (st i).val (a, c) (a', c') =
        (((D.p i.1)⁻¹ : ℝ) : ℂ) * marginalAC (D.Q i.1) (a, c) (a', c') := by
      simp [marginalAC, hst, Finset.mul_sum]
    rw [h1, D.marginalAC_Q, Matrix.kroneckerMap_apply]
    calc (((D.p i.1)⁻¹ : ℝ) : ℂ) * ((D.p i.1 : ℂ) * D.α i.1 a a' * D.γ i.1 c c')
        = ((((D.p i.1)⁻¹ : ℝ) : ℂ) * (D.p i.1 : ℂ)) * D.α i.1 a a' * D.γ i.1 c c' := by ring
      _ = _ := by rw [hmul, one_mul]


/-- Extraction of the sector data from the Hayden--Jozsa--Petz--Winter / Hayashi
decomposition on `Fin` factors. -/
def sectorDataOfHayashi {dA dB dC : ℕ}
    (ρ : Operator (Fin dA × Fin dB × Fin dC))
    (H : HayashiMarkovDecomposition ρ) : SectorData ρ where
  m := H.m
  W := (H.U_B : Matrix (Fin dB) (Fin dB) ℂ)
  hW := by
    have := Matrix.UnitaryGroup.star_mul_self H.U_B
    simpa [Matrix.star_eq_conjTranspose] using this
  s := fun b => (H.decompB b).1
  p := H.p
  p_nonneg := H.hp_nonneg
  α := fun j a a' => ∑ l : Fin (H.dL j), H.ρ_left j (a, l) (a', l)
  γ := fun j c c' => ∑ r : Fin (H.dR j), H.ρ_right j (r, c) (r, c')
  trace_α := fun j => by
    have h := (H.hρ_left_dm j).2
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] at h ⊢
    exact h
  trace_γ := fun j => by
    have h := (H.hρ_right_dm j).2
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] at h
    change ∑ c, ∑ r, H.ρ_right j (r, c) (r, c) = 1
    rw [Finset.sum_comm]
    exact h
  off := by
    intro a b c a' b' c' hbb
    obtain ⟨⟨k, l, r⟩, rfl⟩ := H.decompB.symm.surjective b
    obtain ⟨⟨k', l', r'⟩, rfl⟩ := H.decompB.symm.surjective b'
    simp only [Equiv.apply_symm_apply] at hbb
    have h := H.h_state_apply_middle_sector a a' c c' k k' l r l' r'
    rw [dif_neg hbb] at h
    exact h
  marg := by
    intro j a a' c c'
    have key : ∀ (l : Fin (H.dL j)) (r : Fin (H.dR j)),
        conjB (H.U_B : Matrix (Fin dB) (Fin dB) ℂ) ρ (a, H.decompB.symm ⟨j, (l, r)⟩, c)
          (a', H.decompB.symm ⟨j, (l, r)⟩, c') =
        (H.p j : ℂ) * H.ρ_left j (a, l) (a', l) * H.ρ_right j (r, c) (r, c') := by
      intro l r
      have h := H.h_state_apply_middle_sector a a' c c' j j l r l r
      simpa [conjB] using h
    have e := Equiv.sum_comp H.decompB.symm (fun b : Fin dB =>
      if (H.decompB b).1 = j then
        conjB (H.U_B : Matrix (Fin dB) (Fin dB) ℂ) ρ (a, b, c) (a', b, c') else 0)
    show ∑ b : Fin dB, (if (H.decompB b).1 = j then
        conjB (H.U_B : Matrix (Fin dB) (Fin dB) ℂ) ρ (a, b, c) (a', b, c') else 0) = _
    rw [← e, Fintype.sum_sigma]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single j]
    · simp only [if_true]
      rw [Fintype.sum_prod_type]
      simp only [key]
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    · intro k _ hk
      simp [hk]
    · simp


section Transport

variable {A' B' C' : Type*}
variable [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
variable [Fintype C'] [DecidableEq C']

theorem conjB_relabel (eA : A' ≃ A) (eB : B' ≃ B) (eC : C' ≃ C) (W' : Operator B')
    (ρ : Operator (A × B × C)) (a a' : A) (b b' : B) (c c' : C) :
    conjB (W'.submatrix eB.symm eB.symm) ρ (a, b, c) (a', b', c') =
      conjB W' (ρ.submatrix (eA.prodCongr (eB.prodCongr eC)) (eA.prodCongr (eB.prodCongr eC)))
        (eA.symm a, eB.symm b, eC.symm c) (eA.symm a', eB.symm b', eC.symm c') := by
  unfold conjB
  refine Fintype.sum_equiv eB.symm _ _ fun β => ?_
  refine Fintype.sum_equiv eB.symm _ _ fun β' => ?_
  simp

/-- Sector data is invariant under relabeling of the finite basis of each factor. -/
def SectorData.relabel (eA : A' ≃ A) (eB : B' ≃ B) (eC : C' ≃ C)
    (ρ : Operator (A × B × C))
    (D : SectorData
      (ρ.submatrix (eA.prodCongr (eB.prodCongr eC)) (eA.prodCongr (eB.prodCongr eC)))) :
    SectorData ρ where
  m := D.m
  W := D.W.submatrix eB.symm eB.symm
  hW := by
    have h := congrArg (fun M : Operator B' => M.submatrix eB.symm eB.symm) D.hW
    simpa [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv] using h
  s := fun b => D.s (eB.symm b)
  p := D.p
  p_nonneg := D.p_nonneg
  α := fun j => (D.α j).submatrix eA.symm eA.symm
  γ := fun j => (D.γ j).submatrix eC.symm eC.symm
  trace_α := fun j => by
    rw [Matrix.trace_submatrix_equiv]; exact D.trace_α j
  trace_γ := fun j => by
    rw [Matrix.trace_submatrix_equiv]; exact D.trace_γ j
  off := by
    intro a b c a' b' c' h
    rw [conjB_relabel eA eB eC]
    exact D.off _ _ _ _ _ _ h
  marg := by
    intro j a a' c c'
    have h := D.marg j (eA.symm a) (eA.symm a') (eC.symm c) (eC.symm c')
    refine Eq.trans ?_ (h.trans (by simp))
    refine Fintype.sum_equiv eB.symm _ _ fun b => ?_
    rw [conjB_relabel eA eB eC]

end Transport


/-- Move the middle factor to the front. -/
def moveMiddle : A × B × C ≃ B × A × C where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun y := (y.2.1, y.1, y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `AC` marginal of a state, as a state, obtained by discarding `B`. -/
def marginalACState (ρ : QState (A × B × C)) : QState (A × C) :=
  MarkovTensor.discardLeftChannel.mapState (MarkovTensor.relabel moveMiddle ρ)

theorem marginalACState_val (ρ : QState (A × B × C)) :
    (marginalACState ρ).val = marginalAC ρ.val := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  change Matrix.partialTraceLeft (ρ.val.submatrix moveMiddle.symm moveMiddle.symm)
    (a, c) (a', c') = _
  simp [Matrix.partialTraceLeft_apply, marginalAC, moveMiddle]

/-- The `A` marginal of a state on `A ⊗ B ⊗ C`. -/
def marginalA (ρ : QState (A × B × C)) : QState A :=
  MarkovTensor.discardRightChannel.mapState (marginalACState ρ)

/-- The `C` marginal of a state on `A ⊗ B ⊗ C`. -/
def marginalC (ρ : QState (A × B × C)) : QState C :=
  MarkovTensor.discardLeftChannel.mapState (marginalACState ρ)

/-- The mutual information `I(A:C) = S(A) + S(C) - S(AC)`. -/
def mutualInfoAC (ρ : QState (A × B × C)) : ℝ :=
  entropy (marginalA ρ) + entropy (marginalC ρ) - entropy (marginalACState ρ)

theorem mutualInfoAC_eq_zero_of_product (ρ : QState (A × B × C)) (α : Operator A)
    (γ : Operator C) (hα : α.trace = 1) (hγ : γ.trace = 1)
    (h : marginalAC ρ.val = α ⊗ₖ γ) : mutualInfoAC ρ = 0 := by
  have hAC : (marginalACState ρ).val = α ⊗ₖ γ := by rw [marginalACState_val, h]
  have hA : (marginalA ρ).val = α := by
    ext a a'
    change Matrix.partialTraceRight (marginalACState ρ).val a a' = α a a'
    rw [Matrix.partialTraceRight_apply, hAC]
    simp only [Matrix.kroneckerMap_apply]
    rw [← Finset.mul_sum]
    have : ∑ c, γ c c = 1 := hγ
    rw [this, mul_one]
  have hC : (marginalC ρ).val = γ := by
    ext c c'
    change Matrix.partialTraceLeft (marginalACState ρ).val c c' = γ c c'
    rw [Matrix.partialTraceLeft_apply, hAC]
    simp only [Matrix.kroneckerMap_apply]
    rw [← Finset.sum_mul]
    have : ∑ a, α a a = 1 := hα
    rw [this, one_mul]
  have hαp : α.PosSemidef := hA ▸ (marginalA ρ).positive
  have hγp : γ.PosSemidef := hC ▸ (marginalC ρ).positive
  have e1 : entropy (marginalA ρ) = vonNeumannEntropy α hαp.isHermitian :=
    vonNeumannEntropy_congr hA _ _
  have e2 : entropy (marginalC ρ) = vonNeumannEntropy γ hγp.isHermitian :=
    vonNeumannEntropy_congr hC _ _
  have e3 : entropy (marginalACState ρ) =
      vonNeumannEntropy (α ⊗ₖ γ) (hαp.kronecker hγp).isHermitian :=
    vonNeumannEntropy_congr hAC _ _
  unfold mutualInfoAC
  rw [e1, e2, e3, vonNeumannEntropy_kronecker hαp hγp hα hγ]
  ring

namespace MarkovSectorDecomposition

variable {ρ : QState (A × B × C)} {ι : Type} [Fintype ι]

theorem mutualInfoAC_state_eq_zero (D : MarkovSectorDecomposition ρ ι) (i : ι) :
    mutualInfoAC (D.state i) = 0 := by
  obtain ⟨α, γ, hα, hγ, h⟩ := D.independent i
  exact mutualInfoAC_eq_zero_of_product _ α γ hα hγ h

end MarkovSectorDecomposition

/-- **Hayden--Jozsa--Petz--Winter decomposition in the form used by
`thm:decomposition-extendible`.**  A state `ρ` on `A ⊗ B ⊗ C` with `I(A:C|B)_ρ = 0`
decomposes as `ρ = ∑ᵢ pᵢ ρⁱ`, `pᵢ > 0`, `ρⁱ = pᵢ⁻¹ Pᵢ ρ Pᵢ`, with `Pᵢ` mutually
orthogonal projections on `B` summing to one and `I(A:C)_{ρⁱ} = 0` (indeed the `AC`
marginal of `ρⁱ` is a product). -/
theorem exists_markovSectorDecomposition (ρ : QState (A × B × C))
    (h : conditionalMutualInfo ρ = 0) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (MarkovSectorDecomposition ρ ι) := by
  have hM := (conditionalMutualInfo_eq_zero_iff ρ).mp h
  obtain ⟨H⟩ := Entropy.exists_quantumMarkovDecomposition_of_ssaEquality
    (encodeTripartite ρ.val) (encodeTripartite_density ρ.val ⟨ρ.positive, ρ.trace_one⟩) hM
  exact exists_decomposition ρ (SectorData.relabel (Fintype.equivFin A).symm
    (Fintype.equivFin B).symm (Fintype.equivFin C).symm ρ.val
    (sectorDataOfHayashi _ H))

end ExtendibilityPaper.MarkovDecomposition

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.MarkovDecomposition.exists_markovSectorDecomposition,
      ``ExtendibilityPaper.MarkovDecomposition.MarkovSectorDecomposition.mutualInfoAC_state_eq_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
