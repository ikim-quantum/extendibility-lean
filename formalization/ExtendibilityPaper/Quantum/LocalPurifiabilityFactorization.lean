import ExtendibilityPaper.Quantum.LocalPurifiabilityEntropy
import ExtendibilityPaper.Quantum.LocalPurifiabilityGram
import ExtendibilityPaper.Quantum.LocalPurifiabilityStructure
import QICLean.Algebra.OrthogonalProjection
import QICLean.Analysis.SupportCompression

/-!
# Tensor-factor structure of locally purifiable states

The constructive direction of Definition `def:loc_puri` uses minimal
purifications of the two independent marginals and uniqueness of purification.
Zero eigenvalues are removed by passing to the support of each marginal.
-/

noncomputable section
open Matrix ExtendibilityPaper.MarkovTensor
open scoped Matrix ComplexOrder Kronecker

namespace ExtendibilityPaper.LocalPurifiabilityFactorization

/-- A density matrix has a square-root factor with faithful column Gram
matrix. The number of columns is precisely its support dimension. -/
theorem exists_minimalFactor_fin {d : ℕ} (ρ : QState (Fin d)) :
    ∃ (n : ℕ) (L : Matrix (Fin d) (Fin n) ℂ),
      L * Lᴴ = ρ.val ∧ (Lᴴ * L).PosDef := by
  obtain ⟨n, U, hU, hRange⟩ :=
    ρ.positive.isOrthogonalProjection_supportProj.exists_range_isometry
  let S := ρ.positive.isHermitian.cfc Real.sqrt
  have hS : Sᴴ = S := ρ.positive.cfc_sqrt_isHermitian.eq
  refine ⟨n, S * U, ?_, ?_⟩
  · rw [conjTranspose_mul, hS]
    calc
      S * U * (Uᴴ * S) = S * (U * Uᴴ) * S := by simp only [Matrix.mul_assoc]
      _ = S * ρ.positive.supportProj * S := by rw [hRange]
      _ = S * S := congrArg (fun X => X * S) ρ.positive.cfc_sqrt_mul_supportProj
      _ = ρ.val := ρ.positive.cfc_sqrt_mul_self
  · have hfaithful := ρ.positive.compression_on_support_posDef
      (V := Uᴴ) (by simpa using hU) (by simpa using hRange)
    rw [conjTranspose_conjTranspose] at hfaithful
    have he : (S * U)ᴴ * (S * U) = Uᴴ * ρ.val * U := by
      rw [conjTranspose_mul, hS]
      calc
        Uᴴ * S * (S * U) = Uᴴ * (S * S) * U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [ρ.positive.cfc_sqrt_mul_self]
    rwa [he]

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- Minimal factors do not depend on choosing `Fin` labels for the physical system. -/
theorem exists_minimalFactor (ρ : QState A) :
    ∃ (n : ℕ) (L : Matrix A (Fin n) ℂ),
      L * Lᴴ = ρ.val ∧ (Lᴴ * L).PosDef := by
  let e := Fintype.equivFin A
  obtain ⟨n, L, hL, hfaithful⟩ := exists_minimalFactor_fin (relabel e ρ)
  let M : Matrix A (Fin n) ℂ := fun a i => L (e a) i
  refine ⟨n, M, ?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have he := congrArg (fun X => X (e a) (e b)) hL
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, relabel_val,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, M] using he
  · have he : Mᴴ * M = Lᴴ * L := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M]
      exact e.sum_comp (fun a => star (L a i) * L a j)
    rwa [he]

/-- Vectorization of a rectangular factor as a pure projector. -/
def factorProjector (L : Matrix A B ℂ) : Operator (A × B) :=
  vecMulVec (fun x => L x.1 x.2) (star (fun x => L x.1 x.2))

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem factorProjector_marginal (L : Matrix A B ℂ) :
    partialTraceRight (factorProjector L) = L * Lᴴ := by
  ext i j
  simp only [partialTraceRight_apply, factorProjector, vecMulVec_apply,
    Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

def factorState (L : Matrix A B ℂ) (hL : (L * Lᴴ).trace = 1) : QState (A × B) where
  val := factorProjector L
  positive := posSemidef_vecMulVec_self_star _
  trace_one := by rw [← trace_partialTraceRight, factorProjector_marginal, hL]

theorem factorState_isPure (L : Matrix A B ℂ) (hL : (L * Lᴴ).trace = 1) :
    LocalPurifiabilityEntropy.IsPure (factorState L hL) := ⟨_, rfl⟩

theorem factorState_marginal (L : Matrix A B ℂ) (hL : (L * Lᴴ).trace = 1) :
    (discardRightChannel.mapState (factorState L hL)).val = L * Lᴴ :=
  factorProjector_marginal L

variable {L₁ L₂ : Type*}
variable [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]

/-- Minimal purifications of independent marginals embed isometrically into
any purification of their product. This is the vector-level uniqueness of
purification needed for the tensor split of the boundary system. -/
theorem exists_middle_isometry (τ : QState (A × B × C))
    (ψ : A × B × C → ℂ) (hψ : τ.val = vecMulVec ψ (star ψ))
    (L : Matrix A L₁ ℂ) (R : Matrix C L₂ ℂ)
    (hL : L * Lᴴ = partialTraceRight τ.val)
    (hR : R * Rᴴ = partialTraceLeft (partialTraceLeft τ.val))
    (hLf : (Lᴴ * L).PosDef) (hRf : (Rᴴ * R).PosDef)
    (hprod : (LocalPurifiabilityEntropy.marginalAC τ).val =
      partialTraceRight τ.val ⊗ₖ partialTraceLeft (partialTraceLeft τ.val)) :
    ∃ V : Matrix B (L₁ × L₂) ℂ, Vᴴ * V = 1 ∧
      ∀ a b c, ψ (a,b,c) = ∑ i : L₁ × L₂, V b i * (L a i.1 * R c i.2) := by
  let X := (L ⊗ₖ R)ᵀ
  let Y : Matrix B (A × C) ℂ := fun b ac => ψ (ac.1,b,ac.2)
  have hXX : X * Xᴴ = ((Lᴴ * L) ⊗ₖ (Rᴴ * R))ᵀ := by
    dsimp only [X]
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
      conjTranspose_kronecker, ← mul_kronecker_mul]
  have hXf : (X * Xᴴ).PosDef := by
    rw [hXX]
    exact (hLf.kronecker hRf).transpose
  have hXtX : Xᴴ * X =
      (partialTraceRight τ.val ⊗ₖ partialTraceLeft (partialTraceLeft τ.val))ᵀ := by
    dsimp only [X]
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
      conjTranspose_kronecker, ← mul_kronecker_mul, hL, hR]
  have hYtY : Yᴴ * Y = (LocalPurifiabilityEntropy.marginalAC τ).valᵀ := by
    ext ⟨a,c⟩ ⟨a',c'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    change (∑ b, star (ψ (a,b,c)) * ψ (a',b,c')) =
      ∑ b, τ.val (a',b,c') (a,b,c)
    rw [hψ]
    simp only [vecMulVec_apply, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro b _
    exact mul_comm _ _
  obtain ⟨V, hV, hVX⟩ := exists_isometry_of_gram_eq X Y
    (by rw [hXtX, hYtY, hprod]) hXf
  refine ⟨V, hV, ?_⟩
  intro a b c
  have he := congrArg (fun M => M b (a,c)) hVX
  simpa only [Matrix.mul_apply, X, Matrix.transpose_apply, kroneckerMap_apply, Y] using he.symm

omit [Fintype B] [DecidableEq B] [DecidableEq L₁] [DecidableEq L₂] in
/-- The boundary marginal of an isometrically embedded product of pure
vectors has the mixed-times-pure form in the manuscript. -/
theorem marginal_of_middle_factor (τ : Operator (A × B × C))
    (ψ : A × B × C → ℂ) (hψ : τ = vecMulVec ψ (star ψ))
    (L : Matrix A L₁ ℂ) (R : Matrix C L₂ ℂ) (V : Matrix B (L₁ × L₂) ℂ)
    (hvec : ∀ a b c, ψ (a,b,c) = ∑ i : L₁ × L₂, V b i * (L a i.1 * R c i.2)) :
    partialTraceLeft τ =
      (V ⊗ₖ (1 : Operator C)) *
        (partialTraceLeft (factorProjector L) ⊗ₖ
          (factorProjector R).submatrix Prod.swap Prod.swap).submatrix
          (Equiv.prodAssoc L₁ L₂ C) (Equiv.prodAssoc L₁ L₂ C) *
        (V ⊗ₖ (1 : Operator C))ᴴ := by
  let w : A × (L₁ × L₂) × C → ℂ := fun x => L x.1 x.2.1.1 * R x.2.2 x.2.1.2
  let W := V ⊗ₖ (1 : Operator C)
  have hw : ((1 : Operator A) ⊗ₖ W) *ᵥ w = ψ := by
    ext ⟨a,b,c⟩
    simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, W,
      Matrix.one_apply, Fintype.sum_prod_type, w]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_ite, mul_zero, mul_one, one_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    simpa only [Fintype.sum_prod_type] using (hvec a b c).symm
  have hstate : ((1 : Operator A) ⊗ₖ W) * vecMulVec w (star w) *
      ((1 : Operator A) ⊗ₖ W)ᴴ = τ := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.vecMul_conjTranspose, star_star, hw, hψ]
  have hm : partialTraceLeft (vecMulVec w (star w)) =
      (partialTraceLeft (factorProjector L) ⊗ₖ
        (factorProjector R).submatrix Prod.swap Prod.swap).submatrix
        (Equiv.prodAssoc L₁ L₂ C) (Equiv.prodAssoc L₁ L₂ C) := by
    ext ⟨⟨i,j⟩,c⟩ ⟨⟨i',j'⟩,c'⟩
    simp only [partialTraceLeft_apply, vecMulVec_apply, Pi.star_apply, w,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply, kroneckerMap_apply,
      factorProjector, Prod.swap_prod_mk, star_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [← hstate, partialTraceLeft_kronecker_conj_of_left_isometry
    (1 : Operator A) W (by simp), hm]

/-- Independent outer marginals in a pure state imply the actual isometric
mixed-times-pure tensor structure of the boundary marginal. -/
theorem exists_purifyingSplit_of_product (τ : QState (A × B × C))
    (hpure : LocalPurifiabilityEntropy.IsPure τ)
    (hproduct : (LocalPurifiabilityEntropy.marginalAC τ).val =
      partialTraceRight (LocalPurifiabilityEntropy.marginalAC τ).val ⊗ₖ
        partialTraceLeft (LocalPurifiabilityEntropy.marginalAC τ).val) :
    ∃ (n m : ℕ) (V : Matrix B (Fin n × Fin m) ℂ)
      (ρ : QState (Fin n)) (γ : QState (Fin m × C)),
      Vᴴ * V = 1 ∧ LocalPurifiabilityEntropy.IsPure γ ∧
        (marginalBC τ).val = LocalPurifiabilityStructure.encodedProductMap V γ ρ.val := by
  obtain ⟨ψ, hψ⟩ := hpure
  let σA := discardRightChannel.mapState τ
  let σC := discardLeftChannel.mapState (marginalBC τ)
  obtain ⟨n, L, hL, hLf⟩ := exists_minimalFactor σA
  obtain ⟨m, R, hR, hRf⟩ := exists_minimalFactor σC
  have htL : (L * Lᴴ).trace = 1 := by rw [hL]; exact σA.trace_one
  have htR : (R * Rᴴ).trace = 1 := by rw [hR]; exact σC.trace_one
  let ρ := discardLeftChannel.mapState (factorState L htL)
  let γ := relabel (Equiv.prodComm C (Fin m)) (factorState R htR)
  have hprod : (LocalPurifiabilityEntropy.marginalAC τ).val =
      partialTraceRight τ.val ⊗ₖ partialTraceLeft (partialTraceLeft τ.val) := by
    have hA := congrArg QState.val (LocalPurifiabilityEntropy.marginalAC_left τ)
    have hC := congrArg QState.val (LocalPurifiabilityEntropy.marginalAC_right τ)
    change partialTraceRight (LocalPurifiabilityEntropy.marginalAC τ).val =
      partialTraceRight τ.val at hA
    change partialTraceLeft (LocalPurifiabilityEntropy.marginalAC τ).val =
      partialTraceLeft (partialTraceLeft τ.val) at hC
    rwa [hA, hC] at hproduct
  obtain ⟨V, hV, hvec⟩ := exists_middle_isometry τ ψ hψ L R hL hR hLf hRf hprod
  refine ⟨n, m, V, ρ, γ, hV,
    (factorState_isPure R htR).relabel (Equiv.prodComm C (Fin m)), ?_⟩
  exact marginal_of_middle_factor τ.val ψ hψ L R V hvec

end ExtendibilityPaper.LocalPurifiabilityFactorization
