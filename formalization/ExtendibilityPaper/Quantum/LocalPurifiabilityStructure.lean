import ExtendibilityPaper.Quantum.LocalPurifiabilityBasic
import ExtendibilityPaper.Quantum.LocalPurifiabilitySupport
import QICLean.Channel.SupportCompletion

/-!
# Local repair from a pure-factor structure

Condition (2) implies condition (3) in manuscript Definition `def:loc_puri`.
The factorization is allowed inside a proper subspace of the boundary Hilbert
space. Compression is completed to a channel on its orthogonal complement.
-/

noncomputable section
open Matrix
open scoped Matrix ComplexOrder Kronecker

namespace ExtendibilityPaper.LocalPurifiabilityStructure

variable {B₁ B₂ B C : Type*}
variable [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- Adjoin the fixed `B₂C` state and include `B₁B₂` isometrically in `B`. -/
def encodedProductMap (V : Matrix B (B₁ × B₂) ℂ) (γ : QState (B₂ × C)) :
    Operator B₁ →ₗ[ℂ] Operator (B × C) :=
  (singleKrausMap (V ⊗ₖ (1 : Operator C))).comp
    ((equivReindexMap (Equiv.prodAssoc B₁ B₂ C).symm).comp
      (preparationMap γ.val))

theorem encodedProductMap_isKrausCPTP (V : Matrix B (B₁ × B₂) ℂ)
    (hV : Vᴴ * V = 1) (γ : QState (B₂ × C)) :
    IsKrausCPTP (encodedProductMap V γ) := by
  apply isKrausCPTP_comp
  · exact isKrausCPTP_comp (preparationMap_isKrausCPTP γ.val γ.positive γ.trace_one)
      (equivReindexMap_isKrausCPTP _)
  · apply singleKrausMap_isKrausCPTP
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hV, conjTranspose_one,
      Matrix.one_mul, one_kronecker_one]

omit [DecidableEq B] in
private theorem range_projection_idem (V : Matrix B (B₁ × B₂) ℂ)
    (hV : Vᴴ * V = 1) : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
  calc
    _ = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV, Matrix.mul_one]

/-- Decode the active subspace and discard `B₂`; prepare `ρ` on the complement. -/
def structureDecoder (V : Matrix B (B₁ × B₂) ℂ) (hV : Vᴴ * V = 1)
    (ρ : QState B₁) : QChannel B B₁ where
  toLinearMap := supportCompletion (partialTraceRightLM.comp (singleKrausMap Vᴴ))
    (V * Vᴴ) ρ.val
  cptp := by
    apply supportCompletion_isKrausCPTP
    · exact isKrausCP_comp (singleKrausMap_isKrausCP _)
        partialTraceRightLM_isKrausCPTP.isKrausCP
    · exact (posSemidef_self_mul_conjTranspose V).isHermitian
    · exact range_projection_idem V hV
    · intro X
      simp only [LinearMap.comp_apply, singleKrausMap_apply, conjTranspose_conjTranspose]
      change trace (partialTraceRight (Vᴴ * X * V)) = trace (V * Vᴴ * X)
      rw [trace_partialTraceRight]
      exact trace_mul_cycle Vᴴ X V
    · exact ρ.positive
    · exact ρ.trace_one

theorem structureDecoder_on_range (V : Matrix B (B₁ × B₂) ℂ)
    (hV : Vᴴ * V = 1) (ρ : QState B₁) (Y : Operator (B₁ × B₂)) :
    (structureDecoder V hV ρ).toLinearMap (V * Y * Vᴴ) = partialTraceRight Y := by
  rw [structureDecoder, supportCompletion_apply_of_supported]
  · simp only [LinearMap.comp_apply, singleKrausMap_apply, conjTranspose_conjTranspose]
    change partialTraceRight (Vᴴ * (V * Y * Vᴴ) * V) = partialTraceRight Y
    congr 1
    calc
      _ = (Vᴴ * V) * Y * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  · exact (posSemidef_self_mul_conjTranspose V).isHermitian
  · exact range_projection_idem V hV
  · calc
      _ = V * (Vᴴ * V) * Y * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one, Matrix.mul_one]

omit [DecidableEq B] in
theorem encodedProductMap_marginal (V : Matrix B (B₁ × B₂) ℂ)
    (γ : QState (B₂ × C)) (X : Operator B₁) :
    partialTraceRight (encodedProductMap V γ X) =
      V * (X ⊗ₖ partialTraceRight γ.val) * Vᴴ := by
  unfold encodedProductMap
  simp only [LinearMap.comp_apply, singleKrausMap_apply]
  rw [partialTraceRight_kronecker_conj_of_right_isometry V 1 (by simp)]
  congr 2
  ext ⟨i, b⟩ ⟨j, b'⟩
  simp [equivReindexMap, preparationMap, Matrix.coe_reindexLinearEquiv,
    Matrix.reindex_apply, partialTraceRight_apply, kroneckerMap_apply,
    ← Finset.mul_sum]

/-- The explicit repair channel for an isometrically included product. -/
def structureRecovery (V : Matrix B (B₁ × B₂) ℂ) (hV : Vᴴ * V = 1)
    (ρ : QState B₁) (γ : QState (B₂ × C)) : QChannel B (B × C) :=
  (QChannel.mk (encodedProductMap V γ) (encodedProductMap_isKrausCPTP V hV γ)).comp
    (structureDecoder V hV ρ)

/-- The same channel repairs every operator encoded with the fixed ancillary state. -/
theorem structureRecovery_on_encoded (V : Matrix B (B₁ × B₂) ℂ)
    (hV : Vᴴ * V = 1) (ρ : QState B₁) (γ : QState (B₂ × C))
    (X : Operator B₁) :
    (structureRecovery V hV ρ γ).toLinearMap
      (partialTraceRight (encodedProductMap V γ X)) = encodedProductMap V γ X := by
  change encodedProductMap V γ ((structureDecoder V hV ρ).toLinearMap _) = _
  rw [encodedProductMap_marginal, structureDecoder_on_range,
    partialTraceRight_kronecker, trace_partialTraceRight, γ.trace_one, one_smul]

private def pureProductEmbedding (v : B₂ × C → ℂ) :
    Matrix ((B₁ × B₂) × C) B₁ ℂ :=
  fun p i => if p.1.1 = i then v (p.1.2, p.2) else 0

omit [Fintype B₂] [DecidableEq B₂] [Fintype C] [DecidableEq C] in
private theorem pureProductEmbedding_sandwich (v : B₂ × C → ℂ)
    (X : Operator B₁) :
    pureProductEmbedding (B₁ := B₁) v * X * (pureProductEmbedding (B₁ := B₁) v)ᴴ =
      equivReindexMap (Equiv.prodAssoc B₁ B₂ C).symm
        (X ⊗ₖ vecMulVec v (star v)) := by
  ext ⟨⟨i, b⟩, c⟩ ⟨⟨j, b'⟩, c'⟩
  simp [pureProductEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
    equivReindexMap, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply,
    vecMulVec_apply, Matrix.kroneckerMap_apply, apply_ite, mul_assoc, mul_comm]

omit [DecidableEq B] in
private theorem encodedProductMap_pure (V : Matrix B (B₁ × B₂) ℂ)
    (γ : QState (B₂ × C)) (v : B₂ × C → ℂ)
    (hγ : γ.val = vecMulVec v (star v)) (X : Operator B₁) :
    encodedProductMap V γ X =
      ((V ⊗ₖ (1 : Operator C)) * pureProductEmbedding (B₁ := B₁) v) * X *
        ((V ⊗ₖ (1 : Operator C)) * pureProductEmbedding (B₁ := B₁) v)ᴴ := by
  unfold encodedProductMap
  change (V ⊗ₖ (1 : Operator C)) *
    equivReindexMap (Equiv.prodAssoc B₁ B₂ C).symm (X ⊗ₖ γ.val) *
      (V ⊗ₖ (1 : Operator C))ᴴ = _
  rw [hγ, ← pureProductEmbedding_sandwich]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem purification_test_of_factored
    {D E F : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (σ : QState D) (ρ : Operator E) (W : Matrix D E ℂ)
    (hσ : σ.val = W * ρ * Wᴴ) (Φ Ψ : Operator D →ₗ[ℂ] Operator F)
    (h : ∀ X : Operator E, Φ (W * X * Wᴴ) = Ψ (W * X * Wᴴ)) :
    idTensorMap Φ (canonicalPurification σ) =
      idTensorMap Ψ (canonicalPurification σ) := by
  apply (purification_test_iff_support σ Φ Ψ).mpr
  intro X hX
  obtain ⟨Z, hZ⟩ := σ.positive.exists_supportProj_eq_mul
  have hZ' : σ.positive.supportProj = Zᴴ * σ.val := by
    simpa only [Matrix.conjTranspose_mul, σ.positive.supportProj_isHermitian.eq,
      σ.positive.isHermitian.eq] using congrArg Matrix.conjTranspose hZ
  have heq : X = W * (ρ * Wᴴ * Z * X * Zᴴ * W * ρ) * Wᴴ := by
    calc
      X = σ.positive.supportProj * X * σ.positive.supportProj := hX.symm
      _ = (σ.val * Z) * X * (Zᴴ * σ.val) := by rw [← hZ, ← hZ']
      _ = _ := by rw [hσ]; simp only [Matrix.mul_assoc]
  rw [heq]
  exact h _

/-- The manuscript's pure-factor structure, including any unused boundary
subspace, supplies a channel that repairs the canonical purification. -/
theorem locallyPurifiable_of_isometric_structure
    (V : Matrix B (B₁ × B₂) ℂ) (hV : Vᴴ * V = 1)
    (ρ : QState B₁) (γ : QState (B₂ × C))
    (hγ : ∃ v : B₂ × C → ℂ, γ.val = vecMulVec v (star v))
    (σ : QState (B × C)) (hσ : σ.val = encodedProductMap V γ ρ.val) :
    LocallyPurifiable σ := by
  obtain ⟨v, hv⟩ := hγ
  refine ⟨structureRecovery V hV ρ γ, ?_⟩
  apply purification_test_of_factored σ ρ.val
    ((V ⊗ₖ (1 : Operator C)) * pureProductEmbedding (B₁ := B₁) v)
  · exact hσ.trans (encodedProductMap_pure V γ v hv ρ.val)
  · intro X
    change (structureRecovery V hV ρ γ).toLinearMap
      (partialTraceRight _) = _
    rw [← encodedProductMap_pure V γ v hv]
    exact structureRecovery_on_encoded V hV ρ γ X

end ExtendibilityPaper.LocalPurifiabilityStructure
