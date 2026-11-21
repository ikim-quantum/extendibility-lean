import ExtendibilityPaper.Quantum.SupportRecovery
import ExtendibilityPaper.Quantum.Marginals

/-!
# Local purifiability: repair and decoupling conditions

These are the concrete finite-dimensional conditions in manuscript
`def:loc_puri`, `prop:supp`, and `cor:supp_puri`. The repair channel is tested
on the canonical purification, so it must preserve all reference correlations.
-/

noncomputable section

open Matrix
open scoped ComplexOrder Kronecker

namespace ExtendibilityPaper

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- Condition (3): erasing `C` can be repaired from `B` while preserving the
purifying system. -/
def LocallyPurifiable (σ : QState (B × C)) : Prop :=
  LocallyRecoverable σ (QChannel.traceRight B C) QChannel.id

/-- The fixed `C` marginal of the reference state. -/
def purifiabilityMarginal (σ : QState (B × C)) : QState C :=
  (QChannel.traceLeft B C).mapState σ

/-- Condition (1): the purifying system and `C` are in a product state. -/
def PurificationDecoupled (σ : QState (B × C)) : Prop :=
  idTensorMap (QChannel.traceLeft B C).toLinearMap (canonicalPurification σ) =
    partialTraceRight (canonicalPurification σ) ⊗ₖ (purifiabilityMarginal σ).val

/-- Condition (4): one channel repairs every state in the reference support. -/
def SupportedRepair (σ : QState (B × C)) : Prop :=
  ∃ R : QChannel B (B × C), ∀ τ : QState (B × C), τ.SupportedBy σ →
    R.mapState ((QChannel.traceRight B C).mapState τ) = τ

/-- Condition (5): every state in the reference support has the same `C` marginal. -/
def FixedSupportedMarginal (σ : QState (B × C)) : Prop :=
  ∀ τ : QState (B × C), τ.SupportedBy σ →
    purifiabilityMarginal τ = purifiabilityMarginal σ

/-- The linear replacement map, including its action on unnormalized operators. -/
def replacementMap (ω : QState C) : Operator A →ₗ[ℂ] Operator C :=
  (Matrix.traceLinearMap A ℂ ℂ).smulRight ω.val

omit [DecidableEq A] in
@[simp] theorem replacementMap_apply (ω : QState C) (X : Operator A) :
    replacementMap ω X = X.trace • ω.val := rfl

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
/-- Applying replacement to one factor leaves a product with its complement. -/
theorem idTensor_replacementMap (ω : QState C) (X : Operator (A × B)) :
    idTensorMap (replacementMap (A := B) ω) X = partialTraceRight X ⊗ₖ ω.val := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  simp only [idTensorMap_apply, replacementMap_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.kroneckerMap_apply, partialTraceRight_apply,
    Matrix.trace, Matrix.diag, bipartiteBlock_apply]

theorem purificationDecoupled_iff_test (σ : QState (B × C)) :
    PurificationDecoupled σ ↔
      idTensorMap (QChannel.traceLeft B C).toLinearMap (canonicalPurification σ) =
        idTensorMap (replacementMap (purifiabilityMarginal σ))
          (canonicalPurification σ) := by
  rw [idTensor_replacementMap]
  rfl

/-- A purifying-system product condition propagates to every positive extension
of the same reference state. No purity is required of the extension. -/
theorem PurificationDecoupled.on_extension {σ : QState (B × C)}
    (h : PurificationDecoupled σ) (ρ : QState (A × (B × C)))
    (hmarg : partialTraceLeft ρ.val = σ.val) :
    idTensorMap (QChannel.traceLeft B C).toLinearMap ρ.val =
      partialTraceRight ρ.val ⊗ₖ (purifiabilityMarginal σ).val := by
  have hh := purification_test_on_extension σ
    (QChannel.traceLeft B C).toLinearMap (replacementMap (purifiabilityMarginal σ))
    ((purificationDecoupled_iff_test σ).mp h) ρ.val ρ.positive hmarg
  rwa [idTensor_replacementMap] at hh

/-- Local repair is inherited by every supported reference state. -/
theorem LocallyPurifiable.of_supported {σ τ : QState (B × C)}
    (h : LocallyPurifiable σ) (hs : τ.SupportedBy σ) : LocallyPurifiable τ :=
  LocallyRecoverable.of_supported h hs

end ExtendibilityPaper
