import ExtendibilityPaper.Quantum.SupportRecovery

/-!
# Purification tests on supported density matrices

The density-matrix formulation of manuscript Lemma `lem:supp_puri`.
Supported positive operators are normalized to states, and polarization extends
their equality to the whole complex support corner. No full-rank assumption is
used.
-/

noncomputable section
open scoped ComplexOrder Matrix
open Matrix

namespace ExtendibilityPaper

variable {A B : Type*}
variable [Fintype A] [DecidableEq A]

/-- Agreement on supported states implies agreement on supported positive operators. -/
theorem agree_on_supported_positive_of_states (σ : QState A)
    (Φ Ψ : Operator A →ₗ[ℂ] Operator B)
    (h : ∀ τ : QState A, τ.SupportedBy σ → Φ τ.val = Ψ τ.val)
    (X : Operator A) (hX : X.PosSemidef)
    (hs : σ.positive.supportProj * X = X) : Φ X = Ψ X := by
  by_cases hzero : X = 0
  · simp [hzero]
  have ht : X.trace ≠ 0 := fun hh => hzero (hX.trace_eq_zero_iff.mp hh)
  let τ : QState A := {
    val := X.trace⁻¹ • X
    positive := hX.smul (inv_nonneg_of_nonneg hX.trace_nonneg)
    trace_one := by rw [trace_smul]; exact inv_mul_cancel₀ ht }
  have hsτ : τ.SupportedBy σ := by
    change σ.positive.supportProj * (X.trace⁻¹ • X) = X.trace⁻¹ • X
    rw [Matrix.mul_smul, hs]
  have hh := congrArg (fun Y : Operator B => X.trace • Y) (h τ hsτ)
  simpa only [τ, map_smul, smul_smul, mul_inv_cancel₀ ht, one_smul] using hh

private def positiveSquare (X : Operator A) : Operator A := X * Xᴴ

private theorem matrix_polarization (X : Operator A) :
    X = (1 / 4 : ℂ) •
      ((positiveSquare (X + 1) - positiveSquare (X - 1)) +
        Complex.I • (positiveSquare (X + Complex.I • 1) -
          positiveSquare (X - Complex.I • 1))) := by
  unfold positiveSquare
  simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_one]
  simp only [Complex.star_def, Complex.conj_I]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  simp only [smul_add, smul_sub, smul_smul, mul_neg, Complex.I_mul_I]
  module

/-- Supported density matrices determine a complex linear map on the full support corner. -/
theorem agree_on_support_of_supported_states (σ : QState A)
    (Φ Ψ : Operator A →ₗ[ℂ] Operator B)
    (h : ∀ τ : QState A, τ.SupportedBy σ → Φ τ.val = Ψ τ.val)
    (X : Operator A) (hs : σ.positive.supportProj * X * σ.positive.supportProj = X) :
    Φ X = Ψ X := by
  let P := σ.positive.supportProj
  have hP : Pᴴ = P := σ.positive.supportProj_isHermitian.eq
  have hPP : P * P = P := σ.positive.isHermitian.supportProj_idem
  have hpos (Y : Operator A) : Φ (P * positiveSquare Y * P) = Ψ (P * positiveSquare Y * P) := by
    unfold positiveSquare
    apply agree_on_supported_positive_of_states σ Φ Ψ h
    · simpa only [hP] using (posSemidef_self_mul_conjTranspose Y).mul_mul_conjTranspose_same P
    · change P * (P * (Y * Yᴴ) * P) = P * (Y * Yᴴ) * P
      simp only [← Matrix.mul_assoc, hPP]
  have hcorner : Φ (P * X * P) = Ψ (P * X * P) := by
    conv_lhs => rw [matrix_polarization X]
    conv_rhs => rw [matrix_polarization X]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, map_smul, map_add, map_sub, hpos]
  simpa only [P, hs] using hcorner

/-- A purification test is equivalent to testing every density matrix in its support. -/
theorem purification_test_iff_supported_states (σ : QState A)
    (Φ Ψ : Operator A →ₗ[ℂ] Operator B) :
    idTensorMap Φ (canonicalPurification σ) = idTensorMap Ψ (canonicalPurification σ) ↔
      ∀ τ : QState A, τ.SupportedBy σ → Φ τ.val = Ψ τ.val := by
  rw [purification_test_iff_support]
  constructor
  · intro h τ hs
    apply h
    have hr := congrArg Matrix.conjTranspose hs
    have hr' : τ.val * σ.positive.supportProj = τ.val := by
      simpa only [conjTranspose_mul, σ.positive.supportProj_isHermitian.eq,
        τ.positive.isHermitian.eq] using hr
    rw [hs, hr']
  · intro h X hs
    exact agree_on_support_of_supported_states σ Φ Ψ h X hs

end ExtendibilityPaper
