import ExtendibilityPaper.Geometry.ConvolutionSecondDerivativeBound
import ExtendibilityPaper.Geometry.SmoothDiskEquatorSmoothingLevel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Global derivative control for the actual distance mollifier

The concrete radius-ρ bump already used by smoothDistance is exactly the
dilation of the fixed unit bump. Its Haar normalization has the corresponding
Jacobian factor. Thus the global convolution derivative estimate applies to
the unchanged smoothing functions, with one constant chosen before the set
and radius.
-/

noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution NNReal ContDiff

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
/-- The actual bump, before normalization, is the exact unit-bump dilation. -/
theorem distanceMollifier_apply_scaled (ρ : ℝ) (hρ : 0 < ρ) (x : E) :
    (distanceMollifier ρ hρ : ContDiffBump (0 : E)) x =
      convolutionUnitBump E (ρ⁻¹ • x) := by
  rw [ContDiffBump.apply,ContDiffBump.apply]
  simp only [distanceMollifier,convolutionUnitBump,sub_zero,smul_smul]
  rw [show ρ/(ρ/2) = 1/(1/2) by field_simp]
  rw [show (ρ/2)⁻¹ = (1/2 : ℝ)⁻¹*ρ⁻¹ by ring]

/-- The unnormalized integral scales by the actual ambient Jacobian. -/
theorem integral_distanceMollifier (ρ : ℝ) (hρ : 0 < ρ) :
    (∫ x : E,(distanceMollifier ρ hρ : ContDiffBump (0 : E)) x) =
      ρ ^ Module.finrank ℝ E * ∫ x : E,convolutionUnitBump E x := by
  simp_rw [distanceMollifier_apply_scaled]
  exact integral_comp_inv_smul_of_nonneg volume (convolutionUnitBump E) hρ.le

/-- Haar normalization gives the exact inverse-Jacobian factor. -/
theorem distanceMollifier_normed_scaled (ρ : ℝ) (hρ : 0 < ρ) (x : E) :
    (distanceMollifier ρ hρ : ContDiffBump (0 : E)).normed volume x =
      (ρ ^ Module.finrank ℝ E)⁻¹ * (convolutionUnitBump E).normed volume (ρ⁻¹ • x) := by
  rw [ContDiffBump.normed_def,ContDiffBump.normed_def,
    distanceMollifier_apply_scaled,integral_distanceMollifier]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact equality with the existing scaled-convolution construction for
arbitrary input functions, not merely an asymptotic kernel comparison. -/
theorem normalizedConvolution_distanceMollifier_eq_scaled (ρ : ℝ) (hρ : 0 < ρ)
    (f : E → V) :
    normalizedConvolution (distanceMollifier ρ hρ) f =
      scaledNormalizedConvolution (convolutionUnitBump E) ρ f := by
  funext x
  rw [scaledNormalizedConvolution_integral _ hρ]
  simp only [normalizedConvolution,convolution_def,lsmul_apply,
    distanceMollifier_normed_scaled,mul_smul]
  rw [integral_smul]
  have hscale := integral_comp_inv_smul_of_nonneg volume
    (fun t : E => (convolutionUnitBump E).normed volume t • f (x-ρ • t)) hρ.le
  simp only [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul] at hscale
  rw [hscale,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'),one_smul]

/-- The same concrete radius-dependent bump has a globally Lipschitz
derivative with the fixed unit-kernel coefficient divided by its radius. -/
theorem fderiv_distanceMollifier_convolution_lipschitz (ρ : ℝ) (hρ : 0 < ρ)
    {f : E → V} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith (K*kernelDerivativeMass (convolutionUnitBump E)/⟨ρ,hρ.le⟩)
      (fderiv ℝ (normalizedConvolution (distanceMollifier ρ hρ) f)) := by
  rw [normalizedConvolution_distanceMollifier_eq_scaled]
  exact fderiv_scaledNormalizedConvolution_lipschitz _ hρ hf

/-- The already defined smoothDistance is literally dimensionMollification
of raw distance, with the same concrete unit bump. -/
theorem smoothDistance_eq_dimensionMollification {d : ℕ} (S : Set (Ambient d))
    (ρ : ℝ) (hρ : 0 < ρ) :
    smoothDistance S ρ hρ = dimensionMollification d ρ (fun z => infDist z S) :=
  normalizedConvolution_distanceMollifier_eq_scaled ρ hρ _

/-- Global derivative control for actual smoothDistance. The coefficient
depends only on d, with no reach or compactness hypothesis on S. -/
theorem lipschitz_fderiv_smoothDistance_global {d : ℕ} (S : Set (Ambient d))
    (ρ : ℝ) (hρ : 0 < ρ) :
    LipschitzWith (mollifierSecondDerivativeConstant d/⟨ρ,hρ.le⟩)
      (fderiv ℝ (smoothDistance S ρ hρ)) := by
  obtain ⟨_,_,_,hD,_⟩ := dimensionMollification_spec d hρ (lipschitz_infDist_pt S)
  rw [smoothDistance_eq_dimensionMollification]
  simpa only [one_mul] using hD

/-- The global second-derivative bound for the same actual distance smoothing. -/
theorem norm_second_fderiv_smoothDistance_global {d : ℕ} (S : Set (Ambient d))
    (ρ : ℝ) (hρ : 0 < ρ) (z : Ambient d) :
    ‖fderiv ℝ (fderiv ℝ (smoothDistance S ρ hρ)) z‖ ≤
      (mollifierSecondDerivativeConstant d : ℝ)/ρ :=
  norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (lipschitz_fderiv_smoothDistance_global S ρ hρ)

/-- The same dimension-only estimate applies to the actual convolution
of a raw distance maximum, regardless of whether its underlying level is regular. -/
theorem lipschitz_fderiv_smoothedRawMax_global {d : ℕ} (S T : Set (Ambient d))
    (ρ : ℝ) (hρ : 0 < ρ) :
    LipschitzWith (mollifierSecondDerivativeConstant d/⟨ρ,hρ.le⟩)
      (fderiv ℝ (normalizedConvolution (distanceMollifier ρ hρ)
        (fun z => max (infDist z S) (infDist z T)))) := by
  have hmax : LipschitzWith 1 (fun z => max (infDist z S) (infDist z T)) := by
    simpa only [max_self] using (lipschitz_infDist_pt S).max (lipschitz_infDist_pt T)
  obtain ⟨_,_,_,hD,_⟩ := dimensionMollification_spec d hρ hmax
  rw [normalizedConvolution_distanceMollifier_eq_scaled]
  simpa only [one_mul,dimensionMollification] using hD

namespace SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- Global derivative control for the original concrete common function,
with no change to its definition and no geometric hypotheses. -/
theorem lipschitz_fderiv_smoothedPatchMaximum_global (ρ : ℝ) (hρ : 0 < ρ) :
    LipschitzWith (mollifierSecondDerivativeConstant d/⟨ρ,hρ.le⟩)
      (fderiv ℝ (F.smoothedPatchMaximum i ρ hρ)) :=
  lipschitz_fderiv_smoothedRawMax_global (F.lowerPatch i) (F.upperPatch i) ρ hρ

theorem norm_second_fderiv_smoothedPatchMaximum_global (ρ : ℝ) (hρ : 0 < ρ)
    (z : Ambient d) :
    ‖fderiv ℝ (fderiv ℝ (F.smoothedPatchMaximum i ρ hρ)) z‖ ≤
      (mollifierSecondDerivativeConstant d : ℝ)/ρ :=
  norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (F.lipschitz_fderiv_smoothedPatchMaximum_global i ρ hρ)

end SmoothDiskEmbedding

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.distanceMollifier_apply_scaled,
      ``ExtendibilityPaper.Geometry.integral_distanceMollifier,
      ``ExtendibilityPaper.Geometry.distanceMollifier_normed_scaled,
      ``ExtendibilityPaper.Geometry.normalizedConvolution_distanceMollifier_eq_scaled,
      ``ExtendibilityPaper.Geometry.fderiv_distanceMollifier_convolution_lipschitz,
      ``ExtendibilityPaper.Geometry.smoothDistance_eq_dimensionMollification,
      ``ExtendibilityPaper.Geometry.lipschitz_fderiv_smoothDistance_global,
      ``ExtendibilityPaper.Geometry.norm_second_fderiv_smoothDistance_global,
      ``ExtendibilityPaper.Geometry.lipschitz_fderiv_smoothedRawMax_global,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lipschitz_fderiv_smoothedPatchMaximum_global,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_second_fderiv_smoothedPatchMaximum_global] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
