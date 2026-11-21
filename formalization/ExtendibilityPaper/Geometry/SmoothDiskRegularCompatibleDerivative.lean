import ExtendibilityPaper.Geometry.CompatiblePatchDerivativeBounds
import ExtendibilityPaper.Geometry.SmoothDistanceGlobalDerivative
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHoles

/-!
# Global derivative control for the final compatible-hole functions

The actual cutoff and actual normalized mollifier supply fixed quantitative
constants. Their proved global estimates give one positive dimension-only
coefficient for the final corrected functions, before any disk or level is
chosen. No gradient-comparison or smoothing-output assumptions are added.
-/

noncomputable section
open Set Metric
open scoped ContDiff NNReal

namespace ExtendibilityPaper.Geometry

/-- The fixed numerator in the derivative bound before choosing a radius. -/
def compatibleMollificationDerivativeConstant (d : ℕ) : ℝ≥0 :=
  (1+2*⟨CompatibleSmoothingScale.derivativeBound,CompatibleSmoothingScale.derivativeBound_pos.le⟩)*
    mollifierSecondDerivativeConstant d+
    ⟨CompatibleSmoothingScale.derivativeBound,CompatibleSmoothingScale.derivativeBound_pos.le⟩/2

theorem compatibleMollificationDerivativeConstant_pos (d : ℕ) :
    0 < compatibleMollificationDerivativeConstant d := by
  have hC := mollifierSecondDerivativeConstant_pos d
  unfold compatibleMollificationDerivativeConstant
  positivity

/-- One positive constant, depending only on the ambient dimension and
the fixed smoothing choices, for the final compatible functions. -/
def regularCompatibleDerivativeConstant (d : ℕ) : ℝ≥0 :=
  compatibleMollificationDerivativeConstant d/
    ⟨CompatibleSmoothingScale.ratio,CompatibleSmoothingScale.ratio_pos.le⟩

theorem regularCompatibleDerivativeConstant_pos (d : ℕ) :
    0 < regularCompatibleDerivativeConstant d := by
  unfold regularCompatibleDerivativeConstant
  exact div_pos (compatibleMollificationDerivativeConstant_pos d) CompatibleSmoothingScale.ratio_pos

namespace SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The actual upper correction has a global derivative bound at every
positive radius, without geometric hypotheses on the raw disk. -/
theorem lipschitz_fderiv_compatibleUpperFunctionAtRadius (ρ : ℝ) (hρ : 0 < ρ) :
    LipschitzWith (compatibleMollificationDerivativeConstant d/⟨ρ,hρ.le⟩)
      (fderiv ℝ (F.compatibleUpperFunctionAtRadius i ρ hρ)) := by
  have hh := CompatiblePatchFunctions.lipschitz_fderiv_left
    (OneSidedPositivePart.cutoff (8*ρ)) (F.smoothedPatchMaximum i ρ hρ)
    (smoothDistance (F.upperPatch i) ρ hρ) (smoothDistance (F.lowerPatch i) ρ hρ)
    (OneSidedPositivePart.contDiff_cutoff _) (F.contDiff_smoothedPatchMaximum i ρ hρ)
    (contDiff_smoothDistance _ _ _) (contDiff_smoothDistance _ _ _)
    (K₁ := ⟨CompatibleSmoothingScale.derivativeBound,CompatibleSmoothingScale.derivativeBound_pos.le⟩)
    (lipschitz_smoothDistance _ _ _) (lipschitz_smoothDistance _ _ _)
    (F.lipschitz_fderiv_smoothedPatchMaximum_global i ρ hρ)
    (lipschitz_fderiv_smoothDistance_global _ ρ hρ)
    (lipschitz_fderiv_smoothDistance_global _ ρ hρ)
    (CompatibleSmoothingScale.derivative_cutoff_le (by positivity))
    (CompatibleSmoothingScale.lipschitz_derivative_cutoff (by positivity))
  convert hh using 1 <;> try rfl
  apply Subtype.ext
  change ((1+2*CompatibleSmoothingScale.derivativeBound)*
    (mollifierSecondDerivativeConstant d : ℝ)+CompatibleSmoothingScale.derivativeBound/2)/ρ =
    (mollifierSecondDerivativeConstant d : ℝ)/ρ+
      2*CompatibleSmoothingScale.derivativeBound*((mollifierSecondDerivativeConstant d : ℝ)/ρ)+
      4*(CompatibleSmoothingScale.derivativeBound/(8*ρ))
  ring

/-- The lower correction has exactly the same global bound. -/
theorem lipschitz_fderiv_compatibleLowerFunctionAtRadius (ρ : ℝ) (hρ : 0 < ρ) :
    LipschitzWith (compatibleMollificationDerivativeConstant d/⟨ρ,hρ.le⟩)
      (fderiv ℝ (F.compatibleLowerFunctionAtRadius i ρ hρ)) := by
  have hh := CompatiblePatchFunctions.lipschitz_fderiv_right
    (OneSidedPositivePart.cutoff (8*ρ)) (F.smoothedPatchMaximum i ρ hρ)
    (smoothDistance (F.upperPatch i) ρ hρ) (smoothDistance (F.lowerPatch i) ρ hρ)
    (OneSidedPositivePart.contDiff_cutoff _) (F.contDiff_smoothedPatchMaximum i ρ hρ)
    (contDiff_smoothDistance _ _ _) (contDiff_smoothDistance _ _ _)
    (K₁ := ⟨CompatibleSmoothingScale.derivativeBound,CompatibleSmoothingScale.derivativeBound_pos.le⟩)
    (lipschitz_smoothDistance _ _ _) (lipschitz_smoothDistance _ _ _)
    (F.lipschitz_fderiv_smoothedPatchMaximum_global i ρ hρ)
    (lipschitz_fderiv_smoothDistance_global _ ρ hρ)
    (lipschitz_fderiv_smoothDistance_global _ ρ hρ)
    (CompatibleSmoothingScale.derivative_cutoff_le (by positivity))
    (CompatibleSmoothingScale.lipschitz_derivative_cutoff (by positivity))
  convert hh using 1 <;> try rfl
  apply Subtype.ext
  change ((1+2*CompatibleSmoothingScale.derivativeBound)*
    (mollifierSecondDerivativeConstant d : ℝ)+CompatibleSmoothingScale.derivativeBound/2)/ρ =
    (mollifierSecondDerivativeConstant d : ℝ)/ρ+
      2*CompatibleSmoothingScale.derivativeBound*((mollifierSecondDerivativeConstant d : ℝ)/ρ)+
      4*(CompatibleSmoothingScale.derivativeBound/(8*ρ))
  ring

/-- The chosen universal relative smoothing radius yields a global B_d/w
bound for the actual final upper defining function. -/
theorem lipschitz_fderiv_regularCompatibleUpperFunction (w : ℝ) (hw : 0 < w) :
    LipschitzWith (regularCompatibleDerivativeConstant d/⟨w,hw.le⟩)
      (fderiv ℝ (F.regularCompatibleUpperFunction i w hw)) := by
  have hh := F.lipschitz_fderiv_compatibleUpperFunctionAtRadius i
    (CompatibleSmoothingScale.radius w) (CompatibleSmoothingScale.radius_pos hw)
  convert hh using 1 <;> try rfl
  apply Subtype.ext
  change ((compatibleMollificationDerivativeConstant d : ℝ)/CompatibleSmoothingScale.ratio)/w =
    (compatibleMollificationDerivativeConstant d : ℝ)/(CompatibleSmoothingScale.ratio*w)
  ring

theorem lipschitz_fderiv_regularCompatibleLowerFunction (w : ℝ) (hw : 0 < w) :
    LipschitzWith (regularCompatibleDerivativeConstant d/⟨w,hw.le⟩)
      (fderiv ℝ (F.regularCompatibleLowerFunction i w hw)) := by
  have hh := F.lipschitz_fderiv_compatibleLowerFunctionAtRadius i
    (CompatibleSmoothingScale.radius w) (CompatibleSmoothingScale.radius_pos hw)
  convert hh using 1 <;> try rfl
  apply Subtype.ext
  change ((compatibleMollificationDerivativeConstant d : ℝ)/CompatibleSmoothingScale.ratio)/w =
    (compatibleMollificationDerivativeConstant d : ℝ)/(CompatibleSmoothingScale.ratio*w)
  ring

/-- Pointwise second-derivative control throughout the entire ambient space. -/
theorem norm_second_fderiv_regularCompatibleUpperFunction (w : ℝ) (hw : 0 < w)
    (z : Ambient d) :
    ‖fderiv ℝ (fderiv ℝ (F.regularCompatibleUpperFunction i w hw)) z‖ ≤
      (regularCompatibleDerivativeConstant d : ℝ)/w :=
  norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (F.lipschitz_fderiv_regularCompatibleUpperFunction i w hw)

theorem norm_second_fderiv_regularCompatibleLowerFunction (w : ℝ) (hw : 0 < w)
    (z : Ambient d) :
    ‖fderiv ℝ (fderiv ℝ (F.regularCompatibleLowerFunction i w hw)) z‖ ≤
      (regularCompatibleDerivativeConstant d : ℝ)/w :=
  norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (F.lipschitz_fderiv_regularCompatibleLowerFunction i w hw)

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.compatibleMollificationDerivativeConstant_pos,
      ``ExtendibilityPaper.Geometry.regularCompatibleDerivativeConstant_pos,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lipschitz_fderiv_compatibleUpperFunctionAtRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lipschitz_fderiv_compatibleLowerFunctionAtRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lipschitz_fderiv_regularCompatibleUpperFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lipschitz_fderiv_regularCompatibleLowerFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_second_fderiv_regularCompatibleUpperFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_second_fderiv_regularCompatibleLowerFunction] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
