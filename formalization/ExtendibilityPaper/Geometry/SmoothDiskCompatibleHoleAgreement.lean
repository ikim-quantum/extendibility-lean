import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHoles
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHolesAtRadius
import ExtendibilityPaper.Geometry.SmoothDiskPatchMaximumComparison
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Exact agreement outside the compatible-hole transition

The corrected defining functions and their actual derivatives agree with
those of the common function on the nonpositive side, and with their original
patch smoothing beyond the transition width. Both closed endpoints are included.
The intermediate derivative formula is a chain rule, not a regularity claim.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry

namespace OneSidedPositivePart

theorem deriv_cutoff_zero {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 0) :
    deriv (cutoff δ) t = 0 := by
  apply IsLocalMin.deriv_eq_zero
  apply Filter.Eventually.of_forall
  intro u
  rw [cutoff_zero hδ ht]
  exact cutoff_nonneg hδ u

theorem deriv_cutoff_one {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    deriv (cutoff δ) t = 1 := by
  have hu : 1 ≤ t / δ := (le_div_iff₀ hδ).mpr (by simpa using ht)
  have hp : deriv OneSidedFlatProfile.profile (t / δ) = 0 := by
    apply IsLocalMax.deriv_eq_zero
    apply Filter.Eventually.of_forall
    intro u
    rw [OneSidedFlatProfile.profile_one hu]
    exact OneSidedFlatProfile.profile_le_one u
  rw [deriv_cutoff hδ, OneSidedFlatProfile.profile_one hu, hp]
  simp

end OneSidedPositivePart

namespace CompatiblePatchFunctions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (φ : ℝ → ℝ) (g l r : E → ℝ)
variable (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
variable (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)

include hφ hg hl hr

theorem fderiv_left (x : E) :
    fderiv ℝ (left φ g l r) x = fderiv ℝ g x -
      deriv φ (r x-l x) • (fderiv ℝ r x-fderiv ℝ l x) := by
  have hc := (hφ.differentiable (by simp)).differentiableAt.hasDerivAt.comp_hasFDerivAt x
    (((hr.differentiable (by simp)).differentiableAt.hasFDerivAt).sub
      ((hl.differentiable (by simp)).differentiableAt.hasFDerivAt))
  exact (((hg.differentiable (by simp)).differentiableAt.hasFDerivAt).sub hc).fderiv

theorem fderiv_right (x : E) :
    fderiv ℝ (right φ g l r) x = fderiv ℝ g x -
      deriv φ (l x-r x) • (fderiv ℝ l x-fderiv ℝ r x) :=
  fderiv_left φ g r l hφ hg hr hl x

theorem norm_fderiv_left_sub_common (x : E) :
    ‖fderiv ℝ (left φ g l r) x - fderiv ℝ g x‖ =
      |deriv φ (r x-l x)| * ‖fderiv ℝ r x-fderiv ℝ l x‖ := by
  rw [fderiv_left φ g l r hφ hg hl hr]
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]

theorem norm_fderiv_right_sub_common (x : E) :
    ‖fderiv ℝ (right φ g l r) x - fderiv ℝ g x‖ =
      |deriv φ (l x-r x)| * ‖fderiv ℝ l x-fderiv ℝ r x‖ :=
  norm_fderiv_left_sub_common φ g r l hφ hg hr hl x


theorem norm_fderiv_left_sub_common_le (x : E) {K : ℝ}
    (hK : |deriv φ (r x-l x)| ≤ K) :
    ‖fderiv ℝ (left φ g l r) x-fderiv ℝ g x‖ ≤
      K*‖fderiv ℝ r x-fderiv ℝ l x‖ := by
  rw [norm_fderiv_left_sub_common φ g l r hφ hg hl hr]
  exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)

theorem norm_fderiv_right_sub_common_le (x : E) {K : ℝ}
    (hK : |deriv φ (l x-r x)| ≤ K) :
    ‖fderiv ℝ (right φ g l r) x-fderiv ℝ g x‖ ≤
      K*‖fderiv ℝ l x-fderiv ℝ r x‖ :=
  norm_fderiv_left_sub_common_le φ g r l hφ hg hr hl x hK

end CompatiblePatchFunctions

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (a : ℝ) (ha : 0 < a)

theorem compatibleUpperFunction_eq_common_of_nonpos {z : Ambient d}
    (hz : smoothDistance (F.lowerPatch i) (a/4096) (by positivity) z -
      smoothDistance (F.upperPatch i) (a/4096) (by positivity) z ≤ 0) :
    F.compatibleUpperFunction i a ha z =
      F.smoothedPatchMaximum i (a/4096) (by positivity) z := by
  simp only [compatibleUpperFunction, CompatiblePatchFunctions.left,
    OneSidedPositivePart.cutoff_zero (δ := a/512) (by positivity) hz, sub_zero]

theorem compatibleLowerFunction_eq_common_of_nonpos {z : Ambient d}
    (hz : smoothDistance (F.upperPatch i) (a/4096) (by positivity) z -
      smoothDistance (F.lowerPatch i) (a/4096) (by positivity) z ≤ 0) :
    F.compatibleLowerFunction i a ha z =
      F.smoothedPatchMaximum i (a/4096) (by positivity) z := by
  simp only [compatibleLowerFunction, CompatiblePatchFunctions.right,
    OneSidedPositivePart.cutoff_zero (δ := a/512) (by positivity) hz, sub_zero]

theorem compatibleUpperFunction_eq_original_of_gap {z : Ambient d}
    (hz : a/512 ≤ smoothDistance (F.lowerPatch i) (a/4096) (by positivity) z -
      smoothDistance (F.upperPatch i) (a/4096) (by positivity) z) :
    F.compatibleUpperFunction i a ha z = smoothDistance (F.upperPatch i) (a/4096) (by positivity) z := by
  have hg := smoothed_rawMax_eq_left_of_gap (F.lowerPatch i) (F.upperPatch i)
    (a/4096) (by positivity) (x := z) (by linarith : 4*(a/4096) ≤ _)
  change F.smoothedPatchMaximum i (a/4096) (by positivity) z -
    OneSidedPositivePart.cutoff (a/512) _ = _
  rw [OneSidedPositivePart.cutoff_eq (by positivity) hz]
  change normalizedConvolution _ _ z - _ = _
  rw [hg]
  ring

theorem compatibleLowerFunction_eq_original_of_gap {z : Ambient d}
    (hz : a/512 ≤ smoothDistance (F.upperPatch i) (a/4096) (by positivity) z -
      smoothDistance (F.lowerPatch i) (a/4096) (by positivity) z) :
    F.compatibleLowerFunction i a ha z = smoothDistance (F.lowerPatch i) (a/4096) (by positivity) z := by
  have hg := smoothed_rawMax_eq_right_of_gap (F.lowerPatch i) (F.upperPatch i)
    (a/4096) (by positivity) (x := z) (by linarith : 4*(a/4096) ≤ _)
  change F.smoothedPatchMaximum i (a/4096) (by positivity) z -
    OneSidedPositivePart.cutoff (a/512) _ = _
  rw [OneSidedPositivePart.cutoff_eq (by positivity) hz]
  change normalizedConvolution _ _ z - _ = _
  rw [hg]
  ring

theorem fderiv_compatibleUpperFunction (z : Ambient d) :
    fderiv ℝ (F.compatibleUpperFunction i a ha) z =
      fderiv ℝ (F.smoothedPatchMaximum i (a/4096) (by positivity)) z -
      deriv (OneSidedPositivePart.cutoff (a/512))
        (smoothDistance (F.lowerPatch i) (a/4096) (by positivity) z -
          smoothDistance (F.upperPatch i) (a/4096) (by positivity) z) •
        (fderiv ℝ (smoothDistance (F.lowerPatch i) (a/4096) (by positivity)) z -
          fderiv ℝ (smoothDistance (F.upperPatch i) (a/4096) (by positivity)) z) :=
  CompatiblePatchFunctions.fderiv_left _ _ _ _ (OneSidedPositivePart.contDiff_cutoff _)
    (F.contDiff_smoothedPatchMaximum i _ _) (contDiff_smoothDistance _ _ _) (contDiff_smoothDistance _ _ _) z

theorem fderiv_compatibleLowerFunction (z : Ambient d) :
    fderiv ℝ (F.compatibleLowerFunction i a ha) z =
      fderiv ℝ (F.smoothedPatchMaximum i (a/4096) (by positivity)) z -
      deriv (OneSidedPositivePart.cutoff (a/512))
        (smoothDistance (F.upperPatch i) (a/4096) (by positivity) z -
          smoothDistance (F.lowerPatch i) (a/4096) (by positivity) z) •
        (fderiv ℝ (smoothDistance (F.upperPatch i) (a/4096) (by positivity)) z -
          fderiv ℝ (smoothDistance (F.lowerPatch i) (a/4096) (by positivity)) z) :=
  CompatiblePatchFunctions.fderiv_right _ _ _ _ (OneSidedPositivePart.contDiff_cutoff _)
    (F.contDiff_smoothedPatchMaximum i _ _) (contDiff_smoothDistance _ _ _) (contDiff_smoothDistance _ _ _) z

theorem fderiv_compatibleUpperFunction_eq_common_of_nonpos {z : Ambient d}
    (hz : smoothDistance (F.lowerPatch i) (a/4096) (by positivity) z -
      smoothDistance (F.upperPatch i) (a/4096) (by positivity) z ≤ 0) :
    fderiv ℝ (F.compatibleUpperFunction i a ha) z =
      fderiv ℝ (F.smoothedPatchMaximum i (a/4096) (by positivity)) z := by
  rw [F.fderiv_compatibleUpperFunction, OneSidedPositivePart.deriv_cutoff_zero (by positivity) hz]
  simp

theorem fderiv_compatibleLowerFunction_eq_common_of_nonpos {z : Ambient d}
    (hz : smoothDistance (F.upperPatch i) (a/4096) (by positivity) z -
      smoothDistance (F.lowerPatch i) (a/4096) (by positivity) z ≤ 0) :
    fderiv ℝ (F.compatibleLowerFunction i a ha) z =
      fderiv ℝ (F.smoothedPatchMaximum i (a/4096) (by positivity)) z := by
  rw [F.fderiv_compatibleLowerFunction, OneSidedPositivePart.deriv_cutoff_zero (by positivity) hz]
  simp

theorem fderiv_compatibleUpperFunction_eq_original_of_gap {z : Ambient d}
    (hz : a/512 ≤ smoothDistance (F.lowerPatch i) (a/4096) (by positivity) z -
      smoothDistance (F.upperPatch i) (a/4096) (by positivity) z) :
    fderiv ℝ (F.compatibleUpperFunction i a ha) z =
      fderiv ℝ (smoothDistance (F.upperPatch i) (a/4096) (by positivity)) z := by
  have hg := fderiv_smoothed_rawMax_eq_left_of_gap (F.lowerPatch i) (F.upperPatch i)
    (a/4096) (by positivity) (x := z) (by linarith : 4*(a/4096) < _)
  rw [F.fderiv_compatibleUpperFunction, OneSidedPositivePart.deriv_cutoff_one (by positivity) hz,
    one_smul]
  change fderiv ℝ (normalizedConvolution _ _) z - _ = _
  rw [hg, sub_sub_cancel]

theorem fderiv_compatibleLowerFunction_eq_original_of_gap {z : Ambient d}
    (hz : a/512 ≤ smoothDistance (F.upperPatch i) (a/4096) (by positivity) z -
      smoothDistance (F.lowerPatch i) (a/4096) (by positivity) z) :
    fderiv ℝ (F.compatibleLowerFunction i a ha) z =
      fderiv ℝ (smoothDistance (F.lowerPatch i) (a/4096) (by positivity)) z := by
  have hg := fderiv_smoothed_rawMax_eq_right_of_gap (F.lowerPatch i) (F.upperPatch i)
    (a/4096) (by positivity) (x := z) (by linarith : 4*(a/4096) < _)
  rw [F.fderiv_compatibleLowerFunction, OneSidedPositivePart.deriv_cutoff_one (by positivity) hz,
    one_smul]
  change fderiv ℝ (normalizedConvolution _ _) z - _ = _
  rw [hg, sub_sub_cancel]

section Radius
variable (ρ : ℝ) (hρ : 0 < ρ)

theorem compatibleUpperFunctionAtRadius_eq_common_of_nonpos {z : Ambient d}
    (hz : smoothDistance (F.lowerPatch i) ρ hρ z -
      smoothDistance (F.upperPatch i) ρ hρ z ≤ 0) :
    F.compatibleUpperFunctionAtRadius i ρ hρ z =
      F.smoothedPatchMaximum i ρ hρ z := by
  simp only [compatibleUpperFunctionAtRadius, CompatiblePatchFunctions.left,
    OneSidedPositivePart.cutoff_zero (δ := 8*ρ) (by positivity) hz, sub_zero]

theorem compatibleLowerFunctionAtRadius_eq_common_of_nonpos {z : Ambient d}
    (hz : smoothDistance (F.upperPatch i) ρ hρ z -
      smoothDistance (F.lowerPatch i) ρ hρ z ≤ 0) :
    F.compatibleLowerFunctionAtRadius i ρ hρ z =
      F.smoothedPatchMaximum i ρ hρ z := by
  simp only [compatibleLowerFunctionAtRadius, CompatiblePatchFunctions.right,
    OneSidedPositivePart.cutoff_zero (δ := 8*ρ) (by positivity) hz, sub_zero]

theorem compatibleUpperFunctionAtRadius_eq_original_of_gap {z : Ambient d}
    (hz : 8*ρ ≤ smoothDistance (F.lowerPatch i) ρ hρ z -
      smoothDistance (F.upperPatch i) ρ hρ z) :
    F.compatibleUpperFunctionAtRadius i ρ hρ z = smoothDistance (F.upperPatch i) ρ hρ z := by
  have hg := smoothed_rawMax_eq_left_of_gap (F.lowerPatch i) (F.upperPatch i)
    ρ hρ (x := z) (by linarith : 4*ρ ≤ _)
  change F.smoothedPatchMaximum i ρ hρ z -
    OneSidedPositivePart.cutoff (8*ρ) _ = _
  rw [OneSidedPositivePart.cutoff_eq (by positivity) hz]
  change normalizedConvolution _ _ z - _ = _
  rw [hg]
  ring

theorem compatibleLowerFunctionAtRadius_eq_original_of_gap {z : Ambient d}
    (hz : 8*ρ ≤ smoothDistance (F.upperPatch i) ρ hρ z -
      smoothDistance (F.lowerPatch i) ρ hρ z) :
    F.compatibleLowerFunctionAtRadius i ρ hρ z = smoothDistance (F.lowerPatch i) ρ hρ z := by
  have hg := smoothed_rawMax_eq_right_of_gap (F.lowerPatch i) (F.upperPatch i)
    ρ hρ (x := z) (by linarith : 4*ρ ≤ _)
  change F.smoothedPatchMaximum i ρ hρ z -
    OneSidedPositivePart.cutoff (8*ρ) _ = _
  rw [OneSidedPositivePart.cutoff_eq (by positivity) hz]
  change normalizedConvolution _ _ z - _ = _
  rw [hg]
  ring

theorem fderiv_compatibleUpperFunctionAtRadius (z : Ambient d) :
    fderiv ℝ (F.compatibleUpperFunctionAtRadius i ρ hρ) z =
      fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z -
      deriv (OneSidedPositivePart.cutoff (8*ρ))
        (smoothDistance (F.lowerPatch i) ρ hρ z -
          smoothDistance (F.upperPatch i) ρ hρ z) •
        (fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z -
          fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z) :=
  CompatiblePatchFunctions.fderiv_left _ _ _ _ (OneSidedPositivePart.contDiff_cutoff _)
    (F.contDiff_smoothedPatchMaximum i _ _) (contDiff_smoothDistance _ _ _) (contDiff_smoothDistance _ _ _) z

theorem fderiv_compatibleLowerFunctionAtRadius (z : Ambient d) :
    fderiv ℝ (F.compatibleLowerFunctionAtRadius i ρ hρ) z =
      fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z -
      deriv (OneSidedPositivePart.cutoff (8*ρ))
        (smoothDistance (F.upperPatch i) ρ hρ z -
          smoothDistance (F.lowerPatch i) ρ hρ z) •
        (fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z -
          fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z) :=
  CompatiblePatchFunctions.fderiv_right _ _ _ _ (OneSidedPositivePart.contDiff_cutoff _)
    (F.contDiff_smoothedPatchMaximum i _ _) (contDiff_smoothDistance _ _ _) (contDiff_smoothDistance _ _ _) z

theorem fderiv_compatibleUpperFunctionAtRadius_eq_common_of_nonpos {z : Ambient d}
    (hz : smoothDistance (F.lowerPatch i) ρ hρ z -
      smoothDistance (F.upperPatch i) ρ hρ z ≤ 0) :
    fderiv ℝ (F.compatibleUpperFunctionAtRadius i ρ hρ) z =
      fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z := by
  rw [F.fderiv_compatibleUpperFunctionAtRadius, OneSidedPositivePart.deriv_cutoff_zero (by positivity) hz]
  simp

theorem fderiv_compatibleLowerFunctionAtRadius_eq_common_of_nonpos {z : Ambient d}
    (hz : smoothDistance (F.upperPatch i) ρ hρ z -
      smoothDistance (F.lowerPatch i) ρ hρ z ≤ 0) :
    fderiv ℝ (F.compatibleLowerFunctionAtRadius i ρ hρ) z =
      fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z := by
  rw [F.fderiv_compatibleLowerFunctionAtRadius, OneSidedPositivePart.deriv_cutoff_zero (by positivity) hz]
  simp

theorem fderiv_compatibleUpperFunctionAtRadius_eq_original_of_gap {z : Ambient d}
    (hz : 8*ρ ≤ smoothDistance (F.lowerPatch i) ρ hρ z -
      smoothDistance (F.upperPatch i) ρ hρ z) :
    fderiv ℝ (F.compatibleUpperFunctionAtRadius i ρ hρ) z =
      fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z := by
  have hg := fderiv_smoothed_rawMax_eq_left_of_gap (F.lowerPatch i) (F.upperPatch i)
    ρ hρ (x := z) (by linarith : 4*ρ < _)
  rw [F.fderiv_compatibleUpperFunctionAtRadius, OneSidedPositivePart.deriv_cutoff_one (by positivity) hz,
    one_smul]
  change fderiv ℝ (normalizedConvolution _ _) z - _ = _
  rw [hg, sub_sub_cancel]

theorem fderiv_compatibleLowerFunctionAtRadius_eq_original_of_gap {z : Ambient d}
    (hz : 8*ρ ≤ smoothDistance (F.upperPatch i) ρ hρ z -
      smoothDistance (F.lowerPatch i) ρ hρ z) :
    fderiv ℝ (F.compatibleLowerFunctionAtRadius i ρ hρ) z =
      fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z := by
  have hg := fderiv_smoothed_rawMax_eq_right_of_gap (F.lowerPatch i) (F.upperPatch i)
    ρ hρ (x := z) (by linarith : 4*ρ < _)
  rw [F.fderiv_compatibleLowerFunctionAtRadius, OneSidedPositivePart.deriv_cutoff_one (by positivity) hz,
    one_smul]
  change fderiv ℝ (normalizedConvolution _ _) z - _ = _
  rw [hg, sub_sub_cancel]

end Radius

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.OneSidedPositivePart.deriv_cutoff_zero,
    ``ExtendibilityPaper.Geometry.OneSidedPositivePart.deriv_cutoff_one,
    ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.fderiv_left,
    ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.fderiv_right,
    ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.norm_fderiv_left_sub_common,
    ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.norm_fderiv_right_sub_common,
    ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.norm_fderiv_left_sub_common_le,
    ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.norm_fderiv_right_sub_common_le,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpperFunction_eq_common_of_nonpos,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLowerFunction_eq_common_of_nonpos,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpperFunction_eq_original_of_gap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLowerFunction_eq_original_of_gap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_compatibleUpperFunction,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_compatibleLowerFunction,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_compatibleUpperFunction_eq_common_of_nonpos,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_compatibleLowerFunction_eq_common_of_nonpos,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_compatibleUpperFunction_eq_original_of_gap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_compatibleLowerFunction_eq_original_of_gap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpperFunctionAtRadius_eq_common_of_nonpos,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLowerFunctionAtRadius_eq_common_of_nonpos,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpperFunctionAtRadius_eq_original_of_gap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLowerFunctionAtRadius_eq_original_of_gap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_compatibleUpperFunctionAtRadius,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_compatibleLowerFunctionAtRadius,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_compatibleUpperFunctionAtRadius_eq_common_of_nonpos,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_compatibleLowerFunctionAtRadius_eq_common_of_nonpos,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_compatibleUpperFunctionAtRadius_eq_original_of_gap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_compatibleLowerFunctionAtRadius_eq_original_of_gap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
