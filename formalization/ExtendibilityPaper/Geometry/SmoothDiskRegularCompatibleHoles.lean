import ExtendibilityPaper.Geometry.CompatibleSmoothingScale
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleTransition
import ExtendibilityPaper.Geometry.SmoothSublevelFrontier

/-!
# Compatible holes with a universal, proved regular smoothing radius

The actual cutoff derivative bound selects one relative smoothing radius
before any disk or geometric scale. The gradient is nonzero on every level
under the original tameness and equator-reach assumptions: the transition
uses the proved nested-distance estimate, and the other two pieces agree
to first order with an already regular distance smoothing.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

def regularCompatibleUpperFunction (w : ℝ) (hw : 0<w) : Ambient d → ℝ :=
  F.compatibleUpperFunctionAtRadius i (CompatibleSmoothingScale.radius w)
    (CompatibleSmoothingScale.radius_pos hw)

def regularCompatibleLowerFunction (w : ℝ) (hw : 0<w) : Ambient d → ℝ :=
  F.compatibleLowerFunctionAtRadius i (CompatibleSmoothingScale.radius w)
    (CompatibleSmoothingScale.radius_pos hw)

def regularCompatibleUpperHole (w : ℝ) (hw : 0<w) : Set (Ambient d) :=
  {z | F.regularCompatibleUpperFunction i w hw z≤w}

def regularCompatibleLowerHole (w : ℝ) (hw : 0<w) : Set (Ambient d) :=
  {z | F.regularCompatibleLowerFunction i w hw z≤w}

theorem contDiff_regularCompatibleUpperFunction (w : ℝ) (hw : 0<w) :
    ContDiff ℝ ∞ (F.regularCompatibleUpperFunction i w hw) :=
  F.contDiff_compatibleUpperFunctionAtRadius i _ _

theorem contDiff_regularCompatibleLowerFunction (w : ℝ) (hw : 0<w) :
    ContDiff ℝ ∞ (F.regularCompatibleLowerFunction i w hw) :=
  F.contDiff_compatibleLowerFunctionAtRadius i _ _

variable {R w : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (hw : 0<w) (hwR : w≤R/8)

include htame hΓ hwR in
/-- The lower gradient bound holds on the WHOLE actual upper-hole level,
with no profile, gradient, or transition assumptions left to discharge. -/
theorem half_le_norm_fderiv_regularCompatibleUpper {z : Ambient d}
    (hz : F.regularCompatibleUpperFunction i w hw z=w) :
    (1/2 : ℝ)≤‖fderiv ℝ (F.regularCompatibleUpperFunction i w hw) z‖ := by
  let ρ := CompatibleSmoothingScale.radius w
  have hρ : 0<ρ := CompatibleSmoothingScale.radius_pos hw
  obtain ⟨hρw,hbudget,hperturb⟩ := CompatibleSmoothingScale.budgets hw
  change F.compatibleUpperFunctionAtRadius i ρ hρ z=w at hz
  change (1/2 : ℝ)≤‖fderiv ℝ (F.compatibleUpperFunctionAtRadius i ρ hρ) z‖
  by_cases hn : smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z≤0
  · rw [show fderiv ℝ (F.compatibleUpperFunctionAtRadius i ρ hρ) z=
        fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z from
      F.fderiv_compatibleUpperFunctionAtRadius_eq_common_of_nonpos i ρ hρ hn]
    have he : F.smoothedPatchMaximum i ρ hρ z=w :=
      (F.compatibleUpperFunctionAtRadius_eq_common_of_nonpos i ρ hρ hn).symm.trans hz
    exact (F.smoothedPatchMaximum_level_regular i htame hw hwR hρ hρw hΓ he).1
  · by_cases hg : 8*ρ≤smoothDistance (F.lowerPatch i) ρ hρ z-smoothDistance (F.upperPatch i) ρ hρ z
    · rw [show fderiv ℝ (F.compatibleUpperFunctionAtRadius i ρ hρ) z=
          fderiv ℝ (smoothDistance (F.upperPatch i) ρ hρ) z from
        F.fderiv_compatibleUpperFunctionAtRadius_eq_original_of_gap i ρ hρ hg]
      have he : smoothDistance (F.upperPatch i) ρ hρ z=w :=
        (F.compatibleUpperFunctionAtRadius_eq_original_of_gap i ρ hρ hg).symm.trans hz
      exact (smoothDistance_level_regular (F.isCompact_upperPatch i) R
        (F.upperPatch_hasReach i htame hΓ) hw hwR ρ hρ hρw he).1
    · exact F.half_le_norm_fderiv_compatibleUpper_transition i htame hΓ hw hwR hρ hρw hz
        ⟨(lt_of_not_ge hn).le,(lt_of_not_ge hg).le⟩ CompatibleSmoothingScale.gradientTolerance_pos.le
        hbudget (CompatibleSmoothingScale.derivative_cutoff_le (by positivity) _) hperturb

include htame hΓ hwR in
/-- The symmetric lower hole has the same global regularity bound. -/
theorem half_le_norm_fderiv_regularCompatibleLower {z : Ambient d}
    (hz : F.regularCompatibleLowerFunction i w hw z=w) :
    (1/2 : ℝ)≤‖fderiv ℝ (F.regularCompatibleLowerFunction i w hw) z‖ := by
  let ρ := CompatibleSmoothingScale.radius w
  have hρ : 0<ρ := CompatibleSmoothingScale.radius_pos hw
  obtain ⟨hρw,hbudget,hperturb⟩ := CompatibleSmoothingScale.budgets hw
  change F.compatibleLowerFunctionAtRadius i ρ hρ z=w at hz
  change (1/2 : ℝ)≤‖fderiv ℝ (F.compatibleLowerFunctionAtRadius i ρ hρ) z‖
  by_cases hn : smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z≤0
  · rw [show fderiv ℝ (F.compatibleLowerFunctionAtRadius i ρ hρ) z=
        fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z from
      F.fderiv_compatibleLowerFunctionAtRadius_eq_common_of_nonpos i ρ hρ hn]
    have he : F.smoothedPatchMaximum i ρ hρ z=w :=
      (F.compatibleLowerFunctionAtRadius_eq_common_of_nonpos i ρ hρ hn).symm.trans hz
    exact (F.smoothedPatchMaximum_level_regular i htame hw hwR hρ hρw hΓ he).1
  · by_cases hg : 8*ρ≤smoothDistance (F.upperPatch i) ρ hρ z-smoothDistance (F.lowerPatch i) ρ hρ z
    · rw [show fderiv ℝ (F.compatibleLowerFunctionAtRadius i ρ hρ) z=
          fderiv ℝ (smoothDistance (F.lowerPatch i) ρ hρ) z from
        F.fderiv_compatibleLowerFunctionAtRadius_eq_original_of_gap i ρ hρ hg]
      have he : smoothDistance (F.lowerPatch i) ρ hρ z=w :=
        (F.compatibleLowerFunctionAtRadius_eq_original_of_gap i ρ hρ hg).symm.trans hz
      exact (smoothDistance_level_regular (F.isCompact_lowerPatch i) R
        (F.lowerPatch_hasReach i htame hΓ) hw hwR ρ hρ hρw he).1
    · exact F.half_le_norm_fderiv_compatibleLower_transition i htame hΓ hw hwR hρ hρw hz
        ⟨(lt_of_not_ge hn).le,(lt_of_not_ge hg).le⟩ CompatibleSmoothingScale.gradientTolerance_pos.le
        hbudget (CompatibleSmoothingScale.derivative_cutoff_le (by positivity) _) hperturb

include htame hΓ hwR in
theorem interior_regularCompatibleUpperHole :
    interior (F.regularCompatibleUpperHole i w hw)={z | F.regularCompatibleUpperFunction i w hw z<w} := by
  apply SmoothLevel.interior_closedSublevel (F.contDiff_regularCompatibleUpperFunction i w hw).continuous
  intro z hz he
  have hh := F.half_le_norm_fderiv_regularCompatibleUpper i htame hΓ hw hwR hz
  rw [he,norm_zero] at hh
  norm_num at hh

include htame hΓ hwR in
theorem frontier_regularCompatibleUpperHole :
    frontier (F.regularCompatibleUpperHole i w hw)={z | F.regularCompatibleUpperFunction i w hw z=w} := by
  apply SmoothLevel.frontier_closedSublevel (F.contDiff_regularCompatibleUpperFunction i w hw).continuous
  intro z hz he
  have hh := F.half_le_norm_fderiv_regularCompatibleUpper i htame hΓ hw hwR hz
  rw [he,norm_zero] at hh
  norm_num at hh

include htame hΓ hwR in
theorem interior_regularCompatibleLowerHole :
    interior (F.regularCompatibleLowerHole i w hw)={z | F.regularCompatibleLowerFunction i w hw z<w} := by
  apply SmoothLevel.interior_closedSublevel (F.contDiff_regularCompatibleLowerFunction i w hw).continuous
  intro z hz he
  have hh := F.half_le_norm_fderiv_regularCompatibleLower i htame hΓ hw hwR hz
  rw [he,norm_zero] at hh
  norm_num at hh

include htame hΓ hwR in
theorem frontier_regularCompatibleLowerHole :
    frontier (F.regularCompatibleLowerHole i w hw)={z | F.regularCompatibleLowerFunction i w hw z=w} := by
  apply SmoothLevel.frontier_closedSublevel (F.contDiff_regularCompatibleLowerFunction i w hw).continuous
  intro z hz he
  have hh := F.half_le_norm_fderiv_regularCompatibleLower i htame hΓ hw hwR hz
  rw [he,norm_zero] at hh
  norm_num at hh

theorem isCompact_regularCompatibleUpperHole : IsCompact (F.regularCompatibleUpperHole i w hw) :=
  F.isCompact_compatibleUpperHoleAtRadius i _ _ (CompatibleSmoothingScale.budgets hw).1

theorem isCompact_regularCompatibleLowerHole : IsCompact (F.regularCompatibleLowerHole i w hw) :=
  F.isCompact_compatibleLowerHoleAtRadius i _ _ (CompatibleSmoothingScale.budgets hw).1

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_regularCompatibleUpperFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_regularCompatibleLowerFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.half_le_norm_fderiv_regularCompatibleUpper,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.half_le_norm_fderiv_regularCompatibleLower,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interior_regularCompatibleUpperHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.frontier_regularCompatibleUpperHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interior_regularCompatibleLowerHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.frontier_regularCompatibleLowerHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_regularCompatibleUpperHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_regularCompatibleLowerHole] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
