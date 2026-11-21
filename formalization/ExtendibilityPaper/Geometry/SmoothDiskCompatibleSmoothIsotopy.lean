import ExtendibilityPaper.Geometry.SmoothDiskCompatibleSmoothCrossing
import ExtendibilityPaper.Geometry.SmoothDistanceReferenceIsotopy
import ExtendibilityPaper.Geometry.SmoothDistanceReferenceSublevel

/-! # Actual ambient smooth isotopies of the original compatible-hole levels

The correction radius and the target functions are unchanged. Every positive
reference kernel below that radius gives the explicit smooth deformation.
All tube, curvature, crossing-height, and smoothness data are derived.
-/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry

/-- The originally chosen correction scale already satisfies the stricter
budget for a smooth compactly supported graph shift. -/
theorem CompatibleSmoothingScale.radius_le_smoothGraph_budget {w:ℝ} (hw:0≤w) :
    CompatibleSmoothingScale.radius w≤w/16384 := by
  have hK:=CompatibleSmoothingScale.derivativeBound_pos
  have hepos:=CompatibleSmoothingScale.gradientTolerance_pos
  have he:CompatibleSmoothingScale.gradientTolerance≤1/32 := by
    unfold CompatibleSmoothingScale.gradientTolerance
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hr:CompatibleSmoothingScale.ratio≤CompatibleSmoothingScale.gradientTolerance^2/128 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hr':CompatibleSmoothingScale.ratio≤1/16384 := by nlinarith
  unfold CompatibleSmoothingScale.radius
  nlinarith

namespace SmoothDiskEmbedding
variable {d:ℕ} [NeZero d] (F:SmoothDiskEmbedding d) (i:Fin d)
variable {R w:ℝ} (htame:F.IsTameBoundary R) (hΓ:HasReach (F.equator i) R)
  (hw:0<w) (hwR:w≤R/8) {η:ℝ} (hη:0<η) (hηρ:η≤CompatibleSmoothingScale.radius w)

/-- The actual all-time ambient smooth deformation for the upper corrected level. -/
def regularCompatibleUpperSmoothIsotopy (u:ℝ) : Ambient d ≃ₘ[ℝ] Ambient d :=
  SmoothDistanceReference.isotopy (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) R
    (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz) u

theorem contDiff_regularCompatibleUpperSmoothIsotopy :
    ContDiff ℝ ∞ (fun p:ℝ×Ambient d=>
      F.regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ p.1 p.2) :=
  SmoothDistanceReference.contDiff_isotopy (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) R
    (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz)

theorem contDiff_regularCompatibleUpperSmoothIsotopy_symm :
    ContDiff ℝ ∞ (fun p:ℝ×Ambient d=>
      (F.regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ p.1).symm p.2) :=
  SmoothDistanceReference.contDiff_isotopy_symm (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) R
    (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz)

theorem regularCompatibleUpperSmoothIsotopy_zero (z:Ambient d) :
    F.regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ 0 z=z :=
  SmoothDistanceReference.isotopy_zero (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) R
    (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz) z

theorem regularCompatibleUpperSmoothIsotopy_fixed (u:ℝ) {z:Ambient d}
    (hz:z∉cthickening (5*(w/128)/8) {x:Ambient d|smoothDistance (F.upperPatch i) η hη x=w}) :
    F.regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ u z=z :=
  SmoothDistanceReference.isotopy_fixed (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) R
    (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz) u hz

theorem regularCompatibleUpperSmoothIsotopy_one_level
    (x:{x:Ambient d|smoothDistance (F.upperPatch i) η hη x=w}) :
    F.regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ 1 x.val=
      x.val+(F.regularCompatibleUpperSmoothHeight i htame hΓ hw hwR hη hηρ x).val •
        SmoothLevel.normal (smoothDistance (F.upperPatch i) η hη) x.val :=
  SmoothDistanceReference.isotopy_one_level (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) R
    (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz) x

theorem regularCompatibleUpperSmoothIsotopy_one_mem_level
    (x:{x:Ambient d|smoothDistance (F.upperPatch i) η hη x=w}) :
    F.regularCompatibleUpperFunction i w hw
      (F.regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ 1 x.val)=w :=
  SmoothDistanceReference.isotopy_one_mem_level (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) R
    (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz) x

/-- The actual all-time ambient smooth deformation for the lower corrected level. -/
def regularCompatibleLowerSmoothIsotopy (u:ℝ) : Ambient d ≃ₘ[ℝ] Ambient d :=
  SmoothDistanceReference.isotopy (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) R
    (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz) u

theorem contDiff_regularCompatibleLowerSmoothIsotopy :
    ContDiff ℝ ∞ (fun p:ℝ×Ambient d=>
      F.regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ p.1 p.2) :=
  SmoothDistanceReference.contDiff_isotopy (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) R
    (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz)

theorem contDiff_regularCompatibleLowerSmoothIsotopy_symm :
    ContDiff ℝ ∞ (fun p:ℝ×Ambient d=>
      (F.regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ p.1).symm p.2) :=
  SmoothDistanceReference.contDiff_isotopy_symm (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) R
    (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz)

theorem regularCompatibleLowerSmoothIsotopy_zero (z:Ambient d) :
    F.regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ 0 z=z :=
  SmoothDistanceReference.isotopy_zero (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) R
    (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz) z

theorem regularCompatibleLowerSmoothIsotopy_fixed (u:ℝ) {z:Ambient d}
    (hz:z∉cthickening (5*(w/128)/8) {x:Ambient d|smoothDistance (F.lowerPatch i) η hη x=w}) :
    F.regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ u z=z :=
  SmoothDistanceReference.isotopy_fixed (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) R
    (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz) u hz

theorem regularCompatibleLowerSmoothIsotopy_one_level
    (x:{x:Ambient d|smoothDistance (F.lowerPatch i) η hη x=w}) :
    F.regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ 1 x.val=
      x.val+(F.regularCompatibleLowerSmoothHeight i htame hΓ hw hwR hη hηρ x).val •
        SmoothLevel.normal (smoothDistance (F.lowerPatch i) η hη) x.val :=
  SmoothDistanceReference.isotopy_one_level (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) R
    (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz) x

theorem regularCompatibleLowerSmoothIsotopy_one_mem_level
    (x:{x:Ambient d|smoothDistance (F.lowerPatch i) η hη x=w}) :
    F.regularCompatibleLowerFunction i w hw
      (F.regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ 1 x.val)=w :=
  SmoothDistanceReference.isotopy_one_mem_level (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) R
    (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz) x

/-- Exact image of the entire original corrected upper boundary. -/
theorem regularCompatibleUpperSmoothIsotopy_one_image_level :
    F.regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ 1 ''
      {x:Ambient d|smoothDistance (F.upperPatch i) η hη x=w}=
        {z:Ambient d|F.regularCompatibleUpperFunction i w hw z=w} :=
  SmoothDistanceReference.isotopy_one_image_level (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) R
    (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz)

/-- Exact image of the entire original corrected lower boundary. -/
theorem regularCompatibleLowerSmoothIsotopy_one_image_level :
    F.regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ 1 ''
      {x:Ambient d|smoothDistance (F.lowerPatch i) η hη x=w}=
        {z:Ambient d|F.regularCompatibleLowerFunction i w hw z=w} :=
  SmoothDistanceReference.isotopy_one_image_level (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) R
    (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz)

/-- The same actual smooth map carries the entire closed reference hole
onto the original corrected upper hole, including all boundary points. -/
theorem regularCompatibleUpperSmoothIsotopy_one_image_hole :
    F.regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ 1 ''
      {z:Ambient d|smoothDistance (F.upperPatch i) η hη z≤w}=
        F.regularCompatibleUpperHole i w hw :=
  SmoothDistanceReference.isotopy_one_image_sublevel (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) R
    (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz)

/-- The same actual map also identifies the literal strict reference hole
with the interior of the original corrected hole. -/
theorem regularCompatibleUpperSmoothIsotopy_one_image_interior :
    F.regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ 1 ''
      {z:Ambient d|smoothDistance (F.upperPatch i) η hη z<w}=
        interior (F.regularCompatibleUpperHole i w hw) := by
  rw [F.interior_regularCompatibleUpperHole i htame hΓ hw hwR]
  exact SmoothDistanceReference.isotopy_one_image_strictSublevel (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) R
    (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz)

/-- The same actual smooth map carries the entire closed reference hole
onto the original corrected lower hole, including all boundary points. -/
theorem regularCompatibleLowerSmoothIsotopy_one_image_hole :
    F.regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ 1 ''
      {z:Ambient d|smoothDistance (F.lowerPatch i) η hη z≤w}=
        F.regularCompatibleLowerHole i w hw :=
  SmoothDistanceReference.isotopy_one_image_sublevel (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) R
    (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz)

/-- The same actual map also identifies the literal strict reference hole
with the interior of the original corrected hole. -/
theorem regularCompatibleLowerSmoothIsotopy_one_image_interior :
    F.regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ 1 ''
      {z:Ambient d|smoothDistance (F.lowerPatch i) η hη z<w}=
        interior (F.regularCompatibleLowerHole i w hw) := by
  rw [F.interior_regularCompatibleLowerHole i htame hΓ hw hwR]
  exact SmoothDistanceReference.isotopy_one_image_strictSublevel (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) R
    (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz)

/-- The entire family fixes the exterior of the actual twice-width patch neighborhood. -/
theorem regularCompatibleUpperSmoothIsotopy_fixed_outside_patch (u:ℝ) {z:Ambient d}
    (hz:z∉cthickening (2*w) (F.upperPatch i)) :
    F.regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ u z=z :=
  SmoothDistanceReference.isotopy_fixed_outside_patch (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) R
    (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz) u hz

/-- The entire inverse family fixes the exterior of the actual twice-width patch neighborhood. -/
theorem regularCompatibleUpperSmoothIsotopy_symm_fixed_outside_patch (u:ℝ) {z:Ambient d}
    (hz:z∉cthickening (2*w) (F.upperPatch i)) :
    (F.regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ u).symm z=z :=
  SmoothDistanceReference.isotopy_symm_fixed_outside_patch (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) R
    (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz) u hz

/-- The entire family fixes the exterior of the actual twice-width patch neighborhood. -/
theorem regularCompatibleLowerSmoothIsotopy_fixed_outside_patch (u:ℝ) {z:Ambient d}
    (hz:z∉cthickening (2*w) (F.lowerPatch i)) :
    F.regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ u z=z :=
  SmoothDistanceReference.isotopy_fixed_outside_patch (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) R
    (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz) u hz

/-- The entire inverse family fixes the exterior of the actual twice-width patch neighborhood. -/
theorem regularCompatibleLowerSmoothIsotopy_symm_fixed_outside_patch (u:ℝ) {z:Ambient d}
    (hz:z∉cthickening (2*w) (F.lowerPatch i)) :
    (F.regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ u).symm z=z :=
  SmoothDistanceReference.isotopy_symm_fixed_outside_patch (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) R
    (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le_smoothGraph_budget hw.le)
    hη hηρ (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz) u hz

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothIsotopy_fixed_outside_patch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothIsotopy_symm_fixed_outside_patch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothIsotopy_fixed_outside_patch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothIsotopy_symm_fixed_outside_patch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothIsotopy_one_image_hole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothIsotopy_one_image_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothIsotopy_one_image_hole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothIsotopy_one_image_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothIsotopy_one_image_level,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothIsotopy_one_image_level,
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.radius_le_smoothGraph_budget,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothIsotopy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_regularCompatibleUpperSmoothIsotopy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_regularCompatibleUpperSmoothIsotopy_symm,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothIsotopy_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothIsotopy_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothIsotopy_one_level,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothIsotopy_one_mem_level,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothIsotopy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_regularCompatibleLowerSmoothIsotopy,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_regularCompatibleLowerSmoothIsotopy_symm,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothIsotopy_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothIsotopy_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothIsotopy_one_level,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothIsotopy_one_mem_level] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
