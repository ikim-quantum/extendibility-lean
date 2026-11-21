import ExtendibilityPaper.Geometry.SmoothDiskCompatibleSmoothTransversality
import ExtendibilityPaper.Geometry.SmoothDistanceReferenceHeight

/-! # Actual smooth-reference graphs for the compatible holes

Both original corrected defining functions are retained verbatim. The
reference mollifier is any positive radius below the original correction
radius. Every reference normal has a unique corrected-level crossing, and
the constructed height has local ambient C∞ extensions.
-/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d:ℕ} [NeZero d] (F:SmoothDiskEmbedding d) (i:Fin d)
variable {R w:ℝ} (htame:F.IsTameBoundary R) (hΓ:HasReach (F.equator i) R)
  (hw:0<w) (hwR:w≤R/8) {η:ℝ} (hη:0<η) (hηρ:η≤CompatibleSmoothingScale.radius w)

/-- The actual defining function is within eleven correction radii of its
original patch distance everywhere. -/
theorem regularCompatibleUpper_value_error (z:Ambient d) :
    |F.regularCompatibleUpperFunction i w hw z-infDist z (F.upperPatch i)|≤
      11*CompatibleSmoothingScale.radius w := by
  have hh := F.compatibleUpperFunctionAtRadius_distance_bounds i
    (CompatibleSmoothingScale.radius w) (CompatibleSmoothingScale.radius_pos hw) z
  change infDist z (F.upperPatch i)-11*CompatibleSmoothingScale.radius w≤
      F.regularCompatibleUpperFunction i w hw z ∧
    F.regularCompatibleUpperFunction i w hw z≤ infDist z (F.upperPatch i)+11*CompatibleSmoothingScale.radius w at hh
  exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩

/-- The constructed crossing height on the actual smaller-kernel smooth level. -/
def regularCompatibleUpperSmoothHeight
    (x:{x:Ambient d|smoothDistance (F.upperPatch i) η hη x=w}) :
    Icc (-(32*CompatibleSmoothingScale.radius w)) (32*CompatibleSmoothingScale.radius w) :=
  SmoothDistanceReference.height (F.isCompact_upperPatch i) R (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le hw.le) hη hηρ
    (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz) x

theorem regularCompatibleUpperSmoothHeight_spec
    (x:{x:Ambient d|smoothDistance (F.upperPatch i) η hη x=w}) :
    F.regularCompatibleUpperFunction i w hw
      (x.val+(F.regularCompatibleUpperSmoothHeight i htame hΓ hw hwR hη hηρ x).val •
        SmoothLevel.normal (smoothDistance (F.upperPatch i) η hη) x.val)=w :=
  SmoothDistanceReference.height_spec (F.isCompact_upperPatch i) R (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le hw.le) hη hηρ
    (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz) x

theorem regularCompatibleUpperSmoothHeight_unique
    (x:{x:Ambient d|smoothDistance (F.upperPatch i) η hη x=w}) {t:ℝ}
    (ht:|t|≤32*CompatibleSmoothingScale.radius w)
    (he:F.regularCompatibleUpperFunction i w hw
      (x.val+t • SmoothLevel.normal (smoothDistance (F.upperPatch i) η hη) x.val)=w) :
    (F.regularCompatibleUpperSmoothHeight i htame hΓ hw hwR hη hηρ x).val=t :=
  SmoothDistanceReference.height_unique (F.isCompact_upperPatch i) R (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le hw.le) hη hηρ
    (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz) x (abs_le.mp ht) he

theorem abs_regularCompatibleUpperSmoothHeight_lt
    (x:{x:Ambient d|smoothDistance (F.upperPatch i) η hη x=w}) :
    |(F.regularCompatibleUpperSmoothHeight i htame hΓ hw hwR hη hηρ x).val|<w/128 :=
  SmoothDistanceReference.abs_height_lt_tube (F.isCompact_upperPatch i) R (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le hw.le) hη hηρ
    (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz) x

theorem continuous_regularCompatibleUpperSmoothHeight :
    Continuous (F.regularCompatibleUpperSmoothHeight i htame hΓ hw hwR hη hηρ) :=
  SmoothDistanceReference.continuous_height (F.isCompact_upperPatch i) R (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le hw.le) hη hηρ
    (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz)

/-- Actual implicit-function smoothness of the chosen height at every base point. -/
theorem exists_local_regularCompatibleUpperSmoothHeight
    (x:{x:Ambient d|smoothDistance (F.upperPatch i) η hη x=w}) :
    ∃ψ:Ambient d→ℝ,
      ψ x.val=(F.regularCompatibleUpperSmoothHeight i htame hΓ hw hwR hη hηρ x).val ∧
      ContDiffAt ℝ ∞ ψ x.val ∧
      ∀ᶠy in 𝓝 x.val,∀hy:smoothDistance (F.upperPatch i) η hη y=w,
        (F.regularCompatibleUpperSmoothHeight i htame hΓ hw hwR hη hηρ ⟨y,hy⟩).val=ψ y :=
  SmoothDistanceReference.exists_local_smooth_height (F.isCompact_upperPatch i) R (F.upperPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le hw.le) hη hηρ
    (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.regularCompatibleUpper_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleUpper_sub_patch_le i htame hΓ hw hwR hz) x

/-- The actual defining function is within eleven correction radii of its
original patch distance everywhere. -/
theorem regularCompatibleLower_value_error (z:Ambient d) :
    |F.regularCompatibleLowerFunction i w hw z-infDist z (F.lowerPatch i)|≤
      11*CompatibleSmoothingScale.radius w := by
  have hh := F.compatibleLowerFunctionAtRadius_distance_bounds i
    (CompatibleSmoothingScale.radius w) (CompatibleSmoothingScale.radius_pos hw) z
  change infDist z (F.lowerPatch i)-11*CompatibleSmoothingScale.radius w≤
      F.regularCompatibleLowerFunction i w hw z ∧
    F.regularCompatibleLowerFunction i w hw z≤ infDist z (F.lowerPatch i)+11*CompatibleSmoothingScale.radius w at hh
  exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩

/-- The constructed crossing height on the actual smaller-kernel smooth level. -/
def regularCompatibleLowerSmoothHeight
    (x:{x:Ambient d|smoothDistance (F.lowerPatch i) η hη x=w}) :
    Icc (-(32*CompatibleSmoothingScale.radius w)) (32*CompatibleSmoothingScale.radius w) :=
  SmoothDistanceReference.height (F.isCompact_lowerPatch i) R (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le hw.le) hη hηρ
    (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz) x

theorem regularCompatibleLowerSmoothHeight_spec
    (x:{x:Ambient d|smoothDistance (F.lowerPatch i) η hη x=w}) :
    F.regularCompatibleLowerFunction i w hw
      (x.val+(F.regularCompatibleLowerSmoothHeight i htame hΓ hw hwR hη hηρ x).val •
        SmoothLevel.normal (smoothDistance (F.lowerPatch i) η hη) x.val)=w :=
  SmoothDistanceReference.height_spec (F.isCompact_lowerPatch i) R (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le hw.le) hη hηρ
    (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz) x

theorem regularCompatibleLowerSmoothHeight_unique
    (x:{x:Ambient d|smoothDistance (F.lowerPatch i) η hη x=w}) {t:ℝ}
    (ht:|t|≤32*CompatibleSmoothingScale.radius w)
    (he:F.regularCompatibleLowerFunction i w hw
      (x.val+t • SmoothLevel.normal (smoothDistance (F.lowerPatch i) η hη) x.val)=w) :
    (F.regularCompatibleLowerSmoothHeight i htame hΓ hw hwR hη hηρ x).val=t :=
  SmoothDistanceReference.height_unique (F.isCompact_lowerPatch i) R (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le hw.le) hη hηρ
    (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz) x (abs_le.mp ht) he

theorem abs_regularCompatibleLowerSmoothHeight_lt
    (x:{x:Ambient d|smoothDistance (F.lowerPatch i) η hη x=w}) :
    |(F.regularCompatibleLowerSmoothHeight i htame hΓ hw hwR hη hηρ x).val|<w/128 :=
  SmoothDistanceReference.abs_height_lt_tube (F.isCompact_lowerPatch i) R (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le hw.le) hη hηρ
    (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz) x

theorem continuous_regularCompatibleLowerSmoothHeight :
    Continuous (F.regularCompatibleLowerSmoothHeight i htame hΓ hw hwR hη hηρ) :=
  SmoothDistanceReference.continuous_height (F.isCompact_lowerPatch i) R (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le hw.le) hη hηρ
    (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz)

/-- Actual implicit-function smoothness of the chosen height at every base point. -/
theorem exists_local_regularCompatibleLowerSmoothHeight
    (x:{x:Ambient d|smoothDistance (F.lowerPatch i) η hη x=w}) :
    ∃ψ:Ambient d→ℝ,
      ψ x.val=(F.regularCompatibleLowerSmoothHeight i htame hΓ hw hwR hη hηρ x).val ∧
      ContDiffAt ℝ ∞ ψ x.val ∧
      ∀ᶠy in 𝓝 x.val,∀hy:smoothDistance (F.lowerPatch i) η hη y=w,
        (F.regularCompatibleLowerSmoothHeight i htame hΓ hw hwR hη hηρ ⟨y,hy⟩).val=ψ y :=
  SmoothDistanceReference.exists_local_smooth_height (F.isCompact_lowerPatch i) R (F.lowerPatch_hasReach i htame hΓ) hw hwR
    (CompatibleSmoothingScale.radius_pos hw) (CompatibleSmoothingScale.radius_le hw.le) hη hηρ
    (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.regularCompatibleLower_value_error i hw)
    (fun _ hz=>F.norm_fderiv_regularCompatibleLower_sub_patch_le i htame hΓ hw hwR hz) x

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpper_value_error,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothHeight,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothHeight_spec,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperSmoothHeight_unique,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.abs_regularCompatibleUpperSmoothHeight_lt,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleUpperSmoothHeight,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_local_regularCompatibleUpperSmoothHeight,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLower_value_error,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothHeight,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothHeight_spec,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerSmoothHeight_unique,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.abs_regularCompatibleLowerSmoothHeight_lt,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleLowerSmoothHeight,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_local_regularCompatibleLowerSmoothHeight] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
