import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleDerivative
import ExtendibilityPaper.Geometry.SmoothRegularLevelCurvature

/-!
# The common regular function at the final compatible smoothing scale

The literal maximum of the two final hole functions is the same concrete
smoothed patch maximum. Its regular compact level has quantitative reach,
actual injective normal offsets and a curvature estimate at a dimension-only
fraction of the level scale.
-/

noncomputable section
open Set Metric
open scoped ContDiff NNReal

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The common defining function at an arbitrary positive level scale. -/
def regularCompatibleCommonFunction (w : ℝ) (hw : 0 < w) : Ambient d → ℝ :=
  F.smoothedPatchMaximum i (CompatibleSmoothingScale.radius w)
    (CompatibleSmoothingScale.radius_pos hw)

theorem contDiff_regularCompatibleCommonFunction (w : ℝ) (hw : 0 < w) :
    ContDiff ℝ ∞ (F.regularCompatibleCommonFunction i w hw) :=
  F.contDiff_smoothedPatchMaximum i _ _

/-- An exact equality of the actual functions, everywhere in ambient space. -/
theorem max_regularCompatibleFunctions (w : ℝ) (hw : 0 < w) (z : Ambient d) :
    max (F.regularCompatibleUpperFunction i w hw z) (F.regularCompatibleLowerFunction i w hw z) =
      F.regularCompatibleCommonFunction i w hw z :=
  F.max_compatibleFunctionsAtRadius i _ _ z

theorem regularCompatibleHoles_inter_common (w : ℝ) (hw : 0 < w) :
    F.regularCompatibleUpperHole i w hw ∩ F.regularCompatibleLowerHole i w hw =
      {z | F.regularCompatibleCommonFunction i w hw z ≤ w} :=
  F.compatible_holesAtRadius_inter i _ _ _

/-- The common level is a closed subset of the actual compact intersection. -/
theorem isCompact_regularCompatibleCommonLevel (w : ℝ) (hw : 0 < w) :
    IsCompact {z | F.regularCompatibleCommonFunction i w hw z = w} := by
  apply ((F.isCompact_regularCompatibleUpperHole i hw).inter
    (F.isCompact_regularCompatibleLowerHole i hw)).of_isClosed_subset
      (isClosed_eq (F.contDiff_regularCompatibleCommonFunction i w hw).continuous continuous_const)
  intro z hz
  rw [F.regularCompatibleHoles_inter_common i w hw]
  exact hz.le

/-- The common derivative obeys the same B_d/w bound used for the two
individual corrections, so all three levels share one geometric scale. -/
theorem lipschitz_fderiv_regularCompatibleCommonFunction (w : ℝ) (hw : 0 < w) :
    LipschitzWith (regularCompatibleDerivativeConstant d/⟨w,hw.le⟩)
      (fderiv ℝ (F.regularCompatibleCommonFunction i w hw)) := by
  have hCA : mollifierSecondDerivativeConstant d ≤ compatibleMollificationDerivativeConstant d := by
    change (mollifierSecondDerivativeConstant d : ℝ) ≤
      (1+2*CompatibleSmoothingScale.derivativeBound)*(mollifierSecondDerivativeConstant d : ℝ)+
      CompatibleSmoothingScale.derivativeBound/2
    have hK := CompatibleSmoothingScale.derivativeBound_pos
    have hC := (mollifierSecondDerivativeConstant d).coe_nonneg
    nlinarith
  have hh := (F.lipschitz_fderiv_smoothedPatchMaximum_global i
    (CompatibleSmoothingScale.radius w) (CompatibleSmoothingScale.radius_pos hw)).weaken
      (div_le_div_of_nonneg_right hCA (show (0 : ℝ≥0) ≤
        ⟨CompatibleSmoothingScale.radius w,(CompatibleSmoothingScale.radius_pos hw).le⟩ from zero_le))
  convert hh using 1 <;> try rfl
  apply Subtype.ext
  change ((compatibleMollificationDerivativeConstant d : ℝ)/CompatibleSmoothingScale.ratio)/w =
    (compatibleMollificationDerivativeConstant d : ℝ)/(CompatibleSmoothingScale.ratio*w)
  ring

variable {R w : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (hw : 0 < w) (hwR : w ≤ R/8)

include htame hΓ hwR in
theorem half_le_norm_fderiv_regularCompatibleCommon {z : Ambient d}
    (hz : F.regularCompatibleCommonFunction i w hw z = w) :
    (1/2 : ℝ) ≤ ‖fderiv ℝ (F.regularCompatibleCommonFunction i w hw) z‖ :=
  (F.smoothedPatchMaximum_level_regular i htame hw hwR _
    (CompatibleSmoothingScale.budgets hw).1 hΓ hz).1

include htame hΓ hwR in
/-- Actual reach of the whole literal common level. -/
theorem regularCompatibleCommon_hasReach :
    HasReach {z | F.regularCompatibleCommonFunction i w hw z = w}
      (w/(4*(regularCompatibleDerivativeConstant d : ℝ))) := by
  have hB : 0 < (regularCompatibleDerivativeConstant d : ℝ) := regularCompatibleDerivativeConstant_pos d
  have hh := SmoothLevel.hasReach_regularLevel (F.contDiff_regularCompatibleCommonFunction i w hw)
    (F.lipschitz_fderiv_regularCompatibleCommonFunction i w hw) (by norm_num : (0:ℝ)<1/2)
    (show 0 < (regularCompatibleDerivativeConstant d : ℝ)/w from div_pos hB hw)
    (F.isCompact_regularCompatibleCommonLevel i w hw)
    (fun _ hz => F.half_le_norm_fderiv_regularCompatibleCommon i htame hΓ hw hwR hz)
  convert hh using 1
  change w/(4*(regularCompatibleDerivativeConstant d : ℝ)) =
    (1/2 : ℝ)/(2*((regularCompatibleDerivativeConstant d : ℝ)/w))
  field_simp
  ring

include htame hΓ hwR in
/-- The actual normalized-gradient offset is injective on a uniform strip. -/
theorem regularCompatibleCommon_normalOffset_injOn :
    InjOn (fun p : Ambient d × ℝ => p.1+p.2 • SmoothLevel.normal
      (F.regularCompatibleCommonFunction i w hw) p.1)
      ({z | F.regularCompatibleCommonFunction i w hw z = w} ×ˢ
        Ioo (-(w/(8*(regularCompatibleDerivativeConstant d : ℝ))))
          (w/(8*(regularCompatibleDerivativeConstant d : ℝ)))) := by
  have hB : 0 < (regularCompatibleDerivativeConstant d : ℝ) := regularCompatibleDerivativeConstant_pos d
  have hh := SmoothLevel.regularLevel_normalOffset_injOn
    ((F.contDiff_regularCompatibleCommonFunction i w hw).differentiable (by simp))
    (F.lipschitz_fderiv_regularCompatibleCommonFunction i w hw) (by norm_num : (0:ℝ)<1/2)
    (show 0 < (regularCompatibleDerivativeConstant d : ℝ)/w from div_pos hB hw)
    (fun _ hz => F.half_le_norm_fderiv_regularCompatibleCommon i htame hΓ hw hwR hz)
  have he : (1/2 : ℝ)/(4*((regularCompatibleDerivativeConstant d/⟨w,hw.le⟩ : ℝ≥0) : ℝ)) =
      w/(8*(regularCompatibleDerivativeConstant d : ℝ)) := by
    change (1/2 : ℝ)/(4*((regularCompatibleDerivativeConstant d : ℝ)/w)) = _
    field_simp
    ring
  simpa only [he] using hh

include htame hΓ hwR in
/-- The signed offset height is the true distance from the whole common level. -/
theorem regularCompatibleCommon_normalOffset_infDist {z : Ambient d}
    (hz : F.regularCompatibleCommonFunction i w hw z = w) (t : ℝ)
    (ht : |t| < w/(8*(regularCompatibleDerivativeConstant d : ℝ))) :
    infDist (z+t • SmoothLevel.normal (F.regularCompatibleCommonFunction i w hw) z)
      {x | F.regularCompatibleCommonFunction i w hw x = w} = |t| := by
  have hB : 0 < (regularCompatibleDerivativeConstant d : ℝ) := regularCompatibleDerivativeConstant_pos d
  have he : (1/2 : ℝ)/(4*((regularCompatibleDerivativeConstant d : ℝ)/w)) =
      w/(8*(regularCompatibleDerivativeConstant d : ℝ)) := by field_simp; ring
  apply SmoothLevel.regularLevel_normalOffset_infDist
    (F.contDiff_regularCompatibleCommonFunction i w hw)
    (F.lipschitz_fderiv_regularCompatibleCommonFunction i w hw) (by norm_num : (0:ℝ)<1/2)
    (show 0 < (regularCompatibleDerivativeConstant d : ℝ)/w from div_pos hB hw)
    (F.isCompact_regularCompatibleCommonLevel i w hw)
    (fun _ hx => F.half_le_norm_fderiv_regularCompatibleCommon i htame hΓ hw hwR hx) hz t
  change |t| < (1/2 : ℝ)/(4*((regularCompatibleDerivativeConstant d : ℝ)/w))
  rwa [he]

include htame hΓ hwR in
theorem norm_fderiv_regularCompatibleCommon_normal_le {z : Ambient d}
    (hz : F.regularCompatibleCommonFunction i w hw z = w) :
    ‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleCommonFunction i w hw)) z‖ ≤
      8*(regularCompatibleDerivativeConstant d : ℝ)/w := by
  have hh := SmoothLevel.norm_fderiv_normal_le_of_lipschitz_fderiv
    (F.lipschitz_fderiv_regularCompatibleCommonFunction i w hw) (by norm_num : (0:ℝ)<1/2)
    (F.half_le_norm_fderiv_regularCompatibleCommon i htame hΓ hw hwR hz)
  convert hh using 1
  change 8*(regularCompatibleDerivativeConstant d : ℝ)/w =
    4*((regularCompatibleDerivativeConstant d : ℝ)/w)/(1/2)
  ring

include htame hΓ hwR in
/-- The same uniform normal strip scale satisfies the actual curvature inequality. -/
theorem regularCompatibleCommon_curvature_bound {z : Ambient d}
    (hz : F.regularCompatibleCommonFunction i w hw z = w) :
    (w/(8*(regularCompatibleDerivativeConstant d : ℝ))) *
      ‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleCommonFunction i w hw)) z‖ ≤ 1 := by
  have hB : 0 < (regularCompatibleDerivativeConstant d : ℝ) := regularCompatibleDerivativeConstant_pos d
  have hh := mul_le_mul_of_nonneg_left
    (F.norm_fderiv_regularCompatibleCommon_normal_le i htame hΓ hw hwR hz)
    (show 0 ≤ w/(8*(regularCompatibleDerivativeConstant d : ℝ)) by positivity)
  calc
    _ ≤ (w/(8*(regularCompatibleDerivativeConstant d : ℝ)))*
      (8*(regularCompatibleDerivativeConstant d : ℝ)/w) := hh
    _ = 1 := by field_simp

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_regularCompatibleCommonFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.max_regularCompatibleFunctions,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHoles_inter_common,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_regularCompatibleCommonLevel,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lipschitz_fderiv_regularCompatibleCommonFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.half_le_norm_fderiv_regularCompatibleCommon,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommon_hasReach,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommon_normalOffset_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommon_normalOffset_infDist,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_fderiv_regularCompatibleCommon_normal_le,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommon_curvature_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
