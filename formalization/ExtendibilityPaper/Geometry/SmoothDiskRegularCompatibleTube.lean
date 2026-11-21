import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleDerivative
import ExtendibilityPaper.Geometry.SmoothRegularLevelCurvature

/-!
# Uniform normal tubes of the final compatible holes

The radii depend only on dimension and the input level. They are derived
for the actual corrected functions from their proved global derivative
bounds and whole-level gradient lower bounds.
-/

noncomputable section
open Set Metric
open scoped ContDiff NNReal

namespace ExtendibilityPaper.Geometry

def regularCompatibleTubeRadius (d : ℕ) (w : ℝ) : ℝ :=
  w/(8*(regularCompatibleDerivativeConstant d : ℝ))

def regularCompatibleReachRadius (d : ℕ) (w : ℝ) : ℝ :=
  w/(4*(regularCompatibleDerivativeConstant d : ℝ))

theorem regularCompatibleTubeRadius_pos (d : ℕ) {w : ℝ} (hw : 0 < w) :
    0 < regularCompatibleTubeRadius d w := by
  have hB : 0 < (regularCompatibleDerivativeConstant d : ℝ) :=
    regularCompatibleDerivativeConstant_pos d
  unfold regularCompatibleTubeRadius
  positivity

theorem regularCompatibleReachRadius_pos (d : ℕ) {w : ℝ} (hw : 0 < w) :
    0 < regularCompatibleReachRadius d w := by
  have hB : 0 < (regularCompatibleDerivativeConstant d : ℝ) :=
    regularCompatibleDerivativeConstant_pos d
  unfold regularCompatibleReachRadius
  positivity

theorem regularCompatibleTubeRadius_eq (d : ℕ) {w : ℝ} (hw : 0 < w) :
    regularCompatibleTubeRadius d w =
      (1/2 : ℝ)/(4*((regularCompatibleDerivativeConstant d : ℝ)/w)) := by
  unfold regularCompatibleTubeRadius
  field_simp
  ring

theorem regularCompatibleReachRadius_eq (d : ℕ) {w : ℝ} (hw : 0 < w) :
    regularCompatibleReachRadius d w =
      (1/2 : ℝ)/(2*((regularCompatibleDerivativeConstant d : ℝ)/w)) := by
  unfold regularCompatibleReachRadius
  field_simp
  ring

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R w : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (hw : 0 < w) (hwR : w ≤ R/8)

theorem isCompact_regularCompatibleUpperLevel :
    IsCompact {z | F.regularCompatibleUpperFunction i w hw z = w} :=
  (F.isCompact_regularCompatibleUpperHole i hw).of_isClosed_subset
    (isClosed_eq (F.contDiff_regularCompatibleUpperFunction i w hw).continuous continuous_const)
    (fun _ hz => hz.le)

include htame hΓ hwR in
theorem hasReach_regularCompatibleUpperLevel :
    HasReach {z | F.regularCompatibleUpperFunction i w hw z = w}
      (regularCompatibleReachRadius d w) := by
  rw [regularCompatibleReachRadius_eq d hw]
  exact SmoothLevel.hasReach_regularLevel
    (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.lipschitz_fderiv_regularCompatibleUpperFunction i w hw)
    (by norm_num : (0 : ℝ) < 1/2)
    (div_pos (regularCompatibleDerivativeConstant_pos d) hw)
    (F.isCompact_regularCompatibleUpperLevel i hw)
    (fun _ hz => F.half_le_norm_fderiv_regularCompatibleUpper i htame hΓ hw hwR hz)

include htame hΓ hwR in
theorem regularCompatibleUpper_normalMap_injOn :
    InjOn (NormalTube.normalMap
      (Subtype.val : {z : Ambient d // F.regularCompatibleUpperFunction i w hw z = w} → Ambient d)
      (fun z => SmoothLevel.normal (F.regularCompatibleUpperFunction i w hw) z.val))
      (univ ×ˢ Ioo (-(regularCompatibleTubeRadius d w)) (regularCompatibleTubeRadius d w)) := by
  rw [regularCompatibleTubeRadius_eq d hw]
  exact SmoothLevel.regularLevel_normalMap_injOn
    ((F.contDiff_regularCompatibleUpperFunction i w hw).differentiable (by simp))
    (F.lipschitz_fderiv_regularCompatibleUpperFunction i w hw)
    (by norm_num : (0 : ℝ) < 1/2)
    (div_pos (regularCompatibleDerivativeConstant_pos d) hw)
    (fun _ hz => F.half_le_norm_fderiv_regularCompatibleUpper i htame hΓ hw hwR hz)

include htame hΓ hwR in
theorem regularCompatibleUpper_curvature_bound {z : Ambient d}
    (hz : F.regularCompatibleUpperFunction i w hw z = w) :
    regularCompatibleTubeRadius d w *
      ‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleUpperFunction i w hw)) z‖ ≤ 1 := by
  apply SmoothLevel.regularLevel_curvature_bound
    (F.lipschitz_fderiv_regularCompatibleUpperFunction i w hw)
    (by norm_num : (0 : ℝ) < 1/2)
    (div_pos (regularCompatibleDerivativeConstant_pos d) hw)
    (regularCompatibleTubeRadius_pos d hw).le
    (le_of_eq (regularCompatibleTubeRadius_eq d hw))
    (fun _ hy => F.half_le_norm_fderiv_regularCompatibleUpper i htame hΓ hw hwR hy) hz

include htame hΓ hwR in
theorem regularCompatibleUpper_normalOffset_infDist {z : Ambient d}
    (hz : F.regularCompatibleUpperFunction i w hw z = w) (t : ℝ)
    (ht : |t| < regularCompatibleTubeRadius d w) :
    infDist (z+t • SmoothLevel.normal (F.regularCompatibleUpperFunction i w hw) z)
      {y | F.regularCompatibleUpperFunction i w hw y = w} = |t| := by
  rw [regularCompatibleTubeRadius_eq d hw] at ht
  exact SmoothLevel.regularLevel_normalOffset_infDist
    (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.lipschitz_fderiv_regularCompatibleUpperFunction i w hw)
    (by norm_num : (0 : ℝ) < 1/2)
    (div_pos (regularCompatibleDerivativeConstant_pos d) hw)
    (F.isCompact_regularCompatibleUpperLevel i hw)
    (fun _ hy => F.half_le_norm_fderiv_regularCompatibleUpper i htame hΓ hw hwR hy) hz t ht

include htame hΓ hwR in
theorem existsUnique_regularCompatibleUpper_normal_coordinates (z : Ambient d)
    (hz : z ∈ thickening (regularCompatibleTubeRadius d w)
      {y | F.regularCompatibleUpperFunction i w hw y = w}) :
    ∃! p : Ambient d × ℝ,
      p ∈ {y | F.regularCompatibleUpperFunction i w hw y = w} ×ˢ
        Ioo (-(regularCompatibleTubeRadius d w)) (regularCompatibleTubeRadius d w) ∧
      p.1+p.2 • SmoothLevel.normal (F.regularCompatibleUpperFunction i w hw) p.1 = z := by
  rw [regularCompatibleTubeRadius_eq d hw] at hz ⊢
  exact SmoothLevel.existsUnique_regularLevel_normal_coordinates
    (F.contDiff_regularCompatibleUpperFunction i w hw)
    (F.lipschitz_fderiv_regularCompatibleUpperFunction i w hw)
    (by norm_num : (0 : ℝ) < 1/2)
    (div_pos (regularCompatibleDerivativeConstant_pos d) hw)
    (F.isCompact_regularCompatibleUpperLevel i hw)
    (fun _ hy => F.half_le_norm_fderiv_regularCompatibleUpper i htame hΓ hw hwR hy) z hz

theorem isCompact_regularCompatibleLowerLevel :
    IsCompact {z | F.regularCompatibleLowerFunction i w hw z = w} :=
  (F.isCompact_regularCompatibleLowerHole i hw).of_isClosed_subset
    (isClosed_eq (F.contDiff_regularCompatibleLowerFunction i w hw).continuous continuous_const)
    (fun _ hz => hz.le)

include htame hΓ hwR in
theorem hasReach_regularCompatibleLowerLevel :
    HasReach {z | F.regularCompatibleLowerFunction i w hw z = w}
      (regularCompatibleReachRadius d w) := by
  rw [regularCompatibleReachRadius_eq d hw]
  exact SmoothLevel.hasReach_regularLevel
    (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.lipschitz_fderiv_regularCompatibleLowerFunction i w hw)
    (by norm_num : (0 : ℝ) < 1/2)
    (div_pos (regularCompatibleDerivativeConstant_pos d) hw)
    (F.isCompact_regularCompatibleLowerLevel i hw)
    (fun _ hz => F.half_le_norm_fderiv_regularCompatibleLower i htame hΓ hw hwR hz)

include htame hΓ hwR in
theorem regularCompatibleLower_normalMap_injOn :
    InjOn (NormalTube.normalMap
      (Subtype.val : {z : Ambient d // F.regularCompatibleLowerFunction i w hw z = w} → Ambient d)
      (fun z => SmoothLevel.normal (F.regularCompatibleLowerFunction i w hw) z.val))
      (univ ×ˢ Ioo (-(regularCompatibleTubeRadius d w)) (regularCompatibleTubeRadius d w)) := by
  rw [regularCompatibleTubeRadius_eq d hw]
  exact SmoothLevel.regularLevel_normalMap_injOn
    ((F.contDiff_regularCompatibleLowerFunction i w hw).differentiable (by simp))
    (F.lipschitz_fderiv_regularCompatibleLowerFunction i w hw)
    (by norm_num : (0 : ℝ) < 1/2)
    (div_pos (regularCompatibleDerivativeConstant_pos d) hw)
    (fun _ hz => F.half_le_norm_fderiv_regularCompatibleLower i htame hΓ hw hwR hz)

include htame hΓ hwR in
theorem regularCompatibleLower_curvature_bound {z : Ambient d}
    (hz : F.regularCompatibleLowerFunction i w hw z = w) :
    regularCompatibleTubeRadius d w *
      ‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleLowerFunction i w hw)) z‖ ≤ 1 := by
  apply SmoothLevel.regularLevel_curvature_bound
    (F.lipschitz_fderiv_regularCompatibleLowerFunction i w hw)
    (by norm_num : (0 : ℝ) < 1/2)
    (div_pos (regularCompatibleDerivativeConstant_pos d) hw)
    (regularCompatibleTubeRadius_pos d hw).le
    (le_of_eq (regularCompatibleTubeRadius_eq d hw))
    (fun _ hy => F.half_le_norm_fderiv_regularCompatibleLower i htame hΓ hw hwR hy) hz

include htame hΓ hwR in
theorem regularCompatibleLower_normalOffset_infDist {z : Ambient d}
    (hz : F.regularCompatibleLowerFunction i w hw z = w) (t : ℝ)
    (ht : |t| < regularCompatibleTubeRadius d w) :
    infDist (z+t • SmoothLevel.normal (F.regularCompatibleLowerFunction i w hw) z)
      {y | F.regularCompatibleLowerFunction i w hw y = w} = |t| := by
  rw [regularCompatibleTubeRadius_eq d hw] at ht
  exact SmoothLevel.regularLevel_normalOffset_infDist
    (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.lipschitz_fderiv_regularCompatibleLowerFunction i w hw)
    (by norm_num : (0 : ℝ) < 1/2)
    (div_pos (regularCompatibleDerivativeConstant_pos d) hw)
    (F.isCompact_regularCompatibleLowerLevel i hw)
    (fun _ hy => F.half_le_norm_fderiv_regularCompatibleLower i htame hΓ hw hwR hy) hz t ht

include htame hΓ hwR in
theorem existsUnique_regularCompatibleLower_normal_coordinates (z : Ambient d)
    (hz : z ∈ thickening (regularCompatibleTubeRadius d w)
      {y | F.regularCompatibleLowerFunction i w hw y = w}) :
    ∃! p : Ambient d × ℝ,
      p ∈ {y | F.regularCompatibleLowerFunction i w hw y = w} ×ˢ
        Ioo (-(regularCompatibleTubeRadius d w)) (regularCompatibleTubeRadius d w) ∧
      p.1+p.2 • SmoothLevel.normal (F.regularCompatibleLowerFunction i w hw) p.1 = z := by
  rw [regularCompatibleTubeRadius_eq d hw] at hz ⊢
  exact SmoothLevel.existsUnique_regularLevel_normal_coordinates
    (F.contDiff_regularCompatibleLowerFunction i w hw)
    (F.lipschitz_fderiv_regularCompatibleLowerFunction i w hw)
    (by norm_num : (0 : ℝ) < 1/2)
    (div_pos (regularCompatibleDerivativeConstant_pos d) hw)
    (F.isCompact_regularCompatibleLowerLevel i hw)
    (fun _ hy => F.half_le_norm_fderiv_regularCompatibleLower i htame hΓ hw hwR hy) z hz

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.regularCompatibleTubeRadius_pos,
      ``ExtendibilityPaper.Geometry.regularCompatibleReachRadius_pos,
      ``ExtendibilityPaper.Geometry.regularCompatibleTubeRadius_eq,
      ``ExtendibilityPaper.Geometry.regularCompatibleReachRadius_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_regularCompatibleUpperLevel,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hasReach_regularCompatibleUpperLevel,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpper_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpper_curvature_bound,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpper_normalOffset_infDist,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.existsUnique_regularCompatibleUpper_normal_coordinates,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_regularCompatibleLowerLevel,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hasReach_regularCompatibleLowerLevel,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLower_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLower_curvature_bound,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLower_normalOffset_infDist,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.existsUnique_regularCompatibleLower_normal_coordinates] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
