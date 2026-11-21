import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleTameness
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleCommon

/-!
# The actual common exterior at the compatible tame radius

The common hole is the literal intersection of the upper and lower holes.
Its proved analytic estimates and the original outer separation produce an
actual holed-ball immersion, inward normal collar, and tame parameter at
exactly the same radius as the two individual native pieces.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold NNReal

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The host's quarter-scale common function is exactly the common function
at level a/4, with no replacement of the defining function. -/
theorem regularCompatibleHostCommonFunction_eq (a : ℝ) (ha : 0<a) :
    F.regularCompatibleHostCommonFunction i a ha =
      F.regularCompatibleCommonFunction i (a/4) (by positivity) := rfl

/-- The actual common level's source-normal map is injective on the same
quantitative normal strip as the two corrected levels. -/
theorem regularCompatibleCommon_normalMap_injOn {R w : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    (hw : 0<w) (hwR : w≤R/8) :
    InjOn (NormalTube.normalMap
      (Subtype.val : {z : Ambient d | F.regularCompatibleCommonFunction i w hw z=w} → Ambient d)
      (fun z => SmoothLevel.normal (F.regularCompatibleCommonFunction i w hw) z.val))
      (univ ×ˢ Ioo (-regularCompatibleTubeRadius d w) (regularCompatibleTubeRadius d w)) := by
  rw [regularCompatibleTubeRadius_eq d hw]
  exact SmoothLevel.regularLevel_normalMap_injOn
    ((F.contDiff_regularCompatibleCommonFunction i w hw).differentiable (by simp))
    (F.lipschitz_fderiv_regularCompatibleCommonFunction i w hw)
    (by norm_num : (0 : ℝ)<1/2)
    (div_pos (regularCompatibleDerivativeConstant_pos d) hw)
    (fun _ hz => F.half_le_norm_fderiv_regularCompatibleCommon i htame hΓ hw hwR hz)

variable {R a L depth : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth)

include ha hcover hmargin in
theorem regularCompatibleCommonHole_subset_unbufferedBall :
    {z | F.regularCompatibleCommonFunction i (a/4) (by positivity) z≤a/4}⊆ball F.outerBallCenter L :=
  (F.regularCompatibleCommonHole_subset_outerBall i ha hcover).trans
    (ball_subset_ball (by linarith))

include ha hcover hmargin in
theorem regularCompatibleCommonLevel_tameDepth :
    {z | F.regularCompatibleCommonFunction i (a/4) (by positivity) z=a/4} ⊆
      closedBall F.outerBallCenter (L-2*regularCompatibleTameRadius d a) := by
  intro z hz
  have hb := F.regularCompatibleCommonHole_subset_outerBall i ha hcover hz.le
  change dist z F.outerBallCenter < L-depth at hb
  change dist z F.outerBallCenter ≤ L-2*regularCompatibleTameRadius d a
  have hr := regularCompatibleTameRadius_le_scale d a
  linarith

include htame hΓ haR in
theorem regularCompatibleCommon_tameNormalMap_injOn :
    InjOn (NormalTube.normalMap
      (Subtype.val : {z : Ambient d | F.regularCompatibleCommonFunction i (a/4) (by positivity) z=a/4} → Ambient d)
      (fun z => SmoothLevel.normal (F.regularCompatibleCommonFunction i (a/4) (by positivity)) z.val))
      (univ ×ˢ Ioo (-regularCompatibleTameRadius d a) (regularCompatibleTameRadius d a)) := by
  apply (F.regularCompatibleCommon_normalMap_injOn i htame hΓ
    (by positivity : 0<a/4) (by linarith)).mono
  rintro ⟨z,t⟩ ⟨hz,ht⟩
  have hr := regularCompatibleTameRadius_le_tube d a
  exact ⟨hz,⟨(neg_le_neg hr).trans_lt ht.1,ht.2.trans_le hr⟩⟩

include htame hΓ haR in
theorem regularCompatibleCommon_tameCurvatureBound (z : Ambient d)
    (hz : F.regularCompatibleCommonFunction i (a/4) (by positivity) z=a/4) :
    regularCompatibleTameRadius d a *
      ‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleCommonFunction i (a/4) (by positivity))) z‖≤1 :=
  (mul_le_mul_of_nonneg_right (regularCompatibleTameRadius_le_tube d a) (norm_nonneg _)).trans
    (F.regularCompatibleCommon_curvature_bound i htame hΓ
      (by positivity : 0<a/4) (by linarith) hz)

include htame hΓ haR in
/-- Regularity of the actual final inner defining level. -/
theorem regularCompatibleCommonHoled_innerRegular
    (z : {z | F.regularCompatibleCommonFunction i (a/4) (by positivity) z=a/4}) :
    0<‖fderiv ℝ (F.regularCompatibleCommonFunction i (a/4) (by positivity)) z.val‖ :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (F.half_le_norm_fderiv_regularCompatibleCommon i htame hΓ
      (by positivity : 0<a/4) (by linarith) z.property)

abbrev RegularCompatibleCommonHoledSource (a : ℝ) (ha : 0<a) (L : ℝ) :=
  SmoothHoledBall.Source (F.regularCompatibleCommonFunction i (a/4) (by positivity))
    (a/4) F.outerBallCenter L

abbrev RegularCompatibleCommonHoledBoundary (a : ℝ) (ha : 0<a) (L : ℝ) :=
  SmoothHoledBall.Boundary (F.regularCompatibleCommonFunction i (a/4) (by positivity))
    (a/4) F.outerBallCenter L

@[instance_reducible] def regularCompatibleCommonHoledSourceChartedSpace :
    ChartedSpace (EuclideanHalfSpace d) (F.RegularCompatibleCommonHoledSource i a ha L) :=
  SmoothHoledBall.sourceChartedSpace
    (F.contDiff_regularCompatibleCommonFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleCommonHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleCommonHoled_innerRegular i htame hΓ ha haR)

@[instance_reducible] def regularCompatibleCommonHoledBoundaryChartedSpace :
    ChartedSpace (Ambient (d-1)) (F.RegularCompatibleCommonHoledBoundary i a ha L) :=
  SmoothHoledBall.boundaryChartedSpace
    (F.contDiff_regularCompatibleCommonFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleCommonHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleCommonHoled_innerRegular i htame hΓ ha haR)

def regularCompatibleCommonHoledImmersion :
    letI := F.regularCompatibleCommonHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleCommonHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    ImmersedRegion d (F.RegularCompatibleCommonHoledSource i a ha L)
      (F.RegularCompatibleCommonHoledBoundary i a ha L) :=
  SmoothHoledBall.immersedRegion
    (F.contDiff_regularCompatibleCommonFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleCommonHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleCommonHoled_innerRegular i htame hΓ ha haR)

/-- The actual native piece is tame at the dimension-only radius. -/
theorem regularCompatibleCommonHoledImmersion_isTame :
    letI := F.regularCompatibleCommonHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleCommonHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    (F.regularCompatibleCommonHoledImmersion i htame hΓ ha haR hL hcover hmargin).IsTame
      (regularCompatibleTameRadius d a) := by
  let := F.regularCompatibleCommonHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
  let := F.regularCompatibleCommonHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
  exact SmoothHoledBall.isTame_of_normal_fderiv_bound
    (F.contDiff_regularCompatibleCommonFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleCommonHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleCommonHoled_innerRegular i htame hΓ ha haR)
    (regularCompatibleTameRadius_pos d ha)
    (F.regularCompatibleTameRadius_le_outerRadius ha hcover hmargin)
    (F.regularCompatibleCommonLevel_tameDepth i ha hcover hmargin)
    (F.regularCompatibleCommon_tameNormalMap_injOn i htame hΓ ha haR)
    (F.regularCompatibleCommon_tameCurvatureBound i htame hΓ ha haR)

/-- The actual point includes its constructed inward collar. -/
def regularCompatibleCommonHoledPoint :
    letI := F.regularCompatibleCommonHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleCommonHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    TameParameterSpace.Point
      (F.regularCompatibleCommonHoledImmersion i htame hΓ ha haR hL hcover hmargin).boundary
      (regularCompatibleTameRadius d a) :=
  SmoothHoledBall.point_of_normal_fderiv_bound
    (F.contDiff_regularCompatibleCommonFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleCommonHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleCommonHoled_innerRegular i htame hΓ ha haR)
    (regularCompatibleTameRadius_pos d ha)
    (F.regularCompatibleTameRadius_le_outerRadius ha hcover hmargin)
    (F.regularCompatibleCommonLevel_tameDepth i ha hcover hmargin)
    (F.regularCompatibleCommon_tameNormalMap_injOn i htame hΓ ha haR)
    (F.regularCompatibleCommon_tameCurvatureBound i htame hΓ ha haR)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostCommonFunction_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommon_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonHole_subset_unbufferedBall,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonLevel_tameDepth,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommon_tameNormalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommon_tameCurvatureBound,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonHoled_innerRegular,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonHoledSourceChartedSpace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonHoledBoundaryChartedSpace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonHoledImmersion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonHoledImmersion_isTame,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonHoledPoint] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
