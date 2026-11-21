import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleTube
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostTargets
import ExtendibilityPaper.Geometry.SmoothHoledBallGlobalDerivativeTameness
import ExtendibilityPaper.Geometry.SmoothHoledBallOuterCollar

/-!
# Actual tameness of the final compatible native pieces

One positive dimension-dependent ratio supplies the radius for both pieces.
All separation, normal-strip and curvature inputs follow from the original
outer cover, the final smoothing, and its proved analytic bounds. The actual
manifold sources remain the literal holed-ball product sublevels.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold NNReal

namespace ExtendibilityPaper.Geometry

def regularCompatibleTameRatio (d : ℕ) : ℝ :=
  min (1/1024) (1/(32*(regularCompatibleDerivativeConstant d : ℝ)))

def regularCompatibleTameRadius (d : ℕ) (a : ℝ) : ℝ :=
  min (a/1024) (regularCompatibleTubeRadius d (a/4))

theorem regularCompatibleTameRatio_pos (d : ℕ) : 0<regularCompatibleTameRatio d := by
  have hh := regularCompatibleDerivativeConstant_pos d
  unfold regularCompatibleTameRatio
  positivity

theorem regularCompatibleTameRadius_pos (d : ℕ) {a : ℝ} (ha : 0<a) :
    0<regularCompatibleTameRadius d a :=
  lt_min (by positivity) (regularCompatibleTubeRadius_pos d (by positivity))

theorem regularCompatibleTameRadius_le_scale (d : ℕ) (a : ℝ) :
    regularCompatibleTameRadius d a≤a/1024 := min_le_left _ _

theorem regularCompatibleTameRadius_le_tube (d : ℕ) (a : ℝ) :
    regularCompatibleTameRadius d a≤regularCompatibleTubeRadius d (a/4) := min_le_right _ _

theorem regularCompatibleTameRadius_eq_ratio (d : ℕ) {a : ℝ} (ha : 0≤a) :
    regularCompatibleTameRadius d a=regularCompatibleTameRatio d*a := by
  rw [regularCompatibleTameRadius,regularCompatibleTameRatio,min_mul_of_nonneg _ _ ha]
  congr 1
  · ring
  · unfold regularCompatibleTubeRadius
    ring

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth)

include ha hcover hmargin in
theorem regularCompatibleTameRadius_le_outerRadius : regularCompatibleTameRadius d a≤L := by
  have h := F.patchReadout_depth_lt_radius ha hcover
  have hr := regularCompatibleTameRadius_le_scale d a
  linarith

include ha hcover hmargin in
theorem regularCompatibleUpperHole_subset_unbufferedBall :
    F.regularCompatibleUpperHole i (a/4) (by positivity)⊆ball F.outerBallCenter L :=
  (F.regularCompatibleUpperHole_subset_outerBall i ha hcover).trans
    (ball_subset_ball (by linarith))

include ha hcover hmargin in
theorem regularCompatibleUpperLevel_tameDepth :
    {z | F.regularCompatibleUpperFunction i (a/4) (by positivity) z=a/4} ⊆
      closedBall F.outerBallCenter (L-2*regularCompatibleTameRadius d a) := by
  intro z hz
  have hb := F.regularCompatibleUpperHole_subset_outerBall i ha hcover hz.le
  change dist z F.outerBallCenter < L-depth at hb
  change dist z F.outerBallCenter ≤ L-2*regularCompatibleTameRadius d a
  have hr := regularCompatibleTameRadius_le_scale d a
  linarith

include htame hΓ haR in
theorem regularCompatibleUpper_tameNormalMap_injOn :
    InjOn (NormalTube.normalMap
      (Subtype.val : {z : Ambient d | F.regularCompatibleUpperFunction i (a/4) (by positivity) z=a/4} → Ambient d)
      (fun z => SmoothLevel.normal (F.regularCompatibleUpperFunction i (a/4) (by positivity)) z.val))
      (univ ×ˢ Ioo (-regularCompatibleTameRadius d a) (regularCompatibleTameRadius d a)) := by
  apply (F.regularCompatibleUpper_normalMap_injOn i htame hΓ
    (by positivity : 0<a/4) (by linarith)).mono
  rintro ⟨z,t⟩ ⟨hz,ht⟩
  have hr := regularCompatibleTameRadius_le_tube d a
  exact ⟨hz,⟨(neg_le_neg hr).trans_lt ht.1,ht.2.trans_le hr⟩⟩

include htame hΓ haR in
theorem regularCompatibleUpper_tameCurvatureBound (z : Ambient d)
    (hz : F.regularCompatibleUpperFunction i (a/4) (by positivity) z=a/4) :
    regularCompatibleTameRadius d a *
      ‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleUpperFunction i (a/4) (by positivity))) z‖≤1 :=
  (mul_le_mul_of_nonneg_right (regularCompatibleTameRadius_le_tube d a) (norm_nonneg _)).trans
    (F.regularCompatibleUpper_curvature_bound i htame hΓ
      (by positivity : 0<a/4) (by linarith) hz)

include htame hΓ haR in
/-- Regularity of the actual final inner defining level. -/
theorem regularCompatibleUpperHoled_innerRegular
    (z : {z | F.regularCompatibleUpperFunction i (a/4) (by positivity) z=a/4}) :
    0<‖fderiv ℝ (F.regularCompatibleUpperFunction i (a/4) (by positivity)) z.val‖ :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (F.half_le_norm_fderiv_regularCompatibleUpper i htame hΓ
      (by positivity : 0<a/4) (by linarith) z.property)

abbrev RegularCompatibleUpperHoledSource (a : ℝ) (ha : 0<a) (L : ℝ) :=
  SmoothHoledBall.Source (F.regularCompatibleUpperFunction i (a/4) (by positivity))
    (a/4) F.outerBallCenter L

abbrev RegularCompatibleUpperHoledBoundary (a : ℝ) (ha : 0<a) (L : ℝ) :=
  SmoothHoledBall.Boundary (F.regularCompatibleUpperFunction i (a/4) (by positivity))
    (a/4) F.outerBallCenter L

@[instance_reducible] def regularCompatibleUpperHoledSourceChartedSpace :
    ChartedSpace (EuclideanHalfSpace d) (F.RegularCompatibleUpperHoledSource i a ha L) :=
  SmoothHoledBall.sourceChartedSpace
    (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleUpperHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleUpperHoled_innerRegular i htame hΓ ha haR)

@[instance_reducible] def regularCompatibleUpperHoledBoundaryChartedSpace :
    ChartedSpace (Ambient (d-1)) (F.RegularCompatibleUpperHoledBoundary i a ha L) :=
  SmoothHoledBall.boundaryChartedSpace
    (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleUpperHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleUpperHoled_innerRegular i htame hΓ ha haR)

def regularCompatibleUpperHoledImmersion :
    letI := F.regularCompatibleUpperHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleUpperHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    ImmersedRegion d (F.RegularCompatibleUpperHoledSource i a ha L)
      (F.RegularCompatibleUpperHoledBoundary i a ha L) :=
  SmoothHoledBall.immersedRegion
    (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleUpperHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleUpperHoled_innerRegular i htame hΓ ha haR)

/-- The actual native piece is tame at the dimension-only radius. -/
theorem regularCompatibleUpperHoledImmersion_isTame :
    letI := F.regularCompatibleUpperHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleUpperHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    (F.regularCompatibleUpperHoledImmersion i htame hΓ ha haR hL hcover hmargin).IsTame
      (regularCompatibleTameRadius d a) := by
  let := F.regularCompatibleUpperHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
  let := F.regularCompatibleUpperHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
  exact SmoothHoledBall.isTame_of_normal_fderiv_bound
    (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleUpperHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleUpperHoled_innerRegular i htame hΓ ha haR)
    (regularCompatibleTameRadius_pos d ha)
    (F.regularCompatibleTameRadius_le_outerRadius ha hcover hmargin)
    (F.regularCompatibleUpperLevel_tameDepth i ha hcover hmargin)
    (F.regularCompatibleUpper_tameNormalMap_injOn i htame hΓ ha haR)
    (F.regularCompatibleUpper_tameCurvatureBound i htame hΓ ha haR)

/-- The actual point includes its constructed inward collar. -/
def regularCompatibleUpperHoledPoint :
    letI := F.regularCompatibleUpperHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleUpperHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    TameParameterSpace.Point
      (F.regularCompatibleUpperHoledImmersion i htame hΓ ha haR hL hcover hmargin).boundary
      (regularCompatibleTameRadius d a) :=
  SmoothHoledBall.point_of_normal_fderiv_bound
    (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleUpperHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleUpperHoled_innerRegular i htame hΓ ha haR)
    (regularCompatibleTameRadius_pos d ha)
    (F.regularCompatibleTameRadius_le_outerRadius ha hcover hmargin)
    (F.regularCompatibleUpperLevel_tameDepth i ha hcover hmargin)
    (F.regularCompatibleUpper_tameNormalMap_injOn i htame hΓ ha haR)
    (F.regularCompatibleUpper_tameCurvatureBound i htame hΓ ha haR)

include ha hcover hmargin in
theorem regularCompatibleLowerHole_subset_unbufferedBall :
    F.regularCompatibleLowerHole i (a/4) (by positivity)⊆ball F.outerBallCenter L :=
  (F.regularCompatibleLowerHole_subset_outerBall i ha hcover).trans
    (ball_subset_ball (by linarith))

include ha hcover hmargin in
theorem regularCompatibleLowerLevel_tameDepth :
    {z | F.regularCompatibleLowerFunction i (a/4) (by positivity) z=a/4} ⊆
      closedBall F.outerBallCenter (L-2*regularCompatibleTameRadius d a) := by
  intro z hz
  have hb := F.regularCompatibleLowerHole_subset_outerBall i ha hcover hz.le
  change dist z F.outerBallCenter < L-depth at hb
  change dist z F.outerBallCenter ≤ L-2*regularCompatibleTameRadius d a
  have hr := regularCompatibleTameRadius_le_scale d a
  linarith

include htame hΓ haR in
theorem regularCompatibleLower_tameNormalMap_injOn :
    InjOn (NormalTube.normalMap
      (Subtype.val : {z : Ambient d | F.regularCompatibleLowerFunction i (a/4) (by positivity) z=a/4} → Ambient d)
      (fun z => SmoothLevel.normal (F.regularCompatibleLowerFunction i (a/4) (by positivity)) z.val))
      (univ ×ˢ Ioo (-regularCompatibleTameRadius d a) (regularCompatibleTameRadius d a)) := by
  apply (F.regularCompatibleLower_normalMap_injOn i htame hΓ
    (by positivity : 0<a/4) (by linarith)).mono
  rintro ⟨z,t⟩ ⟨hz,ht⟩
  have hr := regularCompatibleTameRadius_le_tube d a
  exact ⟨hz,⟨(neg_le_neg hr).trans_lt ht.1,ht.2.trans_le hr⟩⟩

include htame hΓ haR in
theorem regularCompatibleLower_tameCurvatureBound (z : Ambient d)
    (hz : F.regularCompatibleLowerFunction i (a/4) (by positivity) z=a/4) :
    regularCompatibleTameRadius d a *
      ‖fderiv ℝ (SmoothLevel.normal (F.regularCompatibleLowerFunction i (a/4) (by positivity))) z‖≤1 :=
  (mul_le_mul_of_nonneg_right (regularCompatibleTameRadius_le_tube d a) (norm_nonneg _)).trans
    (F.regularCompatibleLower_curvature_bound i htame hΓ
      (by positivity : 0<a/4) (by linarith) hz)

include htame hΓ haR in
/-- Regularity of the actual final inner defining level. -/
theorem regularCompatibleLowerHoled_innerRegular
    (z : {z | F.regularCompatibleLowerFunction i (a/4) (by positivity) z=a/4}) :
    0<‖fderiv ℝ (F.regularCompatibleLowerFunction i (a/4) (by positivity)) z.val‖ :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (F.half_le_norm_fderiv_regularCompatibleLower i htame hΓ
      (by positivity : 0<a/4) (by linarith) z.property)

abbrev RegularCompatibleLowerHoledSource (a : ℝ) (ha : 0<a) (L : ℝ) :=
  SmoothHoledBall.Source (F.regularCompatibleLowerFunction i (a/4) (by positivity))
    (a/4) F.outerBallCenter L

abbrev RegularCompatibleLowerHoledBoundary (a : ℝ) (ha : 0<a) (L : ℝ) :=
  SmoothHoledBall.Boundary (F.regularCompatibleLowerFunction i (a/4) (by positivity))
    (a/4) F.outerBallCenter L

@[instance_reducible] def regularCompatibleLowerHoledSourceChartedSpace :
    ChartedSpace (EuclideanHalfSpace d) (F.RegularCompatibleLowerHoledSource i a ha L) :=
  SmoothHoledBall.sourceChartedSpace
    (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleLowerHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleLowerHoled_innerRegular i htame hΓ ha haR)

@[instance_reducible] def regularCompatibleLowerHoledBoundaryChartedSpace :
    ChartedSpace (Ambient (d-1)) (F.RegularCompatibleLowerHoledBoundary i a ha L) :=
  SmoothHoledBall.boundaryChartedSpace
    (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleLowerHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleLowerHoled_innerRegular i htame hΓ ha haR)

def regularCompatibleLowerHoledImmersion :
    letI := F.regularCompatibleLowerHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleLowerHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    ImmersedRegion d (F.RegularCompatibleLowerHoledSource i a ha L)
      (F.RegularCompatibleLowerHoledBoundary i a ha L) :=
  SmoothHoledBall.immersedRegion
    (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleLowerHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleLowerHoled_innerRegular i htame hΓ ha haR)

/-- The actual native piece is tame at the dimension-only radius. -/
theorem regularCompatibleLowerHoledImmersion_isTame :
    letI := F.regularCompatibleLowerHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleLowerHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    (F.regularCompatibleLowerHoledImmersion i htame hΓ ha haR hL hcover hmargin).IsTame
      (regularCompatibleTameRadius d a) := by
  let := F.regularCompatibleLowerHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
  let := F.regularCompatibleLowerHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
  exact SmoothHoledBall.isTame_of_normal_fderiv_bound
    (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleLowerHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleLowerHoled_innerRegular i htame hΓ ha haR)
    (regularCompatibleTameRadius_pos d ha)
    (F.regularCompatibleTameRadius_le_outerRadius ha hcover hmargin)
    (F.regularCompatibleLowerLevel_tameDepth i ha hcover hmargin)
    (F.regularCompatibleLower_tameNormalMap_injOn i htame hΓ ha haR)
    (F.regularCompatibleLower_tameCurvatureBound i htame hΓ ha haR)

/-- The actual point includes its constructed inward collar. -/
def regularCompatibleLowerHoledPoint :
    letI := F.regularCompatibleLowerHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleLowerHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    TameParameterSpace.Point
      (F.regularCompatibleLowerHoledImmersion i htame hΓ ha haR hL hcover hmargin).boundary
      (regularCompatibleTameRadius d a) :=
  SmoothHoledBall.point_of_normal_fderiv_bound
    (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleLowerHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleLowerHoled_innerRegular i htame hΓ ha haR)
    (regularCompatibleTameRadius_pos d ha)
    (F.regularCompatibleTameRadius_le_outerRadius ha hcover hmargin)
    (F.regularCompatibleLowerLevel_tameDepth i ha hcover hmargin)
    (F.regularCompatibleLower_tameNormalMap_injOn i htame hΓ ha haR)
    (F.regularCompatibleLower_tameCurvatureBound i htame hΓ ha haR)

theorem regularCompatibleUpperHoled_source_isManifold :
    letI := F.regularCompatibleUpperHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    IsManifold (𝓡∂ d) ∞ (F.RegularCompatibleUpperHoledSource i a ha L) :=
  SmoothHoledBall.source_isManifold (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleUpperHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleUpperHoled_innerRegular i htame hΓ ha haR)

theorem regularCompatibleUpperHoled_boundary_isManifold :
    letI := F.regularCompatibleUpperHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    IsManifold (𝓡 (d-1)) ∞ (F.RegularCompatibleUpperHoledBoundary i a ha L) :=
  SmoothHoledBall.boundary_isManifold (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleUpperHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleUpperHoled_innerRegular i htame hΓ ha haR)

@[simp] theorem regularCompatibleUpperHoledPoint_f :
    letI := F.regularCompatibleUpperHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleUpperHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    (F.regularCompatibleUpperHoledPoint i htame hΓ ha haR hL hcover hmargin).f =
      F.regularCompatibleUpperHoledImmersion i htame hΓ ha haR hL hcover hmargin := rfl

@[simp] theorem regularCompatibleUpperHoledImmersion_map :
    letI := F.regularCompatibleUpperHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleUpperHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    ∀ z, (F.regularCompatibleUpperHoledImmersion i htame hΓ ha haR hL hcover hmargin).map z = z.val := by
  intros
  rfl

theorem regularCompatibleLowerHoled_source_isManifold :
    letI := F.regularCompatibleLowerHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    IsManifold (𝓡∂ d) ∞ (F.RegularCompatibleLowerHoledSource i a ha L) :=
  SmoothHoledBall.source_isManifold (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleLowerHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleLowerHoled_innerRegular i htame hΓ ha haR)

theorem regularCompatibleLowerHoled_boundary_isManifold :
    letI := F.regularCompatibleLowerHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    IsManifold (𝓡 (d-1)) ∞ (F.RegularCompatibleLowerHoledBoundary i a ha L) :=
  SmoothHoledBall.boundary_isManifold (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleLowerHole_subset_unbufferedBall i ha hcover hmargin)
    (F.regularCompatibleLowerHoled_innerRegular i htame hΓ ha haR)

@[simp] theorem regularCompatibleLowerHoledPoint_f :
    letI := F.regularCompatibleLowerHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleLowerHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    (F.regularCompatibleLowerHoledPoint i htame hΓ ha haR hL hcover hmargin).f =
      F.regularCompatibleLowerHoledImmersion i htame hΓ ha haR hL hcover hmargin := rfl

@[simp] theorem regularCompatibleLowerHoledImmersion_map :
    letI := F.regularCompatibleLowerHoledSourceChartedSpace i htame hΓ ha haR hL hcover hmargin
    letI := F.regularCompatibleLowerHoledBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin
    ∀ z, (F.regularCompatibleLowerHoledImmersion i htame hΓ ha haR hL hcover hmargin).map z = z.val := by
  intros
  rfl

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoled_source_isManifold,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoled_boundary_isManifold,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoledPoint_f,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoledImmersion_map,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoled_source_isManifold,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoled_boundary_isManifold,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoledPoint_f,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoledImmersion_map,

      ``ExtendibilityPaper.Geometry.regularCompatibleTameRatio,
      ``ExtendibilityPaper.Geometry.regularCompatibleTameRadius,
      ``ExtendibilityPaper.Geometry.regularCompatibleTameRatio_pos,
      ``ExtendibilityPaper.Geometry.regularCompatibleTameRadius_pos,
      ``ExtendibilityPaper.Geometry.regularCompatibleTameRadius_le_scale,
      ``ExtendibilityPaper.Geometry.regularCompatibleTameRadius_le_tube,
      ``ExtendibilityPaper.Geometry.regularCompatibleTameRadius_eq_ratio,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleTameRadius_le_outerRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHole_subset_unbufferedBall,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperLevel_tameDepth,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpper_tameNormalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpper_tameCurvatureBound,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoled_innerRegular,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.RegularCompatibleUpperHoledSource,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.RegularCompatibleUpperHoledBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoledSourceChartedSpace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoledBoundaryChartedSpace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoledImmersion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoledImmersion_isTame,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoledPoint,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHole_subset_unbufferedBall,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerLevel_tameDepth,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLower_tameNormalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLower_tameCurvatureBound,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoled_innerRegular,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.RegularCompatibleLowerHoledSource,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.RegularCompatibleLowerHoledBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoledSourceChartedSpace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoledBoundaryChartedSpace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoledImmersion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoledImmersion_isTame,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoledPoint] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
