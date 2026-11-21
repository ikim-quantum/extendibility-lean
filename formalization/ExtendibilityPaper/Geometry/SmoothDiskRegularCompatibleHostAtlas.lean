import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostTargets
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlasPullback

/-!
# The actual smooth atlas of the regular compatible host

The three physical partial homeomorphisms cover the original labeled double.
Their literal product-sublevel targets have genuine IFT halfspace charts.
Pulling those charts back constructs an atlas on the existing topology;
transition smoothness and injectivity of the physical derivative follow
from their ambient formulas. The common outer collar supplies the required
shared point, so no covering, atlas, or overlap certificate is assumed.
This is not an annulus classification or a completed witness construction.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The original physical projection is continuous before selecting an atlas. -/
theorem continuous_regularCompatibleHostPhysical (X : Set (Ambient d)) (a : ℝ) (ha : 0 < a) :
    Continuous (F.regularCompatibleHostPhysical i X a ha) :=
  continuous_fst.comp continuous_subtype_val

/-- The local defining function is selected by actual source location:
common exterior first, then the positive native copy, then the negative copy. -/
def regularCompatibleHostLocalFunction {a : ℝ} (ha : 0 < a) (L : ℝ)
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha) : Ambient d → ℝ := by
  classical
  exact if F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter L) a ha x ∉ F.image then
    F.regularCompatibleCommonDefiningFunction i a ha L
  else if 0 < x.val.2 then F.regularCompatibleLeftDefiningFunction i a ha L
  else F.regularCompatibleRightDefiningFunction i a ha L

section ChartConstruction
variable {R a L : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/2) (hL : 0 < L)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter L)
  (hne : (F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter L) a ha).Nonempty)

private def exteriorHostHalfSpaceChart
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha) :
    ImmersedHalfSpaceAtlas.ChartData (F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter L) a ha) :=
  ImmersedHalfSpaceAtlas.sublevelPullbackChart
    (F.contDiff_regularCompatibleCommonDefiningFunction i a ha L)
    (F.regularCompatibleCommonDefiningFunction_regular i htame hΓ ha haR hL hcover)
    (F.regularCompatibleExteriorSublevelChart i htame hΓ ha haR hL hcover)
    (fun z _ => (F.regularCompatibleExteriorSublevelChart_physical i htame hΓ ha haR hL hcover z).symm) x

private def positiveHostHalfSpaceChart
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha) :
    ImmersedHalfSpaceAtlas.ChartData (F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter L) a ha) :=
  ImmersedHalfSpaceAtlas.sublevelPullbackChart
    (F.contDiff_regularCompatibleLeftDefiningFunction i a ha L)
    (F.regularCompatibleLeftDefiningFunction_regular i htame hΓ ha haR hL hcover)
    (F.regularCompatiblePositiveSublevelChart i htame hΓ ha haR hL hcover hne)
    (fun z hz => (F.regularCompatiblePositiveSublevelChart_physical i htame hΓ ha haR hL hcover hne z hz).symm) x

private def negativeHostHalfSpaceChart
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha) :
    ImmersedHalfSpaceAtlas.ChartData (F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter L) a ha) :=
  ImmersedHalfSpaceAtlas.sublevelPullbackChart
    (F.contDiff_regularCompatibleRightDefiningFunction i a ha L)
    (F.regularCompatibleRightDefiningFunction_regular i htame hΓ ha haR hL hcover)
    (F.regularCompatibleNegativeSublevelChart i htame hΓ ha haR hL hcover hne)
    (fun z hz => (F.regularCompatibleNegativeSublevelChart_physical i htame hΓ ha haR hL hcover hne z hz).symm) x

/-- A concrete physical halfspace chart chosen from the actual three-chart cover. -/
def regularCompatibleHostHalfSpaceChartOfShared
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha) :
    ImmersedHalfSpaceAtlas.ChartData (F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter L) a ha) := by
  classical
  exact if F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter L) a ha x ∉ F.image then
    F.exteriorHostHalfSpaceChart i htame hΓ ha haR hL hcover x
  else if 0 < x.val.2 then F.positiveHostHalfSpaceChart i htame hΓ ha haR hL hcover hne x
  else F.negativeHostHalfSpaceChart i htame hΓ ha haR hL hcover hne x

private theorem negative_source_of_other_cases
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha)
    (he : ¬F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter L) a ha x ∉ F.image) (hp : ¬0 < x.val.2) :
    x ∈ (F.regularCompatibleNegativeSublevelChart i htame hΓ ha haR hL hcover hne).source := by
  have hx : x ∈ (F.regularCompatibleExteriorSublevelChart i htame hΓ ha haR hL hcover).source ∪
      (F.regularCompatiblePositiveSublevelChart i htame hΓ ha haR hL hcover hne).source ∪
      (F.regularCompatibleNegativeSublevelChart i htame hΓ ha haR hL hcover hne).source := by
    rw [F.regularCompatible_sublevelChart_cover i htame hΓ ha haR hL hcover hne]
    exact mem_univ _
  rcases hx with (hx | hx) | hx
  · exact (he hx).elim
  · exact (hp hx).elim
  · exact hx

theorem mem_regularCompatibleHostHalfSpaceChartOfShared_source
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha) :
    x ∈ (F.regularCompatibleHostHalfSpaceChartOfShared i htame hΓ ha haR hL hcover hne x).chart.source := by
  classical
  by_cases he : F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter L) a ha x ∉ F.image
  · simp only [regularCompatibleHostHalfSpaceChartOfShared, ite_eq_left he]
    exact ImmersedHalfSpaceAtlas.mem_sublevelPullbackChart_source _ _ _ _ x he
  · by_cases hp : 0 < x.val.2
    · simp only [regularCompatibleHostHalfSpaceChartOfShared, ite_eq_right he, ite_eq_left hp]
      exact ImmersedHalfSpaceAtlas.mem_sublevelPullbackChart_source _ _ _ _ x hp
    · simp only [regularCompatibleHostHalfSpaceChartOfShared, ite_eq_right he, ite_eq_right hp]
      exact ImmersedHalfSpaceAtlas.mem_sublevelPullbackChart_source _ _ _ _ x
        (F.negative_source_of_other_cases i htame hΓ ha haR hL hcover hne x he hp)

theorem regularCompatibleHostHalfSpaceChartOfShared_boundary_iff
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha) :
    ((F.regularCompatibleHostHalfSpaceChartOfShared i htame hΓ ha haR hL hcover hne x).chart x).val 0 = 0 ↔
      F.regularCompatibleHostLocalFunction i ha L x (F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter L) a ha x) = 0 := by
  classical
  by_cases he : F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter L) a ha x ∉ F.image
  · simp only [regularCompatibleHostHalfSpaceChartOfShared, regularCompatibleHostLocalFunction, ite_eq_left he]
    exact ImmersedHalfSpaceAtlas.sublevelPullbackChart_boundary_iff _ _ _ _ x he
  · by_cases hp : 0 < x.val.2
    · simp only [regularCompatibleHostHalfSpaceChartOfShared, regularCompatibleHostLocalFunction, ite_eq_right he, ite_eq_left hp]
      exact ImmersedHalfSpaceAtlas.sublevelPullbackChart_boundary_iff _ _ _ _ x hp
    · simp only [regularCompatibleHostHalfSpaceChartOfShared, regularCompatibleHostLocalFunction, ite_eq_right he, ite_eq_right hp]
      exact ImmersedHalfSpaceAtlas.sublevelPullbackChart_boundary_iff _ _ _ _ x
        (F.negative_source_of_other_cases i htame hΓ ha haR hL hcover hne x he hp)

end ChartConstruction

section ActualOuterRegion
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/2) (hL : 0 < L)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth) (hb : 0 ≤ b)

include ha hcover hmargin hb in
private theorem cover_enlarged_outerBall :
    thickening (2*a) F.image ⊆ ball F.outerBallCenter (L+b) :=
  hcover.trans (ball_subset_ball (by have hd : 0 ≤ depth := (by positivity : 0 ≤ a/256).trans hmargin; linarith))

/-- The actual atlas on the original host topology, with its shared point
provided by the actual closed outer collar rather than an extra assumption. -/
def regularCompatibleHostAtlasData :
    ImmersedHalfSpaceAtlas.AtlasData
      (F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha) where
  localChart := F.regularCompatibleHostHalfSpaceChartOfShared i htame hΓ ha haR (by linarith)
    (F.cover_enlarged_outerBall ha hcover hmargin hb)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
  mem_source := F.mem_regularCompatibleHostHalfSpaceChartOfShared_source i htame hΓ ha haR (by linarith)
    (F.cover_enlarged_outerBall ha hcover hmargin hb)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)

@[instance_reducible] def regularCompatibleHostChartedSpace :
    ChartedSpace (EuclideanHalfSpace d) (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha) :=
  (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).chartedSpace

/-- Smooth transition compatibility is proved from actual ambient chart formulas. -/
theorem regularCompatibleHost_isManifold :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    IsManifold (𝓡∂ d) ∞ (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha) :=
  (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).isManifold

/-- The retained original physical projection is genuinely C∞. -/
theorem contMDiff_regularCompatibleHostPhysical :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ContMDiff (𝓡∂ d) (𝓡 d) ∞ (F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha) :=
  (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).contMDiff_physical
    (F.continuous_regularCompatibleHostPhysical i _ a ha)

/-- The physical map is an immersion even though the two original source
occurrences may have the same physical point. -/
theorem mfderiv_regularCompatibleHostPhysical_injective
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    Function.Injective (mfderiv (𝓡∂ d) (𝓡 d)
      (F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha) x) :=
  (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).mfderiv_physical_injective
    (F.continuous_regularCompatibleHostPhysical i _ a ha) x

/-- Boundary membership is exactly the zero level of the actual selected
common-exterior or native-copy product function. -/
theorem regularCompatibleHost_isBoundaryPoint_iff
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (𝓡∂ d).IsBoundaryPoint x ↔
      F.regularCompatibleHostLocalFunction i ha (L+b) x
        (F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha x) = 0 := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  exact ((F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).isBoundaryPoint_iff x).trans
    (F.regularCompatibleHostHalfSpaceChartOfShared_boundary_iff i htame hΓ ha haR (by linarith)
      (F.cover_enlarged_outerBall ha hcover hmargin hb)
      (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb) x)

end ActualOuterRegion
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleHostPhysical,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostLocalFunction,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostHalfSpaceChartOfShared,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.mem_regularCompatibleHostHalfSpaceChartOfShared_source,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostHalfSpaceChartOfShared_boundary_iff,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostAtlasData,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostChartedSpace,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_isManifold,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiff_regularCompatibleHostPhysical,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.mfderiv_regularCompatibleHostPhysical_injective,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_isBoundaryPoint_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
