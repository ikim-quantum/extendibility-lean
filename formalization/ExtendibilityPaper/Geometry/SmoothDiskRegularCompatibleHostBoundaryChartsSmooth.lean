import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostBoundaryCharts
import ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlasSmoothLift
import ExtendibilityPaper.Geometry.SmoothNormalInverse

/-!
# Smoothness of the actual three boundary charts

A physical-preserving local homeomorphism between the constructed intrinsic
boundary and a regular scalar level is smooth in both directions. Continuity
of the actual inverse retains source occurrences, even when distinct sheets
have the same ambient image.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry
namespace ImmersedHalfSpaceAtlas.AtlasData

/-- The constructed hypersurface atlas and the actual regular-level atlas
recognize an ambient-coordinate-preserving local homeomorphism as smooth. -/
theorem boundary_regularLevel_chart_smooth {d : ℕ} [NeZero d]
    {X : Type*} [TopologicalSpace X] {P : X → Ambient d} (A : AtlasData P)
    {f : Ambient d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ z : {z | f z=0}, 0<‖fderiv ℝ f z.val‖)
    (e : OpenPartialHomeomorph A.Boundary {z | f z=0})
    (hphysical : ∀ x∈e.source, (e x).val=P x.val) :
    letI := A.boundaryChartedSpace
    letI := SmoothLevel.levelChartedSpace hf hreg
    ContMDiffOn (𝓡 (d-1)) (𝓡 (d-1)) ∞ e e.source ∧
      ContMDiffOn (𝓡 (d-1)) (𝓡 (d-1)) ∞ e.symm e.target := by
  let := A.boundaryChartedSpace
  let := SmoothLevel.levelChartedSpace hf hreg
  constructor
  · have hco : ContMDiffOn (𝓡 (d-1)) (𝓡 d) ∞ (fun x => (e x).val) e.source :=
      A.contMDiff_boundary_physical.contMDiffOn.congr hphysical
    intro x hx
    exact SmoothLevel.contMDiffWithinAt_level_of_coe hf hreg (hco x hx)
  · apply A.boundaryAtlasData.contMDiffOn_of_physical e.continuousOn_invFun
    apply (SmoothLevel.contMDiff_level_coe hf hreg).contMDiffOn.congr
    intro z hz
    change P (e.symm z).val=z.val
    have hp := hphysical (e.symm z) (e.map_target hz)
    rw [e.right_inv hz] at hp
    exact hp.symm

end ImmersedHalfSpaceAtlas.AtlasData

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha

include ha hcover hmargin hb in
private theorem boundarySmooth_outerCover : thickening (2*a) F.image⊆ball F.outerBallCenter (L+b) :=
  hcover.trans (ball_subset_ball (by linarith))

/-- Both directions of the literal positive boundary chart are smooth. -/
theorem regularCompatibleHostPositiveBoundaryChart_smooth (x₀ : N) (hx₀ : 0<x₀.val.val.2) :
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := SmoothLevel.levelChartedSpace
      (F.contDiff_regularCompatibleLeftDefiningFunction i a ha (L+b))
      (F.regularCompatibleLeftDefiningFunction_regular i htame hΓ ha haR (by linarith)
        (F.boundarySmooth_outerCover ha hcover hmargin hb))
    let e := F.regularCompatibleHostPositiveBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀
    ContMDiffOn (𝓡 (d-1)) (𝓡 (d-1)) ∞ e e.source ∧
      ContMDiffOn (𝓡 (d-1)) (𝓡 (d-1)) ∞ e.symm e.target :=
  (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).boundary_regularLevel_chart_smooth
    (F.contDiff_regularCompatibleLeftDefiningFunction i a ha (L+b))
    (F.regularCompatibleLeftDefiningFunction_regular i htame hΓ ha haR (by linarith)
      (F.boundarySmooth_outerCover ha hcover hmargin hb))
    (F.regularCompatibleHostPositiveBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀)
    (F.regularCompatibleHostPositiveBoundaryChart_physical i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀)

/-- Both directions of the literal negative boundary chart are smooth. -/
theorem regularCompatibleHostNegativeBoundaryChart_smooth (x₀ : N) (hx₀ : x₀.val.val.2<0) :
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := SmoothLevel.levelChartedSpace
      (F.contDiff_regularCompatibleRightDefiningFunction i a ha (L+b))
      (F.regularCompatibleRightDefiningFunction_regular i htame hΓ ha haR (by linarith)
        (F.boundarySmooth_outerCover ha hcover hmargin hb))
    let e := F.regularCompatibleHostNegativeBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀
    ContMDiffOn (𝓡 (d-1)) (𝓡 (d-1)) ∞ e e.source ∧
      ContMDiffOn (𝓡 (d-1)) (𝓡 (d-1)) ∞ e.symm e.target :=
  (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).boundary_regularLevel_chart_smooth
    (F.contDiff_regularCompatibleRightDefiningFunction i a ha (L+b))
    (F.regularCompatibleRightDefiningFunction_regular i htame hΓ ha haR (by linarith)
      (F.boundarySmooth_outerCover ha hcover hmargin hb))
    (F.regularCompatibleHostNegativeBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀)
    (F.regularCompatibleHostNegativeBoundaryChart_physical i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀)

/-- Both directions of the literal exterior boundary chart are smooth. -/
theorem regularCompatibleHostExteriorBoundaryChart_smooth (x₀ : N) (hx₀ : P x₀.val∉F.image) :
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := SmoothLevel.levelChartedSpace
      (F.contDiff_regularCompatibleCommonDefiningFunction i a ha (L+b))
      (F.regularCompatibleCommonDefiningFunction_regular i htame hΓ ha haR (by linarith)
        (F.boundarySmooth_outerCover ha hcover hmargin hb))
    let e := F.regularCompatibleHostExteriorBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀
    ContMDiffOn (𝓡 (d-1)) (𝓡 (d-1)) ∞ e e.source ∧
      ContMDiffOn (𝓡 (d-1)) (𝓡 (d-1)) ∞ e.symm e.target :=
  (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).boundary_regularLevel_chart_smooth
    (F.contDiff_regularCompatibleCommonDefiningFunction i a ha (L+b))
    (F.regularCompatibleCommonDefiningFunction_regular i htame hΓ ha haR (by linarith)
      (F.boundarySmooth_outerCover ha hcover hmargin hb))
    (F.regularCompatibleHostExteriorBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀)
    (F.regularCompatibleHostExteriorBoundaryChart_physical i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀)

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.boundary_regularLevel_chart_smooth,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPositiveBoundaryChart_smooth,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNegativeBoundaryChart_smooth,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostExteriorBoundaryChart_smooth] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
