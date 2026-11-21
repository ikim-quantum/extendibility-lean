import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostAtlas
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceRegion

/-!
# The actual compact compatible host as an immersed region

Both its source atlas and its intrinsic-boundary atlas are constructed from
the literal three-chart cover. The physical projection and the boundary
inclusion retain every original source occurrence. Tameness is a subsequent
quantitative assertion, not a field assumed in this construction.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/2) (hL : 0 < L)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth) (hb : 0 ≤ b)

/-- The literal intrinsic boundary of the original labeled host. -/
abbrev RegularCompatibleHostBoundary :=
  (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).Boundary

/-- The boundary is compact in its original subtype topology. -/
theorem compactSpace_regularCompatibleHostBoundary :
    CompactSpace (F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb) := by
  let : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  exact (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).compactSpace_boundary

@[instance_reducible] def regularCompatibleHostBoundaryChartedSpace :
    ChartedSpace (Ambient (d-1))
      (F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb) :=
  (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).boundaryChartedSpace

theorem regularCompatibleHostBoundary_isManifold :
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    IsManifold (𝓡 (d-1)) ∞
      (F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb) :=
  (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).boundary_isManifold

/-- All boundary parametrization and immersion properties are proved. -/
def regularCompatibleHostImmersion :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ImmersedRegion d
      (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha)
      (F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb) :=
  (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).immersedRegion

@[simp] theorem regularCompatibleHostImmersion_map
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).map x =
      F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha x := rfl

@[simp] theorem regularCompatibleHostImmersion_boundary_inclusion
    (x : F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).boundary.inclusion x =
      x.val := rfl

@[simp] theorem regularCompatibleHostImmersion_boundaryMap
    (x : F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).boundaryMap x =
      F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha x.val := rfl

/-- The boundary occurrence satisfies its actual local scalar equation. -/
theorem regularCompatibleHostBoundary_localFunction_zero
    (x : F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb) :
    F.regularCompatibleHostLocalFunction i ha (L+b) x.val
      (F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha x.val) = 0 :=
  (F.regularCompatibleHost_isBoundaryPoint_iff i htame hΓ ha haR hL hcover hmargin hb x.val).mp x.property

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compactSpace_regularCompatibleHostBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundaryChartedSpace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_isManifold,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostImmersion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostImmersion_map,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostImmersion_boundary_inclusion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostImmersion_boundaryMap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_localFunction_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
