import ExtendibilityPaper.Geometry.SmoothHoledBall
import ExtendibilityPaper.Geometry.SmoothDiskSmoothedReadouts
import ExtendibilityPaper.Geometry.SmoothDiskOuterBall
import ExtendibilityPaper.Geometry.QuarterNeighborhoodManifold

/-!
# Actual manifold sources for the two smoothed readouts

The half-scale smoothed holes give genuine smooth holed-ball sources. Their
physical ranges are literally the previously constructed readout subsets,
and their maps into the doubled source preserve the physical coordinate.
This constructs manifold sources, not a smooth annulus classification or a
smooth structure on the doubled source.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The actual half-scale hole uses smoothing radius `a/2048` and level `a/2`. -/
abbrev patchReadoutFunction (S : Set (Ambient d)) (a : ℝ) (ha : 0 < a) : Ambient d → ℝ :=
  QuarterNeighborhood.definingFunction S (2*a) (by positivity)

abbrev PatchReadoutSource (S : Set (Ambient d)) (a : ℝ) (ha : 0 < a) (L : ℝ) :=
  SmoothHoledBall.Source (patchReadoutFunction S a ha) (2*a/4) F.outerBallCenter L

abbrev PatchReadoutBoundary (S : Set (Ambient d)) (a : ℝ) (ha : 0 < a) (L : ℝ) :=
  SmoothHoledBall.Boundary (patchReadoutFunction S a ha) (2*a/4) F.outerBallCenter L

section Patch

variable {S : Set (Ambient d)} (hS : IsCompact S) (hne : S.Nonempty)
  (hSI : S ⊆ F.image) {R a L depth : ℝ}
  (hreach : HasReach S R) (ha : 0 < a) (haR : a ≤ R/4)
  (hL : 0 < L) (hdepth : 0 ≤ depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))

include hS hne hSI hdepth hcover in
/-- The genuine compact smoothed hole lies strictly inside the chosen outer ball. -/
theorem patchReadout_hole_subset_outerBall :
    {z | patchReadoutFunction S a ha z ≤ 2*a/4} ⊆ ball F.outerBallCenter L := by
  have hs := (QuarterNeighborhood.region_trapping hS hne (2*a) (by positivity)).2
  have ht : cthickening (2*a/4+2*a/4096) S ⊆ thickening (2*a) S :=
    cthickening_subset_thickening' (by positivity) (by linarith) _
  exact (hs.trans ht).trans ((thickening_subset_of_subset _ hSI).trans
    (hcover.trans (ball_subset_ball (by linarith))))

@[instance_reducible] def patchReadoutSourceChartedSpace :
    ChartedSpace (EuclideanHalfSpace d) (F.PatchReadoutSource S a ha L) :=
  SmoothHoledBall.sourceChartedSpace
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)
    (QuarterNeighborhood.boundary_regular hS R hreach (by positivity) (by linarith))

@[instance_reducible] def patchReadoutBoundaryChartedSpace :
    ChartedSpace (Ambient (d-1)) (F.PatchReadoutBoundary S a ha L) :=
  SmoothHoledBall.boundaryChartedSpace
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)
    (QuarterNeighborhood.boundary_regular hS R hreach (by positivity) (by linarith))

theorem patchReadout_source_isManifold :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    IsManifold (𝓡∂ d) ∞ (F.PatchReadoutSource S a ha L) :=
  SmoothHoledBall.source_isManifold
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)
    (QuarterNeighborhood.boundary_regular hS R hreach (by positivity) (by linarith))

theorem patchReadout_boundary_isManifold :
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    IsManifold (𝓡 (d-1)) ∞ (F.PatchReadoutBoundary S a ha L) :=
  SmoothHoledBall.boundary_isManifold
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)
    (QuarterNeighborhood.boundary_regular hS R hreach (by positivity) (by linarith))

/-- The actual physical inclusion is a smooth immersed region. -/
def patchReadoutImmersion :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    ImmersedRegion d (F.PatchReadoutSource S a ha L) (F.PatchReadoutBoundary S a ha L) :=
  SmoothHoledBall.immersedRegion
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)
    (QuarterNeighborhood.boundary_regular hS R hreach (by positivity) (by linarith))

include hS hne hSI hreach haR hL hdepth hcover in
theorem patchReadout_sublevel_eq_complement :
    {z | SmoothHoledBall.definingFunction (patchReadoutFunction S a ha)
      (2*a/4) F.outerBallCenter L z ≤ 0} =
      closedBall F.outerBallCenter L \ interior (QuarterNeighborhood.region S (2*a) (by positivity)) := by
  rw [QuarterNeighborhood.interior_region hS R hreach (by positivity) (by linarith)]
  exact SmoothHoledBall.sublevel_eq hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)

/-- The source homeomorphism is the identity on physical coordinates. -/
def patchReadoutHomeomorph :
    F.PatchReadoutSource S a ha L ≃ₜ
      ↥(closedBall F.outerBallCenter L \ interior (QuarterNeighborhood.region S (2*a) (by positivity))) :=
  Homeomorph.setCongr (F.patchReadout_sublevel_eq_complement hS hne hSI hreach ha haR hL hdepth hcover)

@[simp] theorem patchReadoutHomeomorph_apply
    (x : F.PatchReadoutSource S a ha L) :
    (F.patchReadoutHomeomorph hS hne hSI hreach ha haR hL hdepth hcover x).val = x.val := rfl

theorem patchReadoutImmersion_range :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    range (F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).map =
      closedBall F.outerBallCenter L \ interior (QuarterNeighborhood.region S (2*a) (by positivity)) := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  change range (Subtype.val : F.PatchReadoutSource S a ha L → Ambient d) = _
  rw [Subtype.range_coe_subtype]
  exact F.patchReadout_sublevel_eq_complement hS hne hSI hreach ha haR hL hdepth hcover

end Patch

section ActualReadouts

abbrev SmoothedUpperReadoutSource (i : Fin d) (a : ℝ) (ha : 0 < a) (L : ℝ) :=
  F.PatchReadoutSource (F.upperPatch i) a ha L

abbrev SmoothedUpperReadoutBoundary (i : Fin d) (a : ℝ) (ha : 0 < a) (L : ℝ) :=
  F.PatchReadoutBoundary (F.upperPatch i) a ha L

abbrev SmoothedLowerReadoutSource (i : Fin d) (a : ℝ) (ha : 0 < a) (L : ℝ) :=
  F.PatchReadoutSource (F.lowerPatch i) a ha L

abbrev SmoothedLowerReadoutBoundary (i : Fin d) (a : ℝ) (ha : 0 < a) (L : ℝ) :=
  F.PatchReadoutBoundary (F.lowerPatch i) a ha L

variable (i : Fin d) {R a L depth : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/4) (hL : 0 < L) (hdepth : 0 ≤ depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))

@[instance_reducible] def smoothedUpperReadoutSourceChartedSpace :
    ChartedSpace (EuclideanHalfSpace d) (F.SmoothedUpperReadoutSource i a ha L) :=
  F.patchReadoutSourceChartedSpace (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

@[instance_reducible] def smoothedUpperReadoutBoundaryChartedSpace :
    ChartedSpace (Ambient (d-1)) (F.SmoothedUpperReadoutBoundary i a ha L) :=
  F.patchReadoutBoundaryChartedSpace (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

theorem smoothedUpperReadout_source_isManifold :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsManifold (𝓡∂ d) ∞ (F.SmoothedUpperReadoutSource i a ha L) :=
  F.patchReadout_source_isManifold (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

theorem smoothedUpperReadout_boundary_isManifold :
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsManifold (𝓡 (d-1)) ∞ (F.SmoothedUpperReadoutBoundary i a ha L) :=
  F.patchReadout_boundary_isManifold (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

/-- The actual smooth half-scale readout, physically included in the ambient space. -/
def smoothedUpperReadoutImmersion :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ImmersedRegion d (F.SmoothedUpperReadoutSource i a ha L)
      (F.SmoothedUpperReadoutBoundary i a ha L) :=
  F.patchReadoutImmersion (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

@[simp] theorem smoothedUpperReadoutImmersion_map
    (x : F.SmoothedUpperReadoutSource i a ha L) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).map x = x.val := rfl

/-- Literal equality of the physical source range with the selected readout. -/
theorem smoothedUpperReadoutImmersion_range :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    range (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).map =
      F.smoothedUpperComplement i (closedBall F.outerBallCenter L) (2*a) (by positivity) :=
  F.patchReadoutImmersion_range (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

def smoothedUpperReadoutHomeomorph :
    F.SmoothedUpperReadoutSource i a ha L ≃ₜ
      F.smoothedUpperComplement i (closedBall F.outerBallCenter L) (2*a) (by positivity) :=
  F.patchReadoutHomeomorph (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

@[simp] theorem smoothedUpperReadoutHomeomorph_apply
    (x : F.SmoothedUpperReadoutSource i a ha L) :
    (F.smoothedUpperReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover x).val = x.val := rfl

include htame hΓ haR hL hdepth hcover in
theorem compactSpace_smoothedUpperReadoutSource :
    CompactSpace (F.SmoothedUpperReadoutSource i a ha L) := by
  let : CompactSpace (F.smoothedUpperComplement i (closedBall F.outerBallCenter L)
      (2*a) (by positivity)) := isCompact_iff_compactSpace.mp
    (F.isCompact_smoothedUpperComplement i (closedBall F.outerBallCenter L)
      (2*a) (by positivity) (isCompact_closedBall _ _))
  exact (F.smoothedUpperReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover).symm.compactSpace

/-- The genuine smooth readout source maps to its actual occurrence in the
already constructed topological doubled source. -/
def smoothedUpperReadoutIntoDouble (x : F.SmoothedUpperReadoutSource i a ha L) :
    F.SmoothedDoubleSource i (closedBall F.outerBallCenter L) a ha :=
  F.smoothedLeftReadout i (closedBall F.outerBallCenter L) ha
    (F.smoothedUpperReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover x)

@[simp] theorem smoothedUpperReadoutIntoDouble_physical
    (x : F.SmoothedUpperReadoutSource i a ha L) :
    F.smoothedDoublePhysical i (closedBall F.outerBallCenter L) a ha
      (F.smoothedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover x) = x.val := rfl

theorem smoothedUpperReadoutIntoDouble_isClosedEmbedding :
    IsClosedEmbedding (F.smoothedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover) :=
  (F.smoothedLeftReadout_isClosedEmbedding i (closedBall F.outerBallCenter L) ha
    (isCompact_closedBall _ _)).comp
      (F.smoothedUpperReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover).isClosedEmbedding

@[instance_reducible] def smoothedLowerReadoutSourceChartedSpace :
    ChartedSpace (EuclideanHalfSpace d) (F.SmoothedLowerReadoutSource i a ha L) :=
  F.patchReadoutSourceChartedSpace (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

@[instance_reducible] def smoothedLowerReadoutBoundaryChartedSpace :
    ChartedSpace (Ambient (d-1)) (F.SmoothedLowerReadoutBoundary i a ha L) :=
  F.patchReadoutBoundaryChartedSpace (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

theorem smoothedLowerReadout_source_isManifold :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsManifold (𝓡∂ d) ∞ (F.SmoothedLowerReadoutSource i a ha L) :=
  F.patchReadout_source_isManifold (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

theorem smoothedLowerReadout_boundary_isManifold :
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsManifold (𝓡 (d-1)) ∞ (F.SmoothedLowerReadoutBoundary i a ha L) :=
  F.patchReadout_boundary_isManifold (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

/-- The actual smooth half-scale readout, physically included in the ambient space. -/
def smoothedLowerReadoutImmersion :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ImmersedRegion d (F.SmoothedLowerReadoutSource i a ha L)
      (F.SmoothedLowerReadoutBoundary i a ha L) :=
  F.patchReadoutImmersion (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

@[simp] theorem smoothedLowerReadoutImmersion_map
    (x : F.SmoothedLowerReadoutSource i a ha L) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).map x = x.val := rfl

/-- Literal equality of the physical source range with the selected readout. -/
theorem smoothedLowerReadoutImmersion_range :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    range (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).map =
      F.smoothedLowerComplement i (closedBall F.outerBallCenter L) (2*a) (by positivity) :=
  F.patchReadoutImmersion_range (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

def smoothedLowerReadoutHomeomorph :
    F.SmoothedLowerReadoutSource i a ha L ≃ₜ
      F.smoothedLowerComplement i (closedBall F.outerBallCenter L) (2*a) (by positivity) :=
  F.patchReadoutHomeomorph (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ) ha haR hL hdepth hcover

@[simp] theorem smoothedLowerReadoutHomeomorph_apply
    (x : F.SmoothedLowerReadoutSource i a ha L) :
    (F.smoothedLowerReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover x).val = x.val := rfl

include htame hΓ haR hL hdepth hcover in
theorem compactSpace_smoothedLowerReadoutSource :
    CompactSpace (F.SmoothedLowerReadoutSource i a ha L) := by
  let : CompactSpace (F.smoothedLowerComplement i (closedBall F.outerBallCenter L)
      (2*a) (by positivity)) := isCompact_iff_compactSpace.mp
    (F.isCompact_smoothedLowerComplement i (closedBall F.outerBallCenter L)
      (2*a) (by positivity) (isCompact_closedBall _ _))
  exact (F.smoothedLowerReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover).symm.compactSpace

/-- The genuine smooth readout source maps to its actual occurrence in the
already constructed topological doubled source. -/
def smoothedLowerReadoutIntoDouble (x : F.SmoothedLowerReadoutSource i a ha L) :
    F.SmoothedDoubleSource i (closedBall F.outerBallCenter L) a ha :=
  F.smoothedRightReadout i (closedBall F.outerBallCenter L) ha
    (F.smoothedLowerReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover x)

@[simp] theorem smoothedLowerReadoutIntoDouble_physical
    (x : F.SmoothedLowerReadoutSource i a ha L) :
    F.smoothedDoublePhysical i (closedBall F.outerBallCenter L) a ha
      (F.smoothedLowerReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover x) = x.val := rfl

theorem smoothedLowerReadoutIntoDouble_isClosedEmbedding :
    IsClosedEmbedding (F.smoothedLowerReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover) :=
  (F.smoothedRightReadout_isClosedEmbedding i (closedBall F.outerBallCenter L) ha
    (isCompact_closedBall _ _)).comp
      (F.smoothedLowerReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover).isClosedEmbedding

end ActualReadouts

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``patchReadoutFunction,
      ``PatchReadoutSource,
      ``PatchReadoutBoundary,
      ``patchReadout_hole_subset_outerBall,
      ``patchReadoutSourceChartedSpace,
      ``patchReadoutBoundaryChartedSpace,
      ``patchReadout_source_isManifold,
      ``patchReadout_boundary_isManifold,
      ``patchReadoutImmersion,
      ``patchReadout_sublevel_eq_complement,
      ``patchReadoutHomeomorph,
      ``patchReadoutHomeomorph_apply,
      ``patchReadoutImmersion_range,
      ``SmoothedUpperReadoutSource,
      ``SmoothedUpperReadoutBoundary,
      ``smoothedUpperReadoutSourceChartedSpace,
      ``smoothedUpperReadoutBoundaryChartedSpace,
      ``smoothedUpperReadout_source_isManifold,
      ``smoothedUpperReadout_boundary_isManifold,
      ``smoothedUpperReadoutImmersion,
      ``smoothedUpperReadoutImmersion_range,
      ``smoothedUpperReadoutImmersion_map,
      ``compactSpace_smoothedUpperReadoutSource,
      ``smoothedUpperReadoutHomeomorph,
      ``smoothedUpperReadoutHomeomorph_apply,
      ``smoothedUpperReadoutIntoDouble,
      ``smoothedUpperReadoutIntoDouble_physical,
      ``smoothedUpperReadoutIntoDouble_isClosedEmbedding,
      ``SmoothedLowerReadoutSource,
      ``SmoothedLowerReadoutBoundary,
      ``smoothedLowerReadoutSourceChartedSpace,
      ``smoothedLowerReadoutBoundaryChartedSpace,
      ``smoothedLowerReadout_source_isManifold,
      ``smoothedLowerReadout_boundary_isManifold,
      ``smoothedLowerReadoutImmersion,
      ``smoothedLowerReadoutImmersion_range,
      ``smoothedLowerReadoutImmersion_map,
      ``compactSpace_smoothedLowerReadoutSource,
      ``smoothedLowerReadoutHomeomorph,
      ``smoothedLowerReadoutHomeomorph_apply,
      ``smoothedLowerReadoutIntoDouble,
      ``smoothedLowerReadoutIntoDouble_physical,
      ``smoothedLowerReadoutIntoDouble_isClosedEmbedding] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
