import ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement
import ExtendibilityPaper.Geometry.SmoothDiskReadoutManifolds

/-!
# Exact outer enlargement of the native smoothed readouts

Both source and boundary equivalences use the existing native smooth
structures. Their physical formula is the very same confined outer
enlargement used for the host. The half-scale holes stay fixed; only the
outer enclosure changes from L to sL.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- Trapping of the actual smoothed half-scale hole puts it in the fixed
core of the ambient enlargement. -/
theorem patchReadout_hole_subset_enlargement_core
    {S : Set (Ambient d)} (hS : IsCompact S) (hne : S.Nonempty) (hSI : S⊆F.image)
    {a A : ℝ} (ha : 0<a)
    (hcore : thickening (2*a) F.image⊆closedBall F.outerBallCenter A) :
    {z | patchReadoutFunction S a ha z≤2*a/4} ⊆ closedBall F.outerBallCenter A := by
  have hs := (QuarterNeighborhood.region_trapping hS hne (2*a) (by positivity)).2
  have ht : cthickening (2*a/4+2*a/4096) S⊆thickening (2*a) S :=
    cthickening_subset_thickening' (by positivity) (by linarith) _
  exact (hs.trans ht).trans ((thickening_subset_of_subset _ hSI).trans hcore)

theorem readout_outerEnlargement_cover {a L depth s : ℝ} (hL : 0<L) (hs : 1≤s)
    (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth)) :
    thickening (2*a) F.image⊆ball F.outerBallCenter (s*L-depth) :=
  hcover.trans (ball_subset_ball (by nlinarith))

variable (i : Fin d) {R a L depth A s : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hA : 0<A) (hs : 1≤s) (hAL : 2*A≤L)
  (hcore : thickening (2*a) F.image⊆closedBall F.outerBallCenter A)

local notation "hT" => (mul_pos (zero_lt_one.trans_le hs) hL)
local notation "hcoverT" => F.readout_outerEnlargement_cover hL hs hcover
local notation "J" => ConfinedOuterEnlargement.enlargement F.outerBallCenter hA hs

/-- The upper native source and its actual two-component boundary are
smoothly reparametrized by the constructed outer enlargement. -/
def smoothedUpperReadoutOuterReparametrization :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    SmoothBoundaryReparametrization
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hT hdepth hcoverT).boundary :=
  SmoothHoledBallOuterEnlargement.boundaryReparametrization hA hs hAL
    (F.patchReadout_hole_subset_enlargement_core (F.isCompact_upperPatch i)
      (F.upperPatch_nonempty i) (F.upperPatch_subset_image i) ha hcore)
    (QuarterNeighborhood.contDiff_definingFunction (F.upperPatch i) (2*a) (by positivity))
    (QuarterNeighborhood.boundary_regular (F.isCompact_upperPatch i) R
      (F.upperPatch_hasReach i htame hΓ) (by positivity) (by linarith))

/-- The lower native source uses exactly the same ambient enlargement. -/
def smoothedLowerReadoutOuterReparametrization :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    SmoothBoundaryReparametrization
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hT hdepth hcoverT).boundary :=
  SmoothHoledBallOuterEnlargement.boundaryReparametrization hA hs hAL
    (F.patchReadout_hole_subset_enlargement_core (F.isCompact_lowerPatch i)
      (F.lowerPatch_nonempty i) (F.lowerPatch_subset_image i) ha hcore)
    (QuarterNeighborhood.contDiff_definingFunction (F.lowerPatch i) (2*a) (by positivity))
    (QuarterNeighborhood.boundary_regular (F.isCompact_lowerPatch i) R
      (F.lowerPatch_hasReach i htame hΓ) (by positivity) (by linarith))

@[simp] theorem smoothedUpperReadoutOuterReparametrization_source_val
    (x : F.SmoothedUpperReadoutSource i a ha L) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    ((F.smoothedUpperReadoutOuterReparametrization i htame hΓ ha haR hL hdepth hcover hA hs hAL hcore).source x).val = J x.val := rfl

@[simp] theorem smoothedLowerReadoutOuterReparametrization_source_val
    (x : F.SmoothedLowerReadoutSource i a ha L) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    ((F.smoothedLowerReadoutOuterReparametrization i htame hΓ ha haR hL hdepth hcover hA hs hAL hcore).source x).val = J x.val := rfl

@[simp] theorem smoothedUpperReadoutOuterReparametrization_boundary_val
    (x : F.SmoothedUpperReadoutBoundary i a ha L) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    ((F.smoothedUpperReadoutOuterReparametrization i htame hΓ ha haR hL hdepth hcover hA hs hAL hcore).boundary x).val = J x.val := rfl

@[simp] theorem smoothedLowerReadoutOuterReparametrization_boundary_val
    (x : F.SmoothedLowerReadoutBoundary i a ha L) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    ((F.smoothedLowerReadoutOuterReparametrization i htame hΓ ha haR hL hdepth hcover hA hs hAL hcore).boundary x).val = J x.val := rfl

@[simp] theorem smoothedUpperReadoutOuterReparametrization_source_symm_val
    (x : F.SmoothedUpperReadoutSource i a ha (s*L)) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    ((F.smoothedUpperReadoutOuterReparametrization i htame hΓ ha haR hL hdepth hcover hA hs hAL hcore).source.symm x).val = (J).symm x.val := rfl

@[simp] theorem smoothedLowerReadoutOuterReparametrization_source_symm_val
    (x : F.SmoothedLowerReadoutSource i a ha (s*L)) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    ((F.smoothedLowerReadoutOuterReparametrization i htame hΓ ha haR hL hdepth hcover hA hs hAL hcore).source.symm x).val = (J).symm x.val := rfl

/-- Pulling the enlarged native immersion back to its original source is
literally ambient postcomposition by the host's enlargement. -/
theorem smoothedUpperReadoutOuterReparametrization_immersion :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    (F.smoothedUpperReadoutOuterReparametrization i htame hΓ ha haR hL hdepth hcover hA hs hAL hcore).immersedRegion
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hT hdepth hcoverT) =
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).postcompose J := rfl

theorem smoothedLowerReadoutOuterReparametrization_immersion :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hT hdepth hcoverT
    (F.smoothedLowerReadoutOuterReparametrization i htame hΓ ha haR hL hdepth hcover hA hs hAL hcore).immersedRegion
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hT hdepth hcoverT) =
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).postcompose J := rfl

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``patchReadout_hole_subset_enlargement_core,
    ``readout_outerEnlargement_cover,
    ``smoothedUpperReadoutOuterReparametrization,
    ``smoothedLowerReadoutOuterReparametrization,
    ``smoothedUpperReadoutOuterReparametrization_source_val,
    ``smoothedLowerReadoutOuterReparametrization_source_val,
    ``smoothedUpperReadoutOuterReparametrization_boundary_val,
    ``smoothedLowerReadoutOuterReparametrization_boundary_val,
    ``smoothedUpperReadoutOuterReparametrization_source_symm_val,
    ``smoothedLowerReadoutOuterReparametrization_source_symm_val,
    ``smoothedUpperReadoutOuterReparametrization_immersion,
    ``smoothedLowerReadoutOuterReparametrization_immersion] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
