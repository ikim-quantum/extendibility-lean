import ExtendibilityPaper.Quantum.SourceGoodTripleReadout
import ExtendibilityPaper.Quantum.SmoothDiskGoodTripleCollar
import ExtendibilityPaper.Quantum.SmoothDiskGoodTripleSelected
import ExtendibilityPaper.Quantum.SmoothDiskOriginalSourceCopyGeometry
import ExtendibilityPaper.Geometry.SmoothDiskReadoutReferenceScale
import ExtendibilityPaper.Geometry.SmoothDiskSelectedReadoutWindow

/-! # Actual native readout geometry for the smoothed good triple

All source embeddings, selected witness inclusions, complete closed collars,
physical injections and window bounds are derived from the literal smoothed
disk construction. The source manifolds and original smoothing are retained.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SmoothDiskGoodTripleReadoutGeometry
open Geometry Geometry.SmoothDiskEmbedding Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints SourceGoodTripleRecovery SmoothDiskCompletedSource
universe u
variable {d : ℕ} [NeZero d] (H : AmbientSpinSystem.{0,u} (Ambient d))
  (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth r : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/4)
  (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hr : 0<r)
  (hscale : r≤(MainScales.constants d).macroscopic*regularCompatibleTameRadius d a)
include ha haR in
private theorem half_bound : a≤R/2 := by linarith
include ha hscale in
omit [NeZero d] in
private theorem readout_scale : r≤(MainScales.constants d).macroscopic*(a/512) :=
  hscale.trans (mul_le_mul_of_nonneg_left
    (regularCompatibleTameRadius_le_readoutScale d ha.le)
    (MainScales.constants d).macroscopic_pos.le)
local notation "ha₂" => half_bound ha haR
local notation "hw" => MainScales.constants_working_width_lt hr hscale
local notation "FX" => F.regularCompatibleHostReference i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl

/-- The literal upper readout supplies every geometric hypothesis of the
single-readout recovery theorem, with no additional source assumptions. -/
def upperGeometry :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
    ReadoutGeometry H FX (Region.basePoint FX)
      (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin)
      hr hw (closedBall F.outerBallCenter L) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  exact {
    embedding := completedUpperSourceEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin
      (by positivity) hw
    isEmbedding := (completedUpperSourceEmbedding_isClosedEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin
      (by positivity) hw).isEmbedding
    visible := SmoothDiskOriginalSourceCopyGeometry.completedUpper_visible
      H F i htame hΓ ha haR hL hdepth hcover hmargin (by positivity) hw
    selected := (SmoothDiskGoodTripleSelected.selectedUpper_visible
      H F i htame hΓ ha haR hL hdepth hcover hmargin hr hscale).trans
        (visibleRegion_subset_selectedWitnessRegion _ _ _ _)
    collar := by
      have hx : (Region.collar FX (Region.basePoint FX)).region = (FX).collar.region :=
        congrArg ClosedFixedNormalCollar.region (Subsingleton.elim _ _)
      rw [hx]
      exact SmoothDiskGoodTripleCollar.upper_hostCollar
        H F i htame hΓ ha haR hL hdepth hcover hmargin (by positivity) hw
    physical_injective := F.smoothedUpperReadoutPoint_selected_injOn i htame hΓ ha haR hL hdepth hcover hmargin
      hr (readout_scale ha hscale)
    physical_window := F.smoothedUpperReadoutPoint_selected_image_subset_window i htame hΓ ha haR hL hdepth hcover hmargin
      hr (readout_scale ha hscale) }

/-- The literal lower readout supplies every geometric hypothesis of the
single-readout recovery theorem, with no additional source assumptions. -/
def lowerGeometry :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
    ReadoutGeometry H FX (Region.basePoint FX)
      (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin)
      hr hw (closedBall F.outerBallCenter L) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  exact {
    embedding := completedLowerSourceEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin
      (by positivity) hw
    isEmbedding := (completedLowerSourceEmbedding_isClosedEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin
      (by positivity) hw).isEmbedding
    visible := SmoothDiskOriginalSourceCopyGeometry.completedLower_visible
      H F i htame hΓ ha haR hL hdepth hcover hmargin (by positivity) hw
    selected := (SmoothDiskGoodTripleSelected.selectedLower_visible
      H F i htame hΓ ha haR hL hdepth hcover hmargin hr hscale).trans
        (visibleRegion_subset_selectedWitnessRegion _ _ _ _)
    collar := by
      have hx : (Region.collar FX (Region.basePoint FX)).region = (FX).collar.region :=
        congrArg ClosedFixedNormalCollar.region (Subsingleton.elim _ _)
      rw [hx]
      exact SmoothDiskGoodTripleCollar.lower_hostCollar
        H F i htame hΓ ha haR hL hdepth hcover hmargin (by positivity) hw
    physical_injective := F.smoothedLowerReadoutPoint_selected_injOn i htame hΓ ha haR hL hdepth hcover hmargin
      hr (readout_scale ha hscale)
    physical_window := F.smoothedLowerReadoutPoint_selected_image_subset_window i htame hΓ ha haR hL hdepth hcover hmargin
      hr (readout_scale ha hscale) }

end ExtendibilityPaper.SmoothDiskGoodTripleReadoutGeometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SmoothDiskGoodTripleReadoutGeometry.upperGeometry,
      ``ExtendibilityPaper.SmoothDiskGoodTripleReadoutGeometry.lowerGeometry] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
