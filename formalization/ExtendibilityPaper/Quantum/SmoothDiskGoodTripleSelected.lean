import ExtendibilityPaper.Quantum.SmoothDiskOriginalSourceCopyGeometry
import ExtendibilityPaper.Geometry.SmoothDiskSelectedReadoutWindow
import ExtendibilityPaper.Geometry.SmoothDiskReadoutReferenceScale

/-! # Actual selected readouts lie in the visible compatible host

Both completed embeddings use the unchanged native source and outer ball.
The physical selected witness stays in that closed ball; the host completion's
radial clamp therefore has depth zero. No witness or containment certificate
is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SmoothDiskGoodTripleSelected
open Geometry Geometry.SmoothDiskEmbedding Geometry.WorkingCollar TameStateFamily ImmersedConstraints
open SmoothDiskCompletedSource SmoothDiskCompletedSourceCopies
universe u
variable {d:ℕ} [NeZero d] (H:AmbientSpinSystem.{0,u} (Ambient d))
  (F:SmoothDiskEmbedding d) (i:Fin d)
variable {R a L depth r:ℝ} (htame:F.IsTameBoundary R)
  (hΓ:HasReach (F.equator i) R) (ha:0<a) (haR:a≤R/4) (hL:0<L) (hdepth:0≤depth)
  (hcover:thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin:a/256≤depth) (hr:0<r)
  (hscale:r≤(MainScales.constants d).macroscopic*regularCompatibleTameRadius d a)
include ha haR in
private theorem half_bound : a≤R/2 := by linarith
local notation "ha₂" => half_bound ha haR
local notation "hw" => MainScales.constants_working_width_lt hr hscale
local notation "eU" => completedUpperSourceEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin (by positivity : 0≤8*r) hw
local notation "eD" => completedLowerSourceEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin (by positivity : 0≤8*r) hw
local notation "pU" => F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin
local notation "pD" => F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin

/-- The entire actual selected upper witness lands at depth zero in the host. -/
theorem selectedUpper_visible :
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
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
    (eU).map '' selectedWitnessRegion (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary (8*r) (F.smoothedUpperReadoutFixed (L:=L) i ha) (2*r) ⊆ visibleRegion (F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).boundary (8*r) := by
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
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_visibleRegion]
  change radialBallDepth F.outerBallCenter (L+0) ((pU).completedMap (8*r) z)=0
  have hreadout : r≤(MainScales.constants d).macroscopic*(a/512) :=
    hscale.trans (mul_le_mul_of_nonneg_left (regularCompatibleTameRadius_le_readoutScale d ha.le)
      (MainScales.constants d).macroscopic_pos.le)
  have hx : dist ((pU).completedMap (8*r) z) F.outerBallCenter≤L :=
    F.smoothedUpperReadoutPoint_selected_image_subset_window i htame hΓ ha haR hL hdepth
      hcover hmargin hr hreadout ⟨z,hz,rfl⟩
  change min 0 (L+0-dist ((pU).completedMap (8*r) z) F.outerBallCenter)=0
  exact min_eq_left (by linarith)

/-- The entire actual selected lower witness lands at depth zero in the host. -/
theorem selectedLower_visible :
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
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
    (eD).map '' selectedWitnessRegion (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary (8*r) (F.smoothedLowerReadoutFixed (L:=L) i ha) (2*r) ⊆ visibleRegion (F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).boundary (8*r) := by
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
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_visibleRegion]
  change radialBallDepth F.outerBallCenter (L+0) ((pD).completedMap (8*r) z)=0
  have hreadout : r≤(MainScales.constants d).macroscopic*(a/512) :=
    hscale.trans (mul_le_mul_of_nonneg_left (regularCompatibleTameRadius_le_readoutScale d ha.le)
      (MainScales.constants d).macroscopic_pos.le)
  have hx : dist ((pD).completedMap (8*r) z) F.outerBallCenter≤L :=
    F.smoothedLowerReadoutPoint_selected_image_subset_window i htame hΓ ha haR hL hdepth
      hcover hmargin hr hreadout ⟨z,hz,rfl⟩
  change min 0 (L+0-dist ((pD).completedMap (8*r) z) F.outerBallCenter)=0
  exact min_eq_left (by linarith)

end ExtendibilityPaper.SmoothDiskGoodTripleSelected
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SmoothDiskGoodTripleSelected.selectedUpper_visible,
      ``ExtendibilityPaper.SmoothDiskGoodTripleSelected.selectedLower_visible] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
