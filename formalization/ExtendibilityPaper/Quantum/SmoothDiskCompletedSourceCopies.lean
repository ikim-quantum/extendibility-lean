import ExtendibilityPaper.Quantum.SmoothDiskCompletedSource
import ExtendibilityPaper.Quantum.SourceSubannulusCopyGeometry

/-! Concrete source embeddings of the full completed readouts into the genuine
working completion of the compatible host. No quantum state is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SmoothDiskCompletedSourceCopies
open Geometry Geometry.SmoothDiskEmbedding TameStateFamily ImmersedConstraints SmoothDiskCompletedSource
universe u
variable {d : ℕ} [NeZero d] (H : AmbientSpinSystem.{0,u} (Ambient d))
  (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b) (hbQ : b<regularCompatibleTameRadius d a)
include ha haR in
private theorem half_bound : a≤R/2 := by linarith
include ha hbQ in
omit [NeZero d] in
private theorem readout_width : b<a/512 := by
  have hh := regularCompatibleTameRadius_le_scale d a
  have hp := regularCompatibleTameRadius_pos d ha
  linarith
local notation "ha₂" => half_bound ha haR
local notation "hbr" => readout_width ha hbQ
local notation "host" => F.regularCompatibleHostPoint i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
local notation "eU" => completedUpperSourceEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ
local notation "eD" => completedLowerSourceEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ
local notation "pU" => F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin
local notation "pD" => F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin

theorem completed_sources_eq_on_G :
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
    ∀u v, (pU).completedMap b u=(pD).completedMap b v →
      (pU).completedMap b u∈closedBall F.outerBallCenter (L+b)\(F.configuration i a).support →
      (eU).map u=(eD).map v := by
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
  intro u v he hG
  apply congrArg (F.regularCompatibleEnlargedIntoOriginalCompletion i htame hΓ ha haR hL hcover hmargin hb)
  apply F.completedCompatibleReadouts_eq_of_shared i ha
    (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha)
    (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha)
    htame hΓ haR hL hdepth hcover hmargin hb hbr u v he
  exact F.surrounding_subset_compatibleHostSharedRegion i ha
    (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha)
    (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha) hG

theorem completed_sources_ne_on_C :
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
    ∀u v, (pU).completedMap b u=(pD).completedMap b v →
      (pU).completedMap b u∈(F.configuration i a).C →
      (eU).map u≠(eD).map v := by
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
  intro u v _he hC h
  have hn := (F.regularCompatibleEnlargedIntoOriginalCompletion_isClosedEmbedding i htame hΓ ha haR hL hcover hmargin hb).injective h
  have hh := (DoubledCompactSource.left_eq_right_iff
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb) _ _).mp hn
  exact (Set.disjoint_left.mp (F.configuration_C_disjoint_compatibleHostSharedRegion i) hC) hh.2

end ExtendibilityPaper.SmoothDiskCompletedSourceCopies
open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.SmoothDiskCompletedSourceCopies.completed_sources_eq_on_G,
    ``ExtendibilityPaper.SmoothDiskCompletedSourceCopies.completed_sources_ne_on_C] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
