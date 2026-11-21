import ExtendibilityPaper.Geometry.SmoothDiskReadoutTerminalPaths
import ExtendibilityPaper.MainRoundTerminalPathRecovery

/-! # A common geometric guard for both literal readout paths

The two actual terminal paths, their outer ball, and one common finite guard
are selected before any microscopic scale, spin system, density or spectator.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d]
variable (F : SmoothDiskEmbedding d) (i : Fin d) {R a : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/4)

/-- A single outer radius and guard admit both actual readout terminal
paths. Every object in this conclusion depends only on the supplied geometry. -/
theorem exists_readout_guarded_roundTerminalPaths (depth : ℝ) (hdepth : 0 ≤ depth)
    (hmargin : a/256 ≤ depth) (Lmin : ℝ) :
    ∃ L : ℝ, ∃ hL : 0 < L, Lmin ≤ L ∧ depth < L ∧
      ∃ hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth),
      ∃ hscale : 4*regularCompatibleTameRadius d a ≤ L,
        letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
        ∃ WU : RoundTerminalPath
          (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin)
          F.outerBallCenter L (regularCompatibleTameRadius_pos d ha) hscale,
        ∃ WL : RoundTerminalPath
          (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin)
          F.outerBallCenter L (regularCompatibleTameRadius_pos d ha) hscale,
        ∃ G : ℝ, 0 < G ∧ WU.guard.radius ≤ G ∧ WL.guard.radius ≤ G ∧
          closedBall F.outerBallCenter L ⊆ closedBall 0 G := by
  obtain ⟨L,hL,hmin,hdepthL,hcover,hscale,hpaths⟩ :=
    F.exists_readout_roundTerminalPaths i htame hΓ ha haR depth hdepth hmargin Lmin
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  obtain ⟨⟨WU⟩,⟨WL⟩⟩ := hpaths
  refine ⟨L,hL,hmin,hdepthL,hcover,hscale,WU,WL,max WU.guard.radius WL.guard.radius,
    WU.guard.radius_pos.trans_le (le_max_left _ _),le_max_left _ _,le_max_right _ _,?_⟩
  exact WU.guard.support_subset.trans (closedBall_subset_closedBall (le_max_left _ _))

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_readout_guarded_roundTerminalPaths
  unless (← getEnv).contains decl do
    throwError "Missing audited declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
