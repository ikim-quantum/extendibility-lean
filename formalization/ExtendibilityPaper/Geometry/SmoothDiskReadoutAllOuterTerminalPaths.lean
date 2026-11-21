import ExtendibilityPaper.Geometry.SmoothDiskReadoutTerminalPaths

/-! # Readout terminal paths at every sufficiently large outer radius

One threshold works for both literal readouts and a prescribed collar depth.
The outer radius is supplied after that threshold, not chosen again by the
construction. Both full closed source collars retain their exact images.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameRelative
variable {d : ℕ} [NeZero d]
variable (F : SmoothDiskEmbedding d) (i : Fin d) {R a : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/4)

/-- Every supplied outer radius above one geometric threshold supports
both actual readout terminal paths and the prescribed complete collar margin. -/
theorem exists_all_outer_readout_roundTerminalPaths
    (depth : ℝ) (hdepth : 0 ≤ depth) (hmargin : a/256 ≤ depth) :
    ∃ Lthreshold : ℝ, 0 < Lthreshold ∧ ∀ L : ℝ, Lthreshold ≤ L →
      ∃ hL : 0 < L, depth < L ∧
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
        let refU := F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
        let refL := F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
        ∃ WU : RoundTerminalPath refU F.outerBallCenter L (regularCompatibleTameRadius_pos d ha) hscale,
        ∃ WL : RoundTerminalPath refL F.outerBallCenter L (regularCompatibleTameRadius_pos d ha) hscale,
          WU.reparam.source ''
            (Region.collar (RoundAnnulus.terminalReference d F.outerBallCenter L
              (regularCompatibleTameRadius d a) (regularCompatibleTameRadius_pos d ha) hscale)
              WU.initial).region = refU.collar.region ∧
          WL.reparam.source ''
            (Region.collar (RoundAnnulus.terminalReference d F.outerBallCenter L
              (regularCompatibleTameRadius d a) (regularCompatibleTameRadius_pos d ha) hscale)
              WL.initial).region = refL.collar.region := by
  obtain ⟨Lu,_hLu,hup⟩ := F.smoothedUpperReadoutReferenceCommonScale_terminalPaths i htame hΓ ha haR
  obtain ⟨Ll,_hLl,hlo⟩ := F.smoothedLowerReadoutReferenceCommonScale_terminalPaths i htame hΓ ha haR
  obtain ⟨Lc,hLc,hdepthLc,hcoverc,_hsphere,_hne,_hcompact⟩ :=
    F.exists_outerBall_with_margin (a := 2*a) (by positivity) hdepth
  let T := max Lc (max Lu Ll)
  refine ⟨T,hLc.trans_le (le_max_left _ _),?_⟩
  intro L hTL
  have hLcL : Lc ≤ L := (le_max_left _ _).trans hTL
  have hLuL : Lu ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hTL
  have hLlL : Ll ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hTL
  have hL : 0 < L := hLc.trans_le hLcL
  have hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth) :=
    hcoverc.trans (ball_subset_ball (sub_le_sub_right hLcL depth))
  have hscale : 4*regularCompatibleTameRadius d a ≤ L := (hup L hLuL).1.le
  refine ⟨hL,hdepthLc.trans_le hLcL,hcover,hscale,?_⟩
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  obtain ⟨WU⟩ := (hup L hLuL).2 hL depth hdepth hcover hmargin hscale
  obtain ⟨WL⟩ := (hlo L hLlL).2 hL depth hdepth hcover hmargin hscale
  exact ⟨WU,WL,WU.initial_collar_image _ _ _ _ _,WL.initial_collar_image _ _ _ _ _⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_all_outer_readout_roundTerminalPaths
  unless (← getEnv).contains decl do
    throwError "Missing audited declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
