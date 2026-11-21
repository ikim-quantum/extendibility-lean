import ExtendibilityPaper.Geometry.RoundTerminalPath
import ExtendibilityPaper.Geometry.SmoothDiskReadoutReferenceRoundPath

/-! # Native round-terminal paths for both literal readouts

The actual ambient round endpoint constructs its source reparameterization.
Appending the native width path produces a genuine terminal package at the
common tame radius. A single sufficiently large outer ball works for both
readouts and any prescribed nonnegative collar margin.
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

/-- Every sufficiently large actual upper readout admits a native round
terminal path with its original common-scale reference and full closed collar. -/
theorem smoothedUpperReadoutReferenceCommonScale_terminalPaths :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      4*regularCompatibleTameRadius d a < L ∧
      ∀ (hL : 0 < L) (depth : ℝ) (hdepth : 0 ≤ depth)
        (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
        (hmargin : a/256 ≤ depth) (hscale : 4*regularCompatibleTameRadius d a ≤ L),
        letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
        Nonempty (RoundTerminalPath
          (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin)
          F.outerBallCenter L (regularCompatibleTameRadius_pos d ha) hscale) := by
  obtain ⟨H,_hH,_hHi,_hzero,hclosed,_hopen,L₀,hL₀,hall⟩ :=
    F.smoothedUpperReadoutReferenceCommonScale_roundPaths i htame hΓ ha haR
  refine ⟨L₀,hL₀,?_⟩
  intro L hLL
  obtain ⟨hfix,hQL,hpath⟩ := hall L hLL
  refine ⟨hQL,?_⟩
  intro hL depth hdepth hcover hmargin hscale
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let ref := F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
  obtain ⟨q₁,γ,hq₁,_hγ⟩ := hpath hL depth hdepth hcover hmargin
  obtain ⟨e,he,p,hp,⟨κ⟩,_hcollar⟩ :=
    SmoothRoundTerminalWidthPath.exists_native_terminal_path_of_round_endpoint H
      (patchReadoutFunction (F.upperPatch i) a ha)
      (QuarterNeighborhood.contDiff_definingFunction (F.upperPatch i) (2*a) (by positivity))
      (regularCompatibleTameRadius_pos d ha) hL hscale
      (F.patchReadout_hole_subset_outerBall (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
        (F.upperPatch_subset_image i) ha hdepth hcover)
      (fun z hz => QuarterNeighborhood.boundary_regular (F.isCompact_upperPatch i) R
        (F.upperPatch_hasReach i htame hΓ) (by positivity : 0 < 2*a) (by linarith) ⟨z,hz⟩)
      hfix hclosed ref q₁ hq₁ γ
  exact ⟨⟨e,he,p,hp,κ⟩⟩

/-- Every sufficiently large actual lower readout admits a native round
terminal path with its original common-scale reference and full closed collar. -/
theorem smoothedLowerReadoutReferenceCommonScale_terminalPaths :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      4*regularCompatibleTameRadius d a < L ∧
      ∀ (hL : 0 < L) (depth : ℝ) (hdepth : 0 ≤ depth)
        (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
        (hmargin : a/256 ≤ depth) (hscale : 4*regularCompatibleTameRadius d a ≤ L),
        letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
        letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
        Nonempty (RoundTerminalPath
          (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin)
          F.outerBallCenter L (regularCompatibleTameRadius_pos d ha) hscale) := by
  obtain ⟨H,_hH,_hHi,_hzero,hclosed,_hopen,L₀,hL₀,hall⟩ :=
    F.smoothedLowerReadoutReferenceCommonScale_roundPaths i htame hΓ ha haR
  refine ⟨L₀,hL₀,?_⟩
  intro L hLL
  obtain ⟨hfix,hQL,hpath⟩ := hall L hLL
  refine ⟨hQL,?_⟩
  intro hL depth hdepth hcover hmargin hscale
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let ref := F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
  obtain ⟨q₁,γ,hq₁,_hγ⟩ := hpath hL depth hdepth hcover hmargin
  obtain ⟨e,he,p,hp,⟨κ⟩,_hcollar⟩ :=
    SmoothRoundTerminalWidthPath.exists_native_terminal_path_of_round_endpoint H
      (patchReadoutFunction (F.lowerPatch i) a ha)
      (QuarterNeighborhood.contDiff_definingFunction (F.lowerPatch i) (2*a) (by positivity))
      (regularCompatibleTameRadius_pos d ha) hL hscale
      (F.patchReadout_hole_subset_outerBall (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
        (F.lowerPatch_subset_image i) ha hdepth hcover)
      (fun z hz => QuarterNeighborhood.boundary_regular (F.isCompact_lowerPatch i) R
        (F.lowerPatch_hasReach i htame hΓ) (by positivity : 0 < 2*a) (by linarith) ⟨z,hz⟩)
      hfix hclosed ref q₁ hq₁ γ
  exact ⟨⟨e,he,p,hp,κ⟩⟩

/-- A single actual outer ball supplies both terminal paths, an arbitrary
prescribed collar margin, and any additional lower bound on the outer radius. -/
theorem exists_readout_roundTerminalPaths (depth : ℝ) (hdepth : 0 ≤ depth)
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
        Nonempty (RoundTerminalPath
          (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin)
          F.outerBallCenter L (regularCompatibleTameRadius_pos d ha) hscale) ∧
        Nonempty (RoundTerminalPath
          (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin)
          F.outerBallCenter L (regularCompatibleTameRadius_pos d ha) hscale) := by
  obtain ⟨Lu,_hLu,hup⟩ := F.smoothedUpperReadoutReferenceCommonScale_terminalPaths i htame hΓ ha haR
  obtain ⟨Ll,_hLl,hlo⟩ := F.smoothedLowerReadoutReferenceCommonScale_terminalPaths i htame hΓ ha haR
  obtain ⟨Lc,hLc,hdepthLc,hcoverc,_hsphere,_hne,_hcompact⟩ :=
    F.exists_outerBall_with_margin (a := 2*a) (by positivity) hdepth
  let L := max Lc (max Lmin (max Lu Ll))
  have hLcL : Lc ≤ L := le_max_left _ _
  have hLmin : Lmin ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLuL : Lu ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hLlL : Ll ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL : 0 < L := hLc.trans_le hLcL
  have hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth) :=
    hcoverc.trans (ball_subset_ball (sub_le_sub_right hLcL depth))
  have hscale : 4*regularCompatibleTameRadius d a ≤ L := (hup L hLuL).1.le
  refine ⟨L,hL,hLmin,hdepthLc.trans_le hLcL,hcover,hscale,?_⟩
  exact ⟨(hup L hLuL).2 hL depth hdepth hcover hmargin hscale,
    (hlo L hLlL).2 hL depth hdepth hcover hmargin hscale⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReferenceCommonScale_terminalPaths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReferenceCommonScale_terminalPaths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_readout_roundTerminalPaths] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
