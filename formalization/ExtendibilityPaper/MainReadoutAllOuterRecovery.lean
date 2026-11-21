import ExtendibilityPaper.Geometry.SmoothDiskReadoutAllOuterTerminalPaths
import ExtendibilityPaper.MainRoundTerminalPathRecovery

/-! # Recovery for both literal readouts at every sufficiently large outer radius

Starting from the original tame embedded disk and equator, a threshold is
chosen before every later prescribed outer radius. At exactly that radius,
both actual round-terminal paths and one finite guard are constructed before
all microscopic radii and finite quantum data. Each original readout is
recovered from its full closed common-scale collar by a single channel for
all correlated spectators. The original smoothing kernels and sources are
retained, and the scale bound is the existing dimension-dependent main bound.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open MicroRecipe TameRelativeStateFamily
universe u uA
variable {d : ℕ} [NeZero d]
variable (F : SmoothDiskEmbedding d) (i : Fin d) {R a : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4)

/-- Every outer radius above one geometric threshold admits both literal
readout recoveries at that exact radius. The common guard and actual paths
precede all finite quantum data and both microscopic radii. -/
theorem exists_all_outer_guarded_readout_recovery (depth : ℝ) (hdepth : 0≤depth)
    (hmargin : a/256≤depth) :
    ∃ Lthreshold : ℝ, 0<Lthreshold ∧ ∀ L : ℝ, Lthreshold≤L →
      ∃ G : ℝ, ∃ hL : 0<L, 0<G ∧ depth<L ∧
      ∃ hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth),
        closedBall F.outerBallCenter L⊆closedBall 0 G ∧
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
        ∀ (H : AmbientSpinSystem.{0,u} (Ambient d))
          (V : Set (Ambient d)) (hV : Bornology.IsBounded V) (σ : H.RegionState V hV)
          (r : ℝ) (hr : 0<r)
          (hscale : r≤(MainScales.constants d).macroscopic*regularCompatibleTameRadius d a)
          (micro : ℝ) (_hmicro : 0<micro)
          (_hsmall : micro≤(MainScales.constants d).microscopic*r),
          closedBall 0 G⊆V →
          FiniteSource.IsExtendible hV σ (standardScheduledConfigurations d micro r) →
          HasFixedCollarRecovery.{u,uA}
            (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin)
            (BallDataOn.ofFiniteState (H:=H) (R:=regularCompatibleTameRadius d a) hV σ)
            hr (MainScales.constants_working_width_lt hr hscale)
            (MainScales.constants_reference_le_data hr hscale) ∧
          HasFixedCollarRecovery.{u,uA}
            (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin)
            (BallDataOn.ofFiniteState (H:=H) (R:=regularCompatibleTameRadius d a) hV σ)
            hr (MainScales.constants_working_width_lt hr hscale)
            (MainScales.constants_reference_le_data hr hscale) := by
  obtain ⟨Lthreshold,hthreshold,hall⟩ :=
    F.exists_all_outer_readout_roundTerminalPaths i htame hΓ ha haR depth hdepth hmargin
  refine ⟨Lthreshold,hthreshold,?_⟩
  intro L hlarge
  obtain ⟨hL,hdepthL,hcover,hscale,hpaths⟩ := hall L hlarge
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  obtain ⟨WU,WL,_hcollarU,_hcollarL⟩ := hpaths
  let G := max WU.guard.radius WL.guard.radius
  have hGU : WU.guard.radius≤G := le_max_left _ _
  have hGL : WL.guard.radius≤G := le_max_right _ _
  have hG : 0<G := WU.guard.radius_pos.trans_le hGU
  have hball : closedBall F.outerBallCenter L⊆closedBall 0 G :=
    WU.guard.support_subset.trans (closedBall_subset_closedBall hGU)
  refine ⟨G,hL,hG,hdepthL,hcover,hball,?_⟩
  intro H V hV σ r hr hmain micro hmicro hsmall hguard hσ
  exact ⟨
    WU.hasFixedCollarRecovery hr
      ((closedBall_subset_closedBall hGU).trans hguard) H hV σ hmicro hsmall hσ hmain,
    WL.hasFixedCollarRecovery hr
      ((closedBall_subset_closedBall hGL).trans hguard) H hV σ hmicro hsmall hσ hmain⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_all_outer_guarded_readout_recovery
  unless (←getEnv).contains decl do
    throwError "Missing audited declaration {decl}"
  for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
