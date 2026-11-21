import ExtendibilityPaper.MainReadoutRoundTerminalGuard

/-! # Recovery for the literal upper and lower readouts

Starting from the original tame embedded disk and equator, the outer ball,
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

/-- One common finite guard suffices for recovery of both literal readouts.
All geometric objects are chosen before the source state and radii. -/
theorem exists_guarded_readout_recovery (depth : ℝ) (hdepth : 0≤depth)
    (hmargin : a/256≤depth) (Lmin : ℝ) :
    ∃ L G : ℝ, ∃ hL : 0<L, 0<G ∧ Lmin≤L ∧ depth<L ∧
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
  obtain ⟨L,hL,hmin,hdepthL,hcover,hscale,hpaths⟩ :=
    F.exists_readout_guarded_roundTerminalPaths i htame hΓ ha haR depth hdepth hmargin Lmin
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
  obtain ⟨WU,WL,G,hG,hGU,hGL,hball⟩ := hpaths
  refine ⟨L,G,hL,hG,hmin,hdepthL,hcover,hball,?_⟩
  intro H V hV σ r hr hmain micro hmicro hsmall hguard hσ
  exact ⟨
    WU.hasFixedCollarRecovery hr
      ((closedBall_subset_closedBall hGU).trans hguard) H hV σ hmicro hsmall hσ hmain,
    WL.hasFixedCollarRecovery hr
      ((closedBall_subset_closedBall hGL).trans hguard) H hV σ hmicro hsmall hσ hmain⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_guarded_readout_recovery
  unless (←getEnv).contains decl do
    throwError "Missing audited declaration {decl}"
  for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
