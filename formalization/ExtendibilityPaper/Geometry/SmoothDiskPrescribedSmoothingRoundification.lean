import ExtendibilityPaper.Geometry.SmoothDiskRoundificationAllWidths
import ExtendibilityPaper.Geometry.SmoothDistanceKernelSublevel

/-! # Roundification with the prescribed original smoothing kernel

An internal finer reference is constructed and rounded. The actual smooth
kernel-comparison isotopy transfers this result back to the prescribed
kernel. Both the requested width and the original smoothing radius remain
unchanged in the conclusion.
-/
noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

include hc hTube in
theorem patch_smoothDistance_roundifiable (hR : 0<R)
    (hreach : ∀ z∈thickening R
      (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1),
      ∃! q : Ambient d,
        q∈F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1 ∧
        dist z q=infDist z (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1))
    {w σ : ℝ} (hw : 0<w) (hwR : w≤R/8) (hσ : 0<σ) (hσw : σ≤w/1024) :
    SmoothRoundIsotopy.Roundifiable
      (smoothDistanceSublevel
        (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) w σ hσ)
      {z | smoothDistance
        (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) σ hσ z<w}
      (F.stereographicBoundaryParam n hn 0) := by
  obtain ⟨η,hη,hησ,_,hround⟩ :=
    F.exists_patch_round_isotopy_at_width normal n hn hc hTube hR hreach hw hwR
      (σ/32) (by positivity)
  exact SmoothDistanceKernel.roundifiable
    ((isCompact_closedBall (0:normalHyperplane n) 1).image
      (F.contDiff_stereographicBoundaryParam n hn).continuous)
    ⟨F.stereographicBoundaryParam n hn 0,0,by simp,rfl⟩ R hreach
    hw hwR hσ hσw hη hησ hround

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patch_smoothDistance_roundifiable
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
