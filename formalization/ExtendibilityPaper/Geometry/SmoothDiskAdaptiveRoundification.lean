import ExtendibilityPaper.Geometry.SmoothDiskAdaptiveStarBody
import ExtendibilityPaper.Geometry.SmoothChartStarRoundification
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyTransfer

/-! # Actual roundification of the adaptive smooth patch neighborhood

All inputs are the original disk, its normal tube, and patch reach. A width
threshold and a finer smoothing radius are constructed. The actual closed
and open smoothed holes then admit a smooth ambient isotopy to exactly
round balls, with a support radius chosen before the final ball size.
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
theorem exists_adaptive_patch_round_isotopy (hR : 0<R)
    (hreach : ∀ z∈thickening R
      (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1),
      ∃! q : Ambient d,
        q∈F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1 ∧
        dist z q=infDist z (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1)) :
    ∃ w₀>0, w₀≤R/8 ∧ ∀ w, 0<w → w≤w₀ → ∀ ρ, 0<ρ →
      ∃ (η : ℝ) (hη : 0<η), η≤ρ ∧ η≤w/64 ∧
        SmoothRoundIsotopy.Roundifiable
          (smoothDistanceSublevel
            (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) w η hη)
          {z | smoothDistance
            (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) η hη z<w}
          (F.stereographicBoundaryParam n hn 0) := by
  obtain ⟨w₀,hw₀,hw₀R,hstar⟩ :=
    F.exists_adaptive_normalChart_starBody normal n hn hc hTube hR hreach
  refine ⟨w₀,hw₀,hw₀R,?_⟩
  intro w hw hww ρ hρ
  obtain ⟨η,hη,hηρ,hηw,hf,hcompact,h0,hzero,hrad,hdouble,hclosed,hopen⟩ :=
    hstar w hw hww ρ hρ
  have hround := SmoothChartStarRoundification.exists_round_isotopy
    (F.ambientNormalChart normal n hn hc hTube)
    (F.contDiff_ambientNormalChart normal n hn hc hTube).contDiffOn
    (F.contDiffOn_ambientNormalChart_symm normal n hn hc hTube)
    h0 (F.bijective_fderiv_ambientNormalChart_zero normal n hn hc hTube hR)
    hf hcompact hzero hrad hdouble
  rw [hclosed,hopen,F.ambientNormalChart_zero normal n hn hc hTube] at hround
  exact ⟨η,hη,hηρ,hηw,hround⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_adaptive_patch_round_isotopy
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
