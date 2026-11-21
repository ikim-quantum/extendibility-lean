import ExtendibilityPaper.Geometry.SmoothDiskAdaptiveRoundification
import ExtendibilityPaper.Geometry.SmoothDistanceLevelPropagation

/-! # Actual smooth patch roundification at every allowed width

Only an internal auxiliary level is chosen below the shape-dependent
threshold. Smooth level shifts return to the originally requested width,
so the public conclusion needs only the original reach-scale bound.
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
theorem exists_patch_round_isotopy_at_width (hR : 0<R)
    (hreach : ∀ z∈thickening R
      (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1),
      ∃! q : Ambient d,
        q∈F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1 ∧
        dist z q=infDist z (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1))
    {w : ℝ} (hw : 0<w) (hwR : w≤R/8) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ (η : ℝ) (hη : 0<η), η≤ρ ∧ η≤w/64 ∧
      SmoothRoundIsotopy.Roundifiable
        (smoothDistanceSublevel
          (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) w η hη)
        {z | smoothDistance
          (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) η hη z<w}
        (F.stereographicBoundaryParam n hn 0) := by
  obtain ⟨w₀,hw₀,_,hsmall⟩ :=
    F.exists_adaptive_patch_round_isotopy normal n hn hc hTube hR hreach
  let v := min w₀ (w/2)
  have hv : 0<v := lt_min hw₀ (half_pos hw)
  have hvw₀ : v≤w₀ := min_le_left _ _
  have hvw : v≤w := (min_le_right _ _).trans (half_le_self hw.le)
  let ρ₀ := min ρ (v/32768)
  have hρ₀ : 0<ρ₀ := lt_min hρ (by positivity)
  obtain ⟨η,hη,hηρ₀,_,hround⟩ := hsmall v hv hvw₀ ρ₀ hρ₀
  have hηρ : η≤ρ := hηρ₀.trans (min_le_left _ _)
  have hηv : η≤v/32768 := hηρ₀.trans (min_le_right _ _)
  refine ⟨η,hη,hηρ,by linarith,?_⟩
  exact SmoothDistanceLevelShift.roundifiable_of_le
    ((isCompact_closedBall (0:normalHyperplane n) 1).image
      (F.contDiff_stereographicBoundaryParam n hn).continuous)
    ⟨F.stereographicBoundaryParam n hn 0,0,by simp,rfl⟩ R hreach hv hvw hwR hη hηv hround

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_patch_round_isotopy_at_width
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
