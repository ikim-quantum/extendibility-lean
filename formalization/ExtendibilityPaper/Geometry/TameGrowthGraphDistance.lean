import ExtendibilityPaper.Geometry.TameGrowthUniformGraph
import ExtendibilityPaper.Geometry.TameGrowthSourceMetric

/-!
# Intrinsic distance bounds inside the actual uniform graph

A straight segment in the tangent parameter ball lifts to a smooth source
path. The quarter-normal-cap estimate bounds its ambient speed by twice
the parameter speed. The source distance is bounded by this path length.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]

/-- Intrinsic distance on the source graph is at most twice parameter distance.
This is a source path-length bound, so ambient self-intersections cause no
identification of source points. -/
theorem LocalBoundaryGraph.boundaryEDist_le_two_mul
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {r : ℝ}
    (g : f.LocalBoundaryGraph normal y r)
    {v w : normalHyperplane (normal.map y)}
    (hv : v ∈ Metric.ball (f.projectedBoundary normal y y) r)
    (hw : w ∈ Metric.ball (f.projectedBoundary normal y y) r) :
    f.boundaryEDist (g.map v) (g.map w) ≤ ENNReal.ofReal (2 * ‖w - v‖) := by
  let β : ℝ → normalHyperplane (normal.map y) := fun t ↦ v + t • (w - v)
  let curve : ℝ → N := g.map ∘ β
  have hmem : MapsTo β (Icc 0 1) (Metric.ball (f.projectedBoundary normal y y) r) := by
    intro t ht
    exact (convex_ball _ _).add_smul_sub_mem hv hw ht
  have hcontinuous : ContinuousOn curve (Icc 0 1) :=
    g.smooth.continuousOn.comp (by fun_prop) hmem
  have hcap : ∀ t ∈ Icc 0 1, ‖normal.map (curve t) - normal.map y‖ < 1 := by
    intro t ht
    exact (g.normal_variation (β t) (hmem ht)).trans_lt (by norm_num)
  have hprojected : ∀ t ∈ Icc 0 1,
      f.projectedBoundary normal y (curve t) = v + t • (w - v) := by
    intro t ht
    exact g.projection (β t) (hmem ht)
  have hsmooth := f.affineProjectedLift_contMDiffOn normal y v (w - v)
    hcontinuous hcap hprojected
  have hspeed : ∀ t ∈ Icc 0 1, ‖f.boundaryDerivative (curve t)
      ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 1) t) 1)‖ ≤ 2 * ‖w - v‖ := by
    intro t ht
    have hn : ‖normal.map (curve t) - normal.map y‖ ≤ (1 : ℝ) / 2 :=
      (g.normal_variation (β t) (hmem ht)).trans (by norm_num)
    have heq := f.affineProjectedLift_velocity normal y v (w - v)
      hcontinuous hcap hprojected ht (uniqueDiffOn_Icc zero_lt_one t ht)
    change f.projectedBoundaryDerivative normal y (curve t)
      ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 1) t) 1) = w - v at heq
    simpa only [heq] using f.boundaryDerivative_norm_le_two_mul_projected normal y (curve t) hn
      ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 1) t) 1)
  have hdist := f.boundaryEDist_le_of_ambientSpeed (hsmooth.of_le (by simp))
    zero_le_one (mul_nonneg (by norm_num) (norm_nonneg _)) hspeed
  simpa [curve, β] using hdist

/-- The source graph is two-Lipschitz for the intrinsic extended metric. -/
theorem LocalBoundaryGraph.source_lipschitzOnWith
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {r : ℝ}
    (g : f.LocalBoundaryGraph normal y r) :
    letI : EMetricSpace N := f.boundaryEMetricSpace
    LipschitzOnWith 2 g.map (Metric.ball (f.projectedBoundary normal y y) r) := by
  let : EMetricSpace N := f.boundaryEMetricSpace
  intro v hv w hw
  have h := g.boundaryEDist_le_two_mul hv hw
  simpa only [boundaryEDist, norm_sub_rev, ← dist_eq_norm, edist_dist,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.coe_ofNat] using h

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.boundaryEDist_le_two_mul,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.source_lipschitzOnWith] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
