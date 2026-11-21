import ExtendibilityPaper.Geometry.TameGrowthSourceMetric
import ExtendibilityPaper.Geometry.TameGrowthTruncatedMetric

/-!
# The finite metric used for boundary nets

We cap the intrinsic source distance at the curvature scale. The resulting
ordinary metric has the original source topology and exactly the same small
balls. This permits finite-net constructions without a connectedness
assumption and without identifying ambient self-intersections.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]

/-- A finite boundary metric, equal to intrinsic distance below scale `R`. -/
@[reducible]
def boundaryMetric (f : ImmersedRegion d M N) (R : ℝ) (hR : 0 < R) : MetricSpace N :=
  letI := f.boundaryEMetricSpace
  truncatedMetric ⟨R, hR.le⟩ hR

theorem boundaryMetric_topology (f : ImmersedRegion d M N) (R : ℝ) (hR : 0 < R) :
    (f.boundaryMetric R hR).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace N) := rfl

theorem boundaryMetric_dist (f : ImmersedRegion d M N) (R : ℝ) (hR : 0 < R) (x y : N) :
    @dist N (f.boundaryMetric R hR).toDist x y =
      (min (ENNReal.ofReal R) (f.boundaryEDist x y)).toReal := by
  let : EMetricSpace N := f.boundaryEMetricSpace
  let r : ℝ≥0 := ⟨R, hR.le⟩
  change (min (r : ℝ≥0∞) (f.boundaryEDist x y)).toReal = _
  rw [ENNReal.coe_nnreal_eq r]
  rfl

/-- Intrinsic upper bounds remain valid in the finite source metric. -/
theorem boundaryMetric_dist_le_of_boundaryEDist_le (f : ImmersedRegion d M N)
    (R : ℝ) (hR : 0 < R) {x y : N} {c : ℝ} (hc : 0 ≤ c)
    (h : f.boundaryEDist x y ≤ ENNReal.ofReal c) :
    @dist N (f.boundaryMetric R hR).toDist x y ≤ c := by
  rw [boundaryMetric_dist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_right _ _).trans h)).trans_eq
    (ENNReal.toReal_ofReal hc)

/-- Every ball of radius at most `R` is the actual intrinsic source ball. -/
theorem boundaryMetric_dist_lt_iff (f : ImmersedRegion d M N)
    (R : ℝ) (hR : 0 < R) {b : ℝ} (hb : 0 ≤ b) (hbR : b ≤ R) (x y : N) :
    @dist N (f.boundaryMetric R hR).toDist x y < b ↔
      f.boundaryEDist x y < ENNReal.ofReal b := by
  let : EMetricSpace N := f.boundaryEMetricSpace
  let r : ℝ≥0 := ⟨R, hR.le⟩
  let s : ℝ≥0 := ⟨b, hb⟩
  have h := truncatedMetric_dist_lt_iff (X := N) r s hR hbR x y
  rw [ENNReal.coe_nnreal_eq s] at h
  exact h

end ExtendibilityPaper.Geometry.ImmersedRegion
