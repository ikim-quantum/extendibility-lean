import ExtendibilityPaper.Geometry.TameGrowthCoordinateTent
import ExtendibilityPaper.Geometry.TameGrowthBoundaryMetric

/-!
# Coordinate tents are Lipschitz for the finite source metric

The tent's intrinsic Lipschitz bound is compatible with truncating source
distance at a scale `R`: its values lie in `[0,s]`, so its oscillation is
also at most `s ≤ R`. The two estimates bound the oscillation by the minimum
of the intrinsic distance and the truncation scale.
-/

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {r s R : ℝ}

omit [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N] in
/-- The oscillation of a coordinate tent is at most its height. -/
theorem coordinateTent_dist_le_radius
    (g : f.LocalBoundaryGraph normal y r) (hs : 0 ≤ s) (hsr : s < r) (x z : N) :
    dist (g.coordinateTent s x) (g.coordinateTent s z) ≤ s := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor <;>
    linarith [g.coordinateTent_nonneg hsr x, g.coordinateTent_nonneg hsr z,
      g.coordinateTent_le hs x, g.coordinateTent_le hs z]

/-- Coordinate tents remain one-Lipschitz for the capped finite metric
used in the boundary net and partition constructions. -/
theorem coordinateTent_boundaryMetric_lipschitzWith
    (g : f.LocalBoundaryGraph normal y r) (hR : 0 < R)
    (hs : 0 ≤ s) (hsr : s < r) (hsR : s ≤ R) :
    letI : MetricSpace N := f.boundaryMetric R hR
    LipschitzWith 1 (g.coordinateTent s) := by
  let : MetricSpace N := f.boundaryMetric R hR
  apply LipschitzWith.of_dist_le_mul
  intro x z
  simp only [NNReal.coe_one, one_mul]
  rw [f.boundaryMetric_dist]
  have hcap : edist (g.coordinateTent s x) (g.coordinateTent s z) ≤ ENNReal.ofReal R := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal ((g.coordinateTent_dist_le_radius hs hsr x z).trans hsR)
  have hmin := le_min hcap (g.coordinateTent_edist_le hsr x z)
  have hfinite : min (ENNReal.ofReal R) (f.boundaryEDist x z) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono hfinite hmin

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.coordinateTent_boundaryMetric_lipschitzWith] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
