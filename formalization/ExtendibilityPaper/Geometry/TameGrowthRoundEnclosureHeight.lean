import ExtendibilityPaper.Geometry.TameGrowthOffsetPerturbation

/-!
# Signed offset height from physical normal height

On the smaller actual graph disk, curvature keeps the varying normal's
component in the central normal direction at least 15/16. Decomposing
physical normal height then converts any bound on graph height into a
bound on the signed offset coordinate.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N}

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
@[simp] theorem graphHeight_base {s : ℝ} (g : f.LocalBoundaryGraph normal y s) :
    f.graphHeight normal y g.map (f.projectedBoundary normal y y) = 0 := by
  simp only [graphHeight,g.basepoint,sub_self,inner_zero_right]

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- The exact central-normal component of the actual physical offset. -/
theorem offsetMap_normalHeight_eq {s : ℝ} (g : f.LocalBoundaryGraph normal y s)
    (p : normalHyperplane (normal.map y) × ℝ) :
    inner ℝ (normal.map y) (g.offsetMap p - f.boundaryMap y) =
      f.graphHeight normal y g.map p.1 +
        p.2 * inner ℝ (normal.map y) (normal.map (g.map p.1)) := by
  simp only [offsetMap,graphHeight,inner_sub_right,inner_add_right,inner_smul_right]
  ring

/-- Curvature controls the actual normal's vertical component on the
radius-R/32 graph disk. -/
theorem normal_component_lower_bound {R : ℝ} (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {v : normalHyperplane (normal.map y)}
    (hv : v ∈ closedBall (f.projectedBoundary normal y y) (R/32)) :
    (15:ℝ)/16 ≤ inner ℝ (normal.map y) (normal.map (g.map v)) := by
  have hinner := abs_real_inner_le_norm (normal.map y) (normal.map (g.map v)-normal.map y)
  simp only [normal.norm_one,one_mul,inner_sub_right,real_inner_self_eq_norm_sq,
    normal.norm_one,one_pow] at hinner
  have herror := hinner.trans (g.normal_variation_small hc hR hv)
  linarith [(abs_le.mp herror).1]

/-- A general upper bound with the explicit inverse normal component 16/15.
No restriction on the signed height itself is needed for this estimate. -/
theorem offset_height_lt_of_graphHeight_bound {R : ℝ}
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {p : normalHyperplane (normal.map y) × ℝ} {bound error : ℝ}
    (hv : p.1 ∈ closedBall (f.projectedBoundary normal y y) (R/32))
    (hpos : 0 < bound+error)
    (hphysical : inner ℝ (normal.map y) (g.offsetMap p-f.boundaryMap y) < bound)
    (hgraph : |f.graphHeight normal y g.map p.1| ≤ error) :
    p.2 < (16/15:ℝ)*(bound+error) := by
  have hcomponent := g.normal_component_lower_bound hc hR hv
  rw [g.offsetMap_normalHeight_eq] at hphysical
  by_cases ht : p.2 < 0
  · exact ht.trans (mul_pos (by norm_num) hpos)
  · have hprod := mul_le_mul_of_nonneg_left hcomponent (le_of_not_gt ht)
    nlinarith [(abs_le.mp hgraph).1]

/-- A quarter-radius graph-height error leaves strict room below twice
the reference radius in the actual signed normal coordinate. -/
theorem offset_height_lt_two_mul {R r : ℝ}
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (hr : 0 < r)
    {p : normalHyperplane (normal.map y) × ℝ}
    (hp : p ∈ closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32))
    (hphysical : inner ℝ (normal.map y) (g.offsetMap p-f.boundaryMap y) < r)
    (hgraph : |f.graphHeight normal y g.map p.1 -
      f.graphHeight normal y g.map (f.projectedBoundary normal y y)| ≤ r/4) :
    p.2 < 2*r := by
  rw [g.graphHeight_base,sub_zero] at hgraph
  have h := g.offset_height_lt_of_graphHeight_bound hc hR hp.1
    (by linarith : 0 < r+r/4) hphysical hgraph
  linarith

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetMap_normalHeight_eq,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.normal_component_lower_bound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offset_height_lt_of_graphHeight_bound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offset_height_lt_two_mul] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
