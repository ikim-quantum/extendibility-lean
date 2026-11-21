import ExtendibilityPaper.Geometry.TameGrowthAdmissibleBall
import ExtendibilityPaper.Geometry.TameGrowthGraphDistance

/-!
# Intrinsic and vertical bounds on a physical-ball section

The inverse coordinate chart is two-Lipschitz, and the source graph has
intrinsic Lipschitz constant two. Thus the selected source branch has
intrinsic boundary constant four and signed-height constant two.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- The inverse chart followed by source placement has intrinsic boundary
constant four wherever both inverse horizontal coordinates lie in the graph. -/
theorem inverse_sourcePlacement_boundaryEDist_le_four_mul
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (z w : Ambient d)
    (hz : ((g.offsetCoordinateHomeomorph hc hR).symm z).1 ∈
      ball (f.projectedBoundary normal y y) (R/8))
    (hw : ((g.offsetCoordinateHomeomorph hc hR).symm w).1 ∈
      ball (f.projectedBoundary normal y y) (R/8)) :
    f.boundaryEDist
        (g.sourcePlacement ((g.offsetCoordinateHomeomorph hc hR).symm z)).1
        (g.sourcePlacement ((g.offsetCoordinateHomeomorph hc hR).symm w)).1 ≤
      ENNReal.ofReal (4 * dist z w) := by
  let e := g.offsetCoordinateHomeomorph hc hR
  have hd := (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR).dist_le_mul z w
  change dist (e.symm z) (e.symm w) ≤ (2 : ℝ) * dist z w at hd
  have hh : dist (e.symm z).1 (e.symm w).1 ≤ 2 * dist z w :=
    (le_max_left _ _).trans hd
  change f.boundaryEDist (g.map (e.symm z).1) (g.map (e.symm w).1) ≤ _
  apply (g.boundaryEDist_le_two_mul hz hw).trans
  apply ENNReal.ofReal_le_ofReal
  rw [norm_sub_rev, ← dist_eq_norm]
  linarith

omit [T3Space N] in
/-- The inverse chart's signed height has constant two on all physical
points; no horizontal graph-membership hypothesis is needed. -/
theorem inverse_sourcePlacement_height_dist_le_two_mul
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (z w : Ambient d) :
    |(g.sourcePlacement ((g.offsetCoordinateHomeomorph hc hR).symm z)).2 -
      (g.sourcePlacement ((g.offsetCoordinateHomeomorph hc hR).symm w)).2| ≤
      2 * dist z w := by
  have hd := (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR).dist_le_mul z w
  change dist ((g.offsetCoordinateHomeomorph hc hR).symm z)
    ((g.offsetCoordinateHomeomorph hc hR).symm w) ≤ (2 : ℝ) * dist z w at hd
  have hh := (le_max_right
    (dist ((g.offsetCoordinateHomeomorph hc hR).symm z).1
      ((g.offsetCoordinateHomeomorph hc hR).symm w).1)
    (dist ((g.offsetCoordinateHomeomorph hc hR).symm z).2
      ((g.offsetCoordinateHomeomorph hc hR).symm w).2)).trans hd
  simpa only [sourcePlacement, Real.dist_eq] using hh

/-- Pairwise intrinsic boundary distance on the actual selected branch.
Only the horizontal chart budget is needed for this estimate. -/
theorem sourceBallSection_boundaryEDist_le_four_mul
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {q : normalHyperplane (normal.map y) × ℝ} {rho s : ℝ}
    (hq : dist q.1 (f.projectedBoundary normal y y) ≤ s)
    (hsize : s+2*rho ≤ R/32)
    (z w : ball (g.offsetCoordinateHomeomorph hc hR q) rho) :
    f.boundaryEDist (g.sourceBallSection hc hR q rho z).1
      (g.sourceBallSection hc hR q rho w).1 ≤
      ENNReal.ofReal (4 * dist z.val w.val) := by
  let e := g.offsetCoordinateHomeomorph hc hR
  have hz : (e.symm z.val).1 ∈ ball (f.projectedBoundary normal y y) (R/8) := by
    have hz := (g.inverse_ball_coordinate_bounds hc hR hq (le_refl |q.2|) z.property).1
    change dist (e.symm z.val).1 (f.projectedBoundary normal y y) < R/8
    linarith
  have hw : (e.symm w.val).1 ∈ ball (f.projectedBoundary normal y y) (R/8) := by
    have hw := (g.inverse_ball_coordinate_bounds hc hR hq (le_refl |q.2|) w.property).1
    change dist (e.symm w.val).1 (f.projectedBoundary normal y y) < R/8
    linarith
  exact g.inverse_sourcePlacement_boundaryEDist_le_four_mul hc hR z.val w.val hz hw

omit [T3Space N] in
/-- Signed heights on the branch inherit the inverse chart's constant two. -/
theorem sourceBallSection_height_dist_le_two_mul
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (q : normalHyperplane (normal.map y) × ℝ) (rho : ℝ)
    (z w : ball (g.offsetCoordinateHomeomorph hc hR q) rho) :
    |(g.sourceBallSection hc hR q rho z).2 -
      (g.sourceBallSection hc hR q rho w).2| ≤ 2 * dist z.val w.val := by
  exact g.inverse_sourcePlacement_height_dist_le_two_mul hc hR z.val w.val

/-- Every pair of branch points has intrinsic boundary distance less than
eight physical radii and signed-height difference less than four radii. -/
theorem sourceBallSection_pairwise_bounds
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {q : normalHyperplane (normal.map y) × ℝ} {rho s : ℝ}
    (hq : dist q.1 (f.projectedBoundary normal y y) ≤ s)
    (hsize : s+2*rho ≤ R/32) (hrho : 0 < rho)
    (z w : ball (g.offsetCoordinateHomeomorph hc hR q) rho) :
    f.boundaryEDist (g.sourceBallSection hc hR q rho z).1
        (g.sourceBallSection hc hR q rho w).1 < ENNReal.ofReal (8*rho) ∧
      |(g.sourceBallSection hc hR q rho z).2 -
        (g.sourceBallSection hc hR q rho w).2| < 4*rho := by
  have hd : dist z.val w.val < 2*rho := by
    have ht := dist_triangle z.val (g.offsetCoordinateHomeomorph hc hR q) w.val
    have hz := z.property
    have hw := w.property
    rw [mem_ball] at hz hw
    rw [dist_comm (g.offsetCoordinateHomeomorph hc hR q) w.val] at ht
    linarith
  constructor
  · apply (g.sourceBallSection_boundaryEDist_le_four_mul hc hR hq hsize z w).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 8*rho)).mpr
    linarith
  · exact (g.sourceBallSection_height_dist_le_two_mul hc hR q rho z w).trans_lt
      (by linarith)

/-- The same diameter bounds anchored at any original source point in
the branch range. The anchor need not be the physical-ball center. -/
theorem sourceBallSection_range_pairwise_bounds
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {q : normalHyperplane (normal.map y) × ℝ} {rho s : ℝ}
    (hq : dist q.1 (f.projectedBoundary normal y y) ≤ s)
    (hsize : s+2*rho ≤ R/32) (hrho : 0 < rho)
    {p p₀ : N × ℝ}
    (hp : p ∈ Set.range (g.sourceBallSection hc hR q rho))
    (hp₀ : p₀ ∈ Set.range (g.sourceBallSection hc hR q rho)) :
    f.boundaryEDist p.1 p₀.1 < ENNReal.ofReal (8*rho) ∧ |p.2-p₀.2| < 4*rho := by
  obtain ⟨z,rfl⟩ := hp
  obtain ⟨w,rfl⟩ := hp₀
  exact g.sourceBallSection_pairwise_bounds hc hR hq hsize hrho z w

/-- With the full inverse-ball budgets, the pairwise estimates can be
written directly using physical evaluation of the original source points. -/
theorem sourceBallSection_range_physical_bounds
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {q : normalHyperplane (normal.map y) × ℝ} {rho s height : ℝ}
    (hq : dist q.1 (f.projectedBoundary normal y y) ≤ s) (ht : |q.2| ≤ height)
    (hsize : s+2*rho ≤ R/32) (hdepth : height+2*rho ≤ R/32)
    {p p₀ : N × ℝ}
    (hp : p ∈ Set.range (g.sourceBallSection hc hR q rho))
    (hp₀ : p₀ ∈ Set.range (g.sourceBallSection hc hR q rho)) :
    f.boundaryEDist p.1 p₀.1 ≤
        ENNReal.ofReal (4 * dist (f.sourceOffsetMap normal p) (f.sourceOffsetMap normal p₀)) ∧
      |p.2-p₀.2| ≤ 2 * dist (f.sourceOffsetMap normal p) (f.sourceOffsetMap normal p₀) := by
  obtain ⟨z,rfl⟩ := hp
  obtain ⟨w,rfl⟩ := hp₀
  rw [g.sourceBallSection_rightInverse hc hR hq ht hsize hdepth z,
    g.sourceBallSection_rightInverse hc hR hq ht hsize hdepth w]
  exact ⟨g.sourceBallSection_boundaryEDist_le_four_mul hc hR hq hsize z w,
    g.sourceBallSection_height_dist_le_two_mul hc hR q rho z w⟩

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.inverse_sourcePlacement_boundaryEDist_le_four_mul,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.inverse_sourcePlacement_height_dist_le_two_mul,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceBallSection_boundaryEDist_le_four_mul,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceBallSection_height_dist_le_two_mul,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceBallSection_pairwise_bounds,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceBallSection_range_pairwise_bounds,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceBallSection_range_physical_bounds] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
