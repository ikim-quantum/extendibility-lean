import ExtendibilityPaper.Geometry.TameGrowthChartExtension
import ExtendibilityPaper.Geometry.TameGrowthGraphGate

/-!
# Exact two-microscopic-radius safety margins in physical space

First the global inverse bound places every point near a physical sheet
inside the box where the chart is the actual normal-offset map. The slab
inverse estimate then bounds the vertical residual by twice the physical
distance. Applying the slab estimate directly avoids multiplying the
inverse chart bound by a separate graph-slope loss.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open TameGrowth

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- Physical distance less than `micro` from a supported graph sheet gives
vertical residual strictly less than `2 * micro` in the actual collar
coordinates. The hypotheses leave exactly that much room inside the box. -/
theorem physicalSheet_inverse_margin (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (w : normalHyperplane (normal.map y) → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall (f.projectedBoundary normal y y) (R/32)))
    {s micro : ℝ} (hmicro : 0 < micro) (hsize : s + 2*micro ≤ R/32)
    (hheight : ∀ u ∈ closedBall (f.projectedBoundary normal y y) s, |w u| ≤ R/32 - 2*micro)
    {x : Ambient d}
    (hx : x ∈ thickening micro ((g.offsetCoordinateHomeomorph hc hR) ''
      graphSheet (closedBall (f.projectedBoundary normal y y) s) w)) :
    ((g.offsetCoordinateHomeomorph hc hR).symm x).1 ∈
        closedBall (f.projectedBoundary normal y y) (R/32) ∧
      |((g.offsetCoordinateHomeomorph hc hR).symm x).2| ≤ R/32 ∧
      |((g.offsetCoordinateHomeomorph hc hR).symm x).2 -
        w ((g.offsetCoordinateHomeomorph hc hR).symm x).1| < 2*micro := by
  let e := g.offsetCoordinateHomeomorph hc hR
  let p := e.symm x
  obtain ⟨z, ⟨q, hq, rfl⟩, hxq⟩ := mem_thickening_iff.mp hx
  have hqbase : q.1 ∈ closedBall (f.projectedBoundary normal y y) s := hq.1
  have hqheight : q.2 = w q.1 := hq.2
  have hinv := (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR).dist_le_mul x (e q)
  change dist p (e.symm (e q)) ≤ (2 : ℝ) * dist x (e q) at hinv
  rw [e.symm_apply_apply] at hinv
  have hdist : dist p q < 2*micro := hinv.trans_lt (by linarith)
  have hfst : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have hsnd : |p.2 - q.2| ≤ dist p q := le_max_right _ _
  have hqheightBound : |q.2| ≤ R/32 - 2*micro := by
    rw [hqheight]
    exact hheight q.1 hqbase
  have hpbase : p.1 ∈ closedBall (f.projectedBoundary normal y y) (R/32) := by
    change dist p.1 (f.projectedBoundary normal y y) ≤ R/32
    have hbase : dist q.1 (f.projectedBoundary normal y y) ≤ s := hqbase
    linarith [dist_triangle p.1 q.1 (f.projectedBoundary normal y y)]
  have hpheight : |p.2| ≤ R/32 := by
    have htriangle : |p.2| ≤ |p.2 - q.2| + |q.2| := by
      simpa only [sub_add_cancel] using abs_add_le (p.2 - q.2) q.2
    linarith
  have hqbaseFull : q.1 ∈ closedBall (f.projectedBoundary normal y y) (R/32) := by
    exact closedBall_subset_closedBall (by linarith) hqbase
  have hqheightFull : |q.2| ≤ R/32 := by linarith
  have hpbox : p ∈ closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32) :=
    ⟨hpbase, by simpa only [neg_div, Set.mem_Icc] using abs_le.mp hpheight⟩
  have hqbox : q ∈ closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32) :=
    ⟨hqbaseFull, by simpa only [neg_div, Set.mem_Icc] using abs_le.mp hqheightFull⟩
  have hslab := g.offset_slab_inverse_dist_bound hc hR w hw
    (p := (p.1, p.2 - w p.1)) (q := (q.1, 0))
    ⟨hpbase, by simpa using hpheight⟩
    ⟨hqbaseFull, by simpa only [add_zero, ← hqheight] using hqheightFull⟩
  have hpimage : g.offsetMap (p.1, w p.1 + (p.2 - w p.1)) = x := by
    rw [show w p.1 + (p.2 - w p.1) = p.2 by ring]
    change g.offsetMap p = x
    rw [← g.offsetCoordinateHomeomorph_eq hc hR hpbox]
    exact e.apply_symm_apply x
  have hqimage : g.offsetMap (q.1, w q.1 + 0) = e q := by
    rw [add_zero, ← hqheight]
    exact (g.offsetCoordinateHomeomorph_eq hc hR hqbox).symm
  rw [hpimage, hqimage] at hslab
  have hres : |p.2 - w p.1| ≤ dist (p.1, p.2 - w p.1) (q.1, (0 : ℝ)) := by
    simpa only [Prod.dist_eq, Real.dist_eq, sub_zero] using
      (le_max_right (dist p.1 q.1) |p.2 - w p.1|)
  exact ⟨hpbase, hpheight, hres.trans_lt (hslab.trans_lt (by linarith))⟩

/-- The physical lower-sheet neighborhood lies in the upper-buffered
subgraph, with the exact two-micro vertical allowance. -/
theorem physical_lower_neighborhood_subset_buffered_subgraph
    (g : f.LocalBoundaryGraph normal y (R/8)) (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (lower : normalHyperplane (normal.map y) → ℝ)
    (hlower : LipschitzOnWith (1/48 : ℝ≥0) lower (closedBall (f.projectedBoundary normal y y) (R/32)))
    {s micro : ℝ} (hmicro : 0 < micro) (hsize : s + 2*micro ≤ R/32)
    (hheight : ∀ u ∈ closedBall (f.projectedBoundary normal y y) s, |lower u| ≤ R/32 - 2*micro) :
    thickening micro ((g.offsetCoordinateHomeomorph hc hR) ''
      graphSheet (closedBall (f.projectedBoundary normal y y) s) lower) ⊆
      (g.offsetCoordinateHomeomorph hc hR) '' subgraph (fun u => lower u + 2*micro) := by
  intro x hx
  have hmargin := (g.physicalSheet_inverse_margin hc hR lower hlower hmicro hsize hheight hx).2.2
  refine ⟨(g.offsetCoordinateHomeomorph hc hR).symm x, ?_, Homeomorph.apply_symm_apply _ x⟩
  change ((g.offsetCoordinateHomeomorph hc hR).symm x).2 ≤
    lower ((g.offsetCoordinateHomeomorph hc hR).symm x).1 + 2*micro
  linarith [(abs_lt.mp hmargin).2]

/-- The lower-buffered upper subgraph is disjoint from the physical
upper-sheet neighborhood, again with precisely two micro radii. -/
theorem physical_buffered_subgraph_disjoint_upper_neighborhood
    (g : f.LocalBoundaryGraph normal y (R/8)) (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (upper : normalHyperplane (normal.map y) → ℝ)
    (hupper : LipschitzOnWith (1/48 : ℝ≥0) upper (closedBall (f.projectedBoundary normal y y) (R/32)))
    {s micro : ℝ} (hmicro : 0 < micro) (hsize : s + 2*micro ≤ R/32)
    (hheight : ∀ u ∈ closedBall (f.projectedBoundary normal y y) s, |upper u| ≤ R/32 - 2*micro) :
    Disjoint ((g.offsetCoordinateHomeomorph hc hR) '' subgraph (fun u => upper u - 2*micro))
      (thickening micro ((g.offsetCoordinateHomeomorph hc hR) ''
        graphSheet (closedBall (f.projectedBoundary normal y y) s) upper)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨p, hp, rfl⟩ hx
  have hmargin := (g.physicalSheet_inverse_margin hc hR upper hupper hmicro hsize hheight hx).2.2
  rw [Homeomorph.symm_apply_apply] at hmargin
  change p.2 ≤ upper p.1 - 2*micro at hp
  linarith [(abs_lt.mp hmargin).1]

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.physicalSheet_inverse_margin,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.physical_lower_neighborhood_subset_buffered_subgraph,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.physical_buffered_subgraph_disjoint_upper_neighborhood] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
