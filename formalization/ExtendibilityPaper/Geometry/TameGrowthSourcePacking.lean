import ExtendibilityPaper.Geometry.TameGrowthBoundaryMetric
import ExtendibilityPaper.Geometry.TameGrowthGraphContainment
import ExtendibilityPaper.Geometry.TameGrowthGraphDistance
import ExtendibilityPaper.Geometry.TameGrowthBilipschitzPacking

/-!
# Dimension-controlled packing on the actual immersed source

Uniform graph neighborhoods contain all sufficiently small intrinsic source
balls. Projection is nonexpanding, and its inverse has distortion at most
two. These proved charts give a finite separated net and a number of colors
depending only on dimension, even for self-intersecting ambient immersions.
-/

noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace N] [T2Space N]

/-- Actual projection charts on intrinsic source balls. Every geometric
estimate is derived from curvature, rather than supplied as chart data. -/
theorem CurvatureBound.exists_boundary_packing_chart
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R b : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R)
    (hb : 0 < b) (hbR : b < R/8) (y : N) :
    letI := f.boundaryMetric R hR
    ∃ e : Metric.ball y b → Ambient d, ∃ center : Ambient d,
      (∀ u v, dist u v ≤ 2 * dist (e u) (e v)) ∧
      ∀ u, dist (e u) center ≤ b := by
  letI := f.boundaryMetric R hR
  obtain ⟨g⟩ := hcurvature.exists_uniform_boundaryGraph hR y
  let P := f.projectedBoundary normal y
  let e : Metric.ball y b → Ambient d := fun u ↦ (P u.val : Ambient d)
  have hbR' : b ≤ R := by linarith
  have hsource (u : Metric.ball y b) : f.boundaryEDist y u.val < ENNReal.ofReal b := by
    apply (f.boundaryMetric_dist_lt_iff R hR hb.le hbR' y u.val).mp
    simpa only [Metric.mem_ball, dist_comm] using u.property
  have hgraph (u : Metric.ball y b) :
      P u.val ∈ Metric.ball (P y) (R/8) ∧ g.map (P u.val) = u.val := by
    obtain ⟨v, hv, hmap⟩ := g.mem_range_of_boundaryEDist_lt hb hbR (hsource u)
    have hp : P u.val = v := by rw [← hmap]; exact g.projection v hv
    exact ⟨hp ▸ hv, by rw [hp]; exact hmap⟩
  refine ⟨e, (P y : Ambient d), ?_, ?_⟩
  · intro u v
    have hdist := g.boundaryEDist_le_two_mul (hgraph u).1 (hgraph v).1
    rw [(hgraph u).2, (hgraph v).2] at hdist
    have hfinite := f.boundaryMetric_dist_le_of_boundaryEDist_le R hR
      (mul_nonneg (by norm_num) (norm_nonneg _)) hdist
    change dist u.val v.val ≤ 2 * ‖(P u.val : Ambient d) - (P v.val : Ambient d)‖
    rw [← Submodule.coe_sub, Submodule.norm_coe, norm_sub_rev]
    exact hfinite
  · intro u
    have hp := (f.projectedBoundary_edist_le_boundaryEDist normal y y u.val).trans_lt (hsource u)
    rw [edist_comm, edist_dist] at hp
    have hdist := (ENNReal.ofReal_lt_ofReal_iff hb).mp hp
    exact hdist.le

/-- A compact immersed boundary has an actual fine net with a uniform
dimension-only number of separated colors. Same-color radius-4a source
balls are disjoint, and every radius-8a ball meets at most that many centers. -/
theorem CurvatureBound.exists_boundary_net_and_colors
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R a : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R)
    (ha : 0 < a) (hscale : 128*a ≤ R) :
    letI := f.boundaryMetric R hR
    ∃ s : Finset N, ∃ color : s → Fin (packingBound d 16),
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → a ≤ dist x y) ∧
      (∀ x : N, ∃ y ∈ s, dist x y < a) ∧
      (∀ x : N, (s.filter (fun y ↦ dist x y < 8*a)).card ≤ packingBound d 16) ∧
      (∀ i j : s, i ≠ j → color i = color j → 8*a ≤ dist (i : N) (j : N)) ∧
      ∀ i j : s, i ≠ j → color i = color j →
        Disjoint (Metric.ball (i : N) (4*a)) (Metric.ball (j : N) (4*a)) := by
  classical
  letI := f.boundaryMetric R hR
  have hsmall : 8*a < R/8 := by linarith
  have hcharts : ∀ x ∈ (Set.univ : Set N),
      ∃ e : Metric.ball x (8*a) → Ambient d, ∃ center : Ambient d,
        (∀ u v, dist u v ≤ 2 * dist (e u) (e v)) ∧
        ∀ u, dist (e u) center ≤ 8*a := by
    intro x _
    exact hcurvature.exists_boundary_packing_chart hR (by positivity) hsmall x
  obtain ⟨s, _, hsep, hcover, hcount, ⟨color, hcolor⟩, _⟩ :=
    exists_net_and_layers_of_local_bilipschitz_charts d isCompact_univ ha
      (by positivity : 0 < 8*a) (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)≤16)
      (by nlinarith : 8*a ≤ 16*(a/2)) hcharts
  refine ⟨s, color, hsep, (fun x ↦ hcover x (mem_univ x)),
    (fun x ↦ hcount x (mem_univ x)), hcolor, ?_⟩
  intro i j hij hc
  apply Metric.ball_disjoint_ball
  linarith [hcolor i j hij hc]

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_boundary_packing_chart,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_boundary_net_and_colors] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
