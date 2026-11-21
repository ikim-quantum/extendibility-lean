import ExtendibilityPaper.Geometry.TameGrowthSourcePacking
import ExtendibilityPaper.Geometry.TameGrowthCoordinateFamily
import ExtendibilityPaper.Geometry.TameGrowthCoordinateTentMetric

/-!
# An actual colored coordinate partition on the immersed source

Curvature and compactness supply a finite separated boundary net, uniform
source graph disks, and a dimension-only coloring. The actual coordinate
tents on these disks have a positive total and uniformly bounded overlap.
Normalization therefore gives a concrete partition whose every partial
sum has a dimension-controlled Lipschitz constant. Same-color radius-`8a`
source balls are disjoint, leaving room for later buffered growth gates.
-/

noncomputable section

open Set Finset
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace N] [T2Space N]

/-- A fine source net with enough separation between equal colors for
radius-`8a` buffered neighborhoods. -/
theorem CurvatureBound.exists_buffered_boundary_net_and_colors
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R a : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R)
    (ha : 0 < a) (hscale : 256*a ≤ R) :
    letI := f.boundaryMetric R hR
    ∃ centers : Finset N, ∃ color : centers → Fin (packingBound d 32),
      (∀ x ∈ centers, ∀ y ∈ centers, x ≠ y → a ≤ dist x y) ∧
      (∀ x : N, ∃ y ∈ centers, dist x y < a) ∧
      (∀ x : N, (centers.filter (fun y ↦ dist x y < 16*a)).card ≤ packingBound d 32) ∧
      (∀ i j : centers, i ≠ j → color i = color j → 16*a ≤ dist (i : N) (j : N)) ∧
      ∀ i j : centers, i ≠ j → color i = color j →
        Disjoint (Metric.ball (i : N) (8*a)) (Metric.ball (j : N) (8*a)) := by
  classical
  let : MetricSpace N := f.boundaryMetric R hR
  have hsmall : 16*a < R/8 := by linarith
  have hcharts : ∀ x ∈ (Set.univ : Set N),
      ∃ e : Metric.ball x (16*a) → Ambient d, ∃ center : Ambient d,
        (∀ u v, dist u v ≤ 2 * dist (e u) (e v)) ∧
        ∀ u, dist (e u) center ≤ 16*a := by
    intro x _
    exact hcurvature.exists_boundary_packing_chart hR (by positivity) hsmall x
  obtain ⟨centers, _, hsep, hcover, hcount, ⟨color, hcolor⟩, _⟩ :=
    exists_net_and_layers_of_local_bilipschitz_charts d isCompact_univ ha
      (by positivity : 0 < 16*a) (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)≤32)
      (by nlinarith : 16*a ≤ 32*(a/2)) hcharts
  refine ⟨centers, color, hsep, (fun x ↦ hcover x (mem_univ x)),
    (fun x ↦ hcount x (mem_univ x)), hcolor, ?_⟩
  intro i j hij hc
  apply Metric.ball_disjoint_ball
  linarith [hcolor i j hij hc]

/-- A concrete finite coordinate partition, derived entirely from curvature
and compactness. Its number of colors and overlap depend only on dimension,
and the Lipschitz bound is uniform over every subset of the family. -/
theorem CurvatureBound.exists_source_coordinate_partition
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R a : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R)
    (ha : 0 < a) (hscale : 256*a ≤ R) :
    letI := f.boundaryMetric R hR
    ∃ centers : Finset N,
    ∃ graph : (i : centers) → f.LocalBoundaryGraph normal (i : N) (R/8),
    ∃ color : centers → Fin (packingBound d 32),
    let q := coordinateTentFamily (fun i : centers ↦ (i : N)) graph (2*a)
    (∀ x ∈ centers, ∀ y ∈ centers, x ≠ y → a ≤ dist x y) ∧
    (∀ x : N, ∃ y ∈ centers, dist x y < a) ∧
    (∀ i j : centers, i ≠ j → color i = color j → 16*a ≤ dist (i : N) (j : N)) ∧
    (∀ i j : centers, i ≠ j → color i = color j →
      Disjoint (Metric.ball (i : N) (8*a)) (Metric.ball (j : N) (8*a))) ∧
    (∀ i x, 0 ≤ q i x) ∧
    (∀ x, a ≤ weightTotal q x) ∧
    (∀ x, (activeWeights q x).card ≤ packingBound d 32) ∧
    (∀ i, LipschitzWith 1 (q i)) ∧
    (∀ i x z, edist (q i x) (q i z) ≤ f.boundaryEDist x z) ∧
    (∀ i x, 0 ≤ normalizedWeight q i x ∧ normalizedWeight q i x ≤ 1) ∧
    (∀ x, ∑ i, normalizedWeight q i x = 1) ∧
    (∀ i, Function.support (normalizedWeight q i) =
      (graph i).map '' Metric.ball (f.projectedBoundary normal (i : N) (i : N)) (2*a)) ∧
    ∀ W : Finset centers,
      LipschitzWith ⟨4 * (packingBound d 32 : ℝ) / a, by positivity⟩
        (fun x ↦ ∑ i ∈ W, normalizedWeight q i x) := by
  classical
  let : MetricSpace N := f.boundaryMetric R hR
  obtain ⟨centers, color, hsep, hcover, hcount, hcolor, hdisjoint⟩ :=
    hcurvature.exists_buffered_boundary_net_and_colors hR ha hscale
  let graph := fun i : centers ↦
    Classical.choice (hcurvature.exists_uniform_boundaryGraph hR (i : N))
  let q := coordinateTentFamily (fun i : centers ↦ (i : N)) graph (2*a)
  have haR : a ≤ R := by linarith
  have htwoR : 2*a ≤ R := by linarith
  have hfourR : 4*a ≤ R := by linarith
  have hsmall : 2*a < R/8 := by linarith
  have hhalf : (2*a)/2 = a := by ring
  have hcover' : ∀ x : N, ∃ i : centers,
      f.boundaryEDist x (i : N) < ENNReal.ofReal ((2*a)/2) := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hcover x
    refine ⟨⟨y, hy⟩, ?_⟩
    rw [hhalf]
    exact (f.boundaryMetric_dist_lt_iff R hR ha.le haR x y).mp hxy
  have hcount' : ∀ x : N,
      (Finset.univ.filter (fun i : centers ↦
        f.boundaryEDist x (i : N) < ENNReal.ofReal (2*(2*a)))).card ≤ packingBound d 32 := by
    intro x
    calc
      _ ≤ (Finset.univ.filter (fun i : centers ↦ dist x (i : N) < 16*a)).card := by
        apply Finset.card_le_card
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        have hsource := (Finset.mem_filter.mp hi).2
        have hdist : dist x (i : N) < 4*a := by
          apply (f.boundaryMetric_dist_lt_iff R hR (by positivity) hfourR x (i : N)).mpr
          convert hsource using 1
          congr 1
          ring
        linarith
      _ = (centers.filter (fun y ↦ dist x y < 16*a)).card := by
        change (centers.attach.filter (fun i : centers ↦ dist x (i : N) < 16*a)).card = _
        rw [Finset.filter_attach (fun y : N ↦ dist x y < 16*a) centers,
          Finset.card_map, Finset.card_attach]
      _ ≤ _ := hcount x
  have hnonneg : ∀ i x, 0 ≤ q i x := coordinateFamily_nonneg _ graph hsmall
  have htotal : ∀ x, a ≤ weightTotal q x := by
    intro x
    simpa only [hhalf] using coordinateFamily_total_ge_half _ graph (by positivity) hsmall hcover' x
  have hoverlap : ∀ x, (activeWeights q x).card ≤ packingBound d 32 :=
    coordinateFamily_active_card_le _ graph (by positivity) hsmall hcount'
  have hLip : ∀ i, LipschitzWith 1 (q i) := by
    intro i
    exact (graph i).coordinateTent_boundaryMetric_lipschitzWith hR (by positivity) hsmall htwoR
  refine ⟨centers, graph, color, hsep, hcover, hcolor, hdisjoint, hnonneg, htotal,
    hoverlap, hLip, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x z
    exact (graph i).coordinateTent_edist_le hsmall x z
  · intro i x
    exact ⟨normalizedWeight_nonneg q hnonneg i x,
      normalizedWeight_le_one q hnonneg i x (ha.trans_le (htotal x))⟩
  · intro x
    exact sum_normalizedWeight q x (ha.trans_le (htotal x))
  · intro i
    exact coordinateFamily_support_normalized _ graph (by positivity) hsmall hcover' i
  · intro W
    exact normalized_partialSum_lipschitz q ha hnonneg htotal hLip hoverlap W

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_buffered_boundary_net_and_colors,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_source_coordinate_partition] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
