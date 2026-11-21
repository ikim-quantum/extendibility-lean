import ExtendibilityPaper.Geometry.TameGrowthCoordinateFamily
import ExtendibilityPaper.Geometry.TameGrowthBoundaryMetric
import ExtendibilityPaper.Geometry.TameGrowthNormalizedLayers

/-!
# Isolation and sheet separation for actual coordinate-disk layers

An entire closed coordinate disk of radius `2a` lies within source distance
`4a` of its center. Every active coordinate tent also has its center within
`4a`. Thus centers separated by `16a` cannot contribute at the same disk.
The corresponding color layer equals its individual normalized bump on the
closed disk. Its two schedule sheets separate strictly in the interior and
agree on the sphere, as required for the disk lens construction.
-/

noncomputable section

open Set Finset
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal}

/-- The full closed graph disk has the same factor-two source radius
bound as the open disk. Capping the metric only decreases distances. -/
theorem LocalBoundaryGraph.boundaryMetric_dist_map_le
    {y : N} {r s R : ℝ} (g : f.LocalBoundaryGraph normal y r)
    (hR : 0 < R) (hs : 0 < s) (hsr : s < r)
    {v : normalHyperplane (normal.map y)}
    (hv : v ∈ Metric.closedBall (f.projectedBoundary normal y y) s) :
    @dist N (f.boundaryMetric R hR).toDist y (g.map v) ≤ 2*s := by
  have h := g.boundaryEDist_le_two_mul (Metric.mem_ball_self (hs.trans hsr))
    (hv.trans_lt hsr)
  rw [g.basepoint] at h
  apply f.boundaryMetric_dist_le_of_boundaryEDist_le R hR (by positivity)
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

variable {I : Type*} [Fintype I] {r a R : ℝ} {n : ℕ}
variable (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) r)
variable (color : I → Fin n) (hR : 0 < R)

omit [Fintype I] in
/-- Other bumps of the same color vanish on the entire closed disk,
including its boundary. -/
theorem coordinateFamily_sameColor_eq_zero_on_closedDisk
    (ha : 0 < a) (hsmall : 2*a < r)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    (i : I) {v : normalHyperplane (normal.map (center i))}
    (hv : v ∈ Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (2*a))
    {j : I} (hji : j ≠ i) (hcolor : color j = color i) :
    coordinateTentFamily center graph (2*a) j ((graph i).map v) = 0 := by
  let : MetricSpace N := f.boundaryMetric R hR
  by_contra hnonzero
  have hi : dist (center i) ((graph i).map v) ≤ 4*a := by
    simpa only [show 2*(2*a) = 4*a by ring] using
      (graph i).boundaryMetric_dist_map_le hR (by positivity) hsmall hv
  have hsupport : (graph i).map v ∈ Function.support ((graph j).coordinateTent (2*a)) :=
    hnonzero
  have hj_source := (graph j).coordinateTent_support_subset_boundaryBall
    (by positivity) hsmall hsupport
  change f.boundaryEDist (center j) ((graph i).map v) < ENNReal.ofReal (2*(2*a)) at hj_source
  have hj : dist (center j) ((graph i).map v) ≤ 4*a := by
    apply f.boundaryMetric_dist_le_of_boundaryEDist_le R hR (by positivity)
    simpa only [show 2*(2*a) = 4*a by ring] using hj_source.le
  have htriangle := dist_triangle (center i) ((graph i).map v) (center j)
  rw [dist_comm ((graph i).map v) (center j)] at htriangle
  have hfar := hsep i j hji.symm hcolor.symm
  linarith

/-- On its full closed disk, an individual bump equals its whole color
layer, including the zero boundary values. -/
theorem coordinateFamily_layer_eq_single_on_closedDisk
    (ha : 0 < a) (hsmall : 2*a < r)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    (i : I) {v : normalHyperplane (normal.map (center i))}
    (hv : v ∈ Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (2*a)) :
    TameGrowth.normalizedLayerWeight (coordinateTentFamily center graph (2*a)) color
      (color i).val ((graph i).map v) =
      normalizedWeight (coordinateTentFamily center graph (2*a)) i ((graph i).map v) := by
  apply TameGrowth.normalizedLayerWeight_eq_of_others_zero _ color _ i _ rfl
  intro j hc hji
  exact coordinateFamily_sameColor_eq_zero_on_closedDisk center graph color hR ha hsmall
    hsep i hv hji (Fin.ext hc)

omit [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N] in
/-- The individual normalized coordinate bump is strictly positive on its
open disk; the total is positive there even without a global cover. -/
theorem coordinateFamily_normalized_pos_on_disk
    (hsmall : 2*a < r)
    (i : I) {v : normalHyperplane (normal.map (center i))}
    (hv : v ∈ Metric.ball (f.projectedBoundary normal (center i) (center i)) (2*a)) :
    0 < normalizedWeight (coordinateTentFamily center graph (2*a)) i ((graph i).map v) := by
  let q := coordinateTentFamily center graph (2*a)
  have hqi : 0 < q i ((graph i).map v) :=
    ((graph i).coordinateTent_pos_iff hsmall _).mpr ⟨v, hv, rfl⟩
  have htotal : 0 < weightTotal q ((graph i).map v) :=
    hqi.trans_le (Finset.single_le_sum
      (fun j _ ↦ coordinateFamily_nonneg center graph hsmall j ((graph i).map v)) (Finset.mem_univ i))
  exact div_pos hqi htotal

open TameGrowth

/-- The complete color schedule has exactly the individual bump's gap on
its closed coordinate disk. -/
theorem coordinateFamily_schedule_gap_on_closedDisk
    (ha : 0 < a) (hsmall : 2*a < r)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    (growth micro : ℝ) (i : I) {v : normalHyperplane (normal.map (center i))}
    (hv : v ∈ Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (2*a)) :
    upperSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center graph (2*a)) color)
      (color i).val ((graph i).map v) -
    lowerSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center graph (2*a)) color)
      (color i).val ((graph i).map v) =
    (growth + 4*n*micro) * normalizedWeight (coordinateTentFamily center graph (2*a)) i
      ((graph i).map v) := by
  rw [upper_sub_lower, coordinateFamily_layer_eq_single_on_closedDisk center graph color hR ha hsmall
    hsep i hv]

/-- The two schedule sheets are ordered on the entire closed tangent disk. -/
theorem coordinateFamily_schedule_ordered_on_closedDisk
    (ha : 0 < a) (hsmall : 2*a < r)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    {growth micro : ℝ} (hamplitude : 0 ≤ growth + 4*n*micro)
    (i : I) {v : normalHyperplane (normal.map (center i))}
    (hv : v ∈ Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (2*a)) :
    lowerSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center graph (2*a)) color)
      (color i).val ((graph i).map v) ≤
    upperSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center graph (2*a)) color)
      (color i).val ((graph i).map v) := by
  apply sub_nonneg.mp
  rw [coordinateFamily_schedule_gap_on_closedDisk center graph color hR ha hsmall hsep growth micro i hv]
  exact mul_nonneg hamplitude
    (normalizedWeight_nonneg _ (coordinateFamily_nonneg center graph hsmall) _ _)

/-- The schedule sheets are strictly separated on the actual open tangent
disk whenever the compensated growth amplitude is positive. -/
theorem coordinateFamily_schedule_strict_on_disk
    (ha : 0 < a) (hsmall : 2*a < r)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    {growth micro : ℝ} (hamplitude : 0 < growth + 4*n*micro)
    (i : I) {v : normalHyperplane (normal.map (center i))}
    (hv : v ∈ Metric.ball (f.projectedBoundary normal (center i) (center i)) (2*a)) :
    lowerSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center graph (2*a)) color)
      (color i).val ((graph i).map v) <
    upperSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center graph (2*a)) color)
      (color i).val ((graph i).map v) := by
  apply sub_pos.mp
  rw [upper_sub_lower, coordinateFamily_layer_eq_single_on_closedDisk center graph color hR ha hsmall
    hsep i (Metric.ball_subset_closedBall hv)]
  exact mul_pos hamplitude (coordinateFamily_normalized_pos_on_disk center graph hsmall i hv)

/-- On the tangent disk sphere the individual tent is zero, so the two
buffered schedule sheets agree exactly. -/
theorem coordinateFamily_schedule_eq_on_sphere
    (ha : 0 < a) (hsmall : 2*a < r)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    (growth micro : ℝ) (i : I) {v : normalHyperplane (normal.map (center i))}
    (hv : v ∈ Metric.sphere (f.projectedBoundary normal (center i) (center i)) (2*a)) :
    upperSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center graph (2*a)) color)
      (color i).val ((graph i).map v) =
    lowerSurface n growth micro (normalizedLayerWeight (coordinateTentFamily center graph (2*a)) color)
      (color i).val ((graph i).map v) := by
  apply surfaces_agree_off_support
  rw [coordinateFamily_layer_eq_single_on_closedDisk center graph color hR ha hsmall
    hsep i (Metric.sphere_subset_closedBall hv)]
  unfold normalizedWeight coordinateTentFamily
  rw [(graph i).coordinateTent_map_eq_zero_of_dist_eq hsmall hv, zero_div]

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.coordinateFamily_sameColor_eq_zero_on_closedDisk,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.coordinateFamily_layer_eq_single_on_closedDisk,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.coordinateFamily_schedule_ordered_on_closedDisk,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.coordinateFamily_schedule_strict_on_disk,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.coordinateFamily_schedule_eq_on_sphere] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
