import ExtendibilityPaper.Geometry.NormalNearestOrthogonality
import ExtendibilityPaper.Geometry.NormalTubeMetric
import ExtendibilityPaper.Geometry.WorkingCollarLocal

/-!
# Metric meaning of actual embedded normal-tube coordinates

The normal representation of nearest points is proved from the actual
immersed boundary. Global injectivity on the open normal strip then gives
unique nearest points and exact distance. Curvature alone is not used as a
substitute for that global embeddedness hypothesis.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable (f : ImmersedRegion d M N) (normal : f.UnitNormal)

/-- The analytic normal-representation hypothesis follows from the actual
boundary geometry; it is not an additional assumption on nearest points. -/
theorem normal_representation_of_isNearest (z : Ambient d) (y : N)
    (hy : NormalTube.IsNearest f.boundaryMap z y) :
    ∃ t : ℝ, z = f.boundaryMap y + t • normal.map y := by
  obtain ⟨t, ht, _⟩ := f.normal_direction_of_distance_minimizer normal z y hy
  exact ⟨t, ht⟩

theorem normalTube_dist (x : N) (t : ℝ) :
    dist (WorkingCollar.normalTube f normal (x,t)) (f.boundaryMap x) = |t| :=
  NormalTube.normalMap_dist f.boundaryMap normal.map normal.norm_one x t

/-- Any nearest source point to an interior normal point is the original
source point. Existence of nearest points, and hence compactness, is not
needed for this uniqueness implication. -/
theorem normalTube_nearest_unique {R : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (x : N) (t : ℝ) (ht : |t| < R) (y : N)
    (hy : NormalTube.IsNearest f.boundaryMap (WorkingCollar.normalTube f normal (x,t)) y) :
    y = x :=
  NormalTube.normalMap_nearest_unique f.boundaryMap normal.map normal.norm_one hTube
    (f.normal_representation_of_isNearest normal) x t ht y hy

variable [CompactSpace N]

/-- The actual signed normal parameter has absolute value equal to the
distance from the entire boundary image. -/
theorem normalTube_infDist {R : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (x : N) (t : ℝ) (ht : |t| < R) :
    infDist (WorkingCollar.normalTube f normal (x,t)) (range f.boundaryMap) = |t| :=
  NormalTube.normalMap_infDist f.boundaryMap normal.map f.boundaryMap.contMDiff.continuous
    normal.norm_one hTube (f.normal_representation_of_isNearest normal) x t ht

/-- The foot of every normal segment in the embedded strip is an actual
nearest boundary point. -/
theorem normalTube_isNearest {R : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (x : N) (t : ℝ) (ht : |t| < R) :
    NormalTube.IsNearest f.boundaryMap (WorkingCollar.normalTube f normal (x,t)) x :=
  NormalTube.normalMap_isNearest f.boundaryMap normal.map f.boundaryMap.contMDiff.continuous
    normal.norm_one hTube (f.normal_representation_of_isNearest normal) x t ht

theorem normalTube_isNearest_iff {R : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (x : N) (t : ℝ) (ht : |t| < R) (y : N) :
    NormalTube.IsNearest f.boundaryMap (WorkingCollar.normalTube f normal (x,t)) y ↔ y = x :=
  NormalTube.isNearest_normalMap_iff f.boundaryMap normal.map f.boundaryMap.contMDiff.continuous
    normal.norm_one hTube (f.normal_representation_of_isNearest normal) x t ht y

/-- Even before injectivity is imposed, the image of the open normal strip
is exactly the metric neighborhood of the compact boundary image. -/
theorem image_normalTube_eq_thickening (R : ℝ) :
    WorkingCollar.normalTube f normal '' (univ ×ˢ Ioo (-R) R) =
      thickening R (range f.boundaryMap) :=
  NormalTube.image_normalStrip_eq_thickening f.boundaryMap normal.map f.boundaryMap.contMDiff.continuous
    R normal.norm_one (f.normal_representation_of_isNearest normal)

/-- Every point of the metric neighborhood has unique actual source normal
coordinates when the normal strip is globally injective. -/
theorem existsUnique_normalTube_coordinates {R : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (z : Ambient d) (hz : z ∈ thickening R (range f.boundaryMap)) :
    ∃! p : N × ℝ, p ∈ univ ×ˢ Ioo (-R) R ∧ WorkingCollar.normalTube f normal p = z := by
  rw [← f.image_normalTube_eq_thickening normal R] at hz
  obtain ⟨p, hp, hpz⟩ := hz
  refine ⟨p, ⟨hp, hpz⟩, ?_⟩
  intro q hq
  exact hTube hq.1 hp (hq.2.trans hpz.symm)

/-- A tube about any subset of the boundary, in particular its equator,
lies within the corresponding absolute normal-height band. -/
theorem normalTube_abs_lt_of_mem_thickening {R w : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    {Γ : Set (Ambient d)} (hΓ : Γ ⊆ range f.boundaryMap)
    (x : N) (t : ℝ) (ht : |t| < R)
    (hmem : WorkingCollar.normalTube f normal (x,t) ∈ thickening w Γ) :
    |t| < w := by
  obtain ⟨z, hz, hdist⟩ := mem_thickening_iff.mp hmem
  have hle : infDist (WorkingCollar.normalTube f normal (x,t)) (range f.boundaryMap) ≤
      dist (WorkingCollar.normalTube f normal (x,t)) z := infDist_le_dist_of_mem (hΓ hz)
  rw [f.normalTube_infDist normal hTube x t ht] at hle
  exact hle.trans_lt hdist

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normal_representation_of_isNearest,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTube_dist,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTube_nearest_unique,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTube_infDist,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTube_isNearest,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTube_isNearest_iff,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.image_normalTube_eq_thickening,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.existsUnique_normalTube_coordinates,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTube_abs_lt_of_mem_thickening] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
