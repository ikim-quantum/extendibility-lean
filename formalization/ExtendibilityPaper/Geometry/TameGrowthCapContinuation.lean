import ExtendibilityPaper.Geometry.TameGrowthContinuation
import ExtendibilityPaper.Geometry.TameGrowthLocalGraph
import ExtendibilityPaper.Geometry.ImmersionTopology

/-!
# Continuation of immersed boundary branches inside a normal cap

Ambient image convergence and compactness produce the source endpoint.
Continuity of the actual unit normal preserves a closed cap at that endpoint.
The endpoint therefore admits the projected-boundary local homeomorphism
already constructed from its injective differential and the inverse function
theorem. Ambient local injectivity is derived from the immersion, rather than
assumed for the projection away from the controlled cap.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace ExtendibilityPaper.Geometry

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

namespace ImmersedRegion

/-- The immersion is locally injective on the actual boundary source too. -/
theorem boundaryMap_isLocallyInjective (f : ImmersedRegion d M N) :
    IsLocallyInjective f.boundaryMap :=
  f.isLocallyInjective.comp_right f.boundary.inclusion.contMDiff.continuous
    f.boundary.embedding.injective

/-- A closed normal cap persists under convergence to a source endpoint. -/
theorem normalCap_at_endpoint (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (y : N) {curve : ℝ → N} {T η : ℝ} {x : N}
    (hx : Tendsto curve (𝓝[<] T) (𝓝 x))
    (hcap : ∀ᶠ t in 𝓝[<] T, ‖normal.map (curve t) - normal.map y‖ ≤ η) :
    ‖normal.map x - normal.map y‖ ≤ η := by
  have hnormal := normal.map.contMDiff.continuous.continuousAt.tendsto.comp hx
  exact le_of_tendsto ((hnormal.sub_const (normal.map y)).norm) hcap

/-- A convergent ambient image of a boundary branch has a unique source
endpoint, and the closed normal-cap estimate survives there. -/
theorem existsUnique_boundaryEndpoint_in_cap [CompactSpace N] [T2Space N]
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N)
    {curve : ℝ → N} {T η : ℝ} (hT : 0 < T) {z : Ambient d}
    (hcurve : ContinuousOn curve (Ioo 0 T))
    (himage : Tendsto (f.boundaryMap ∘ curve) (𝓝[<] T) (𝓝 z))
    (hcap : ∀ t ∈ Ioo 0 T, ‖normal.map (curve t) - normal.map y‖ ≤ η) :
    ∃! x : N, Tendsto curve (𝓝[<] T) (𝓝 x) ∧ f.boundaryMap x = z ∧
      ‖normal.map x - normal.map y‖ ≤ η := by
  obtain ⟨x,hx,hfx⟩ := exists_endpoint_of_compact_locallyInjective_Ioo
    f.boundaryMap.contMDiff.continuous f.boundaryMap_isLocallyInjective hT hcurve himage
  have hxcap : ‖normal.map x - normal.map y‖ ≤ η :=
    f.normalCap_at_endpoint normal y hx (Filter.mem_of_superset (Ioo_mem_nhdsLT hT) hcap)
  refine ⟨x,⟨hx,hfx,hxcap⟩,?_⟩
  intro x' hx'
  exact tendsto_nhds_unique hx'.1 hx

/-- The endpoint's projected position is the projection of its ambient limit. -/
theorem endpoint_projectedBoundary_eq (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) {x : N} {z : Ambient d}
    (hendpoint : f.boundaryMap x = z) :
    f.projectedBoundary normal y x =
      projectionToHyperplane (normal.map y) (normal.norm_one y) z := by
  change projectionToHyperplane (normal.map y) (normal.norm_one y) (f.boundaryMap x) = _
  rw [hendpoint]

/-- If the projected path has a specified limit as well, that limit equals
the endpoint projection. No global injectivity of the projection is used. -/
theorem endpoint_projectedBoundary_eq_of_tendsto (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) {curve : ℝ → N} {T : ℝ} {x : N}
    {v : normalHyperplane (normal.map y)}
    (hx : Tendsto curve (𝓝[<] T) (𝓝 x))
    (hv : Tendsto (f.projectedBoundary normal y ∘ curve) (𝓝[<] T) (𝓝 v)) :
    f.projectedBoundary normal y x = v :=
  tendsto_nhds_unique
    ((f.projectedBoundary_contMDiff normal y).continuous.continuousAt.tendsto.comp hx) hv

/-- Cap-controlled continuation reaches a point with an actual local inverse
for the fixed projected boundary map. Any closed cap of radius below one
works; the quantitative continuation application uses radius one quarter. -/
theorem exists_capEndpoint_localHomeomorph [CompactSpace N] [T2Space N]
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N)
    {curve : ℝ → N} {T η : ℝ} (hT : 0 < T) (hη : η < 1) {z : Ambient d}
    (hcurve : ContinuousOn curve (Ioo 0 T))
    (himage : Tendsto (f.boundaryMap ∘ curve) (𝓝[<] T) (𝓝 z))
    (hcap : ∀ t ∈ Ioo 0 T, ‖normal.map (curve t) - normal.map y‖ ≤ η) :
    ∃ x : N, Tendsto curve (𝓝[<] T) (𝓝 x) ∧ f.boundaryMap x = z ∧
      ‖normal.map x - normal.map y‖ ≤ η ∧
      f.projectedBoundary normal y x =
        projectionToHyperplane (normal.map y) (normal.norm_one y) z ∧
      ∃ e : OpenPartialHomeomorph N (normalHyperplane (normal.map y)),
        x ∈ e.source ∧ Set.EqOn e (f.projectedBoundary normal y) e.source ∧
        (∀ q ∈ e.source, e.symm (f.projectedBoundary normal y q) = q) ∧
        (∀ v ∈ e.target, f.projectedBoundary normal y (e.symm v) = v) := by
  obtain ⟨x,⟨hx,hfx,hxcap⟩,_⟩ :=
    f.existsUnique_boundaryEndpoint_in_cap normal y hT hcurve himage hcap
  exact ⟨x,hx,hfx,hxcap,f.endpoint_projectedBoundary_eq normal y hfx,
    f.exists_projectedBoundary_localHomeomorph normal y x (hxcap.trans_lt hη)⟩

/-- Near the endpoint the original branch agrees with the new local inverse.
Thus the local homeomorphism continues the same source branch. -/
theorem branch_eventually_eq_projected_localInverse (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) {curve : ℝ → N} {T : ℝ} {x : N}
    (hx : Tendsto curve (𝓝[<] T) (𝓝 x))
    (e : OpenPartialHomeomorph N (normalHyperplane (normal.map y)))
    (hxe : x ∈ e.source) (he : Set.EqOn e (f.projectedBoundary normal y) e.source) :
    ∀ᶠ t in 𝓝[<] T, curve t = e.symm (f.projectedBoundary normal y (curve t)) := by
  filter_upwards [hx (e.open_source.mem_nhds hxe)] with t ht
  rw [← he ht]
  exact (e.left_inv ht).symm

/-- The quarter-cap endpoint also has a continuous extension of the branch
on the half-closed interval, with the prescribed ambient endpoint image. -/
theorem exists_quarterCap_endpoint_extension [CompactSpace N] [T2Space N]
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N)
    {curve : ℝ → N} {T : ℝ} (hT : 0 < T) {z : Ambient d}
    (hcurve : ContinuousOn curve (Ioo 0 T))
    (himage : Tendsto (f.boundaryMap ∘ curve) (𝓝[<] T) (𝓝 z))
    (hcap : ∀ t ∈ Ioo 0 T, ‖normal.map (curve t) - normal.map y‖ ≤ (1:ℝ)/4) :
    ∃ x : N, Tendsto curve (𝓝[<] T) (𝓝 x) ∧
      ContinuousOn (Function.update curve T x) (Ioc 0 T) ∧
      f.boundaryMap x = z ∧ ‖normal.map x - normal.map y‖ ≤ (1:ℝ)/4 := by
  classical
  obtain ⟨x,⟨hx,hfx,hxcap⟩,_⟩ :=
    f.existsUnique_boundaryEndpoint_in_cap normal y hT hcurve himage hcap
  refine ⟨x,hx,?_,hfx,hxcap⟩
  rw [continuousOn_update_iff, Ioc_sdiff_right]
  exact ⟨hcurve,fun _ ↦ hx.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)⟩

end ImmersedRegion

end ExtendibilityPaper.Geometry
