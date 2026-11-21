import ExtendibilityPaper.SectionNine.BridgeMaterialFreeFaceIncidenceDomain
import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! Topological invariance of the boundary of a manifold modelled on the
closed half-space, from invariance of domain.

* `boundary_no_euclidean_nhds`: a boundary point has no compact
  neighbourhood which is mapped continuously and injectively onto a
  neighbourhood of its image in the Euclidean space of the same dimension.
* `interior_point_image_nhds`: at a point off the boundary every continuous
  injective map of a neighbourhood has a neighbourhood of the image point
  in its image.
* `mem_boundary_iff_of_embedding`: a continuous injective map of a compact
  such manifold into the Euclidean space of the same dimension maps the
  boundary exactly onto the points of its range which are not interior to
  the range.

Only the charts are used. No smoothness is used. -/
noncomputable section
open Set Metric Topology Function Filter
open scoped Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence
open ExtendibilityPaper.Geometry

/-- The inverse of a continuous injective map of a compact set is
continuous on the image. -/
theorem continuousOn_invFunOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Nonempty X] {K : Set X} (hK : IsCompact K) {ψ : X → Y} (cψ : ContinuousOn ψ K)
    (inj : InjOn ψ K) : ContinuousOn (invFunOn ψ K) (ψ '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨ψ '' (t ∩ K),
    ((hK.inter_left ht).image_of_continuousOn (cψ.mono inter_subset_right)).isClosed,?_⟩
  ext y
  constructor
  · rintro ⟨hy,k,hk,rfl⟩
    have back : invFunOn ψ K (ψ k)=k := inj.leftInvOn_invFunOn hk
    have kt : k∈t := by
      rw [←back]
      exact hy
    exact ⟨⟨k,⟨kt,hk⟩,rfl⟩,⟨k,hk,rfl⟩⟩
  · rintro ⟨⟨k,⟨kt,hk⟩,rfl⟩,hy⟩
    refine ⟨?_,hy⟩
    change invFunOn ψ K (ψ k)∈t
    rw [inj.leftInvOn_invFunOn hk]
    exact kt

variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M]

/-- **A boundary point has no Euclidean neighbourhood.** -/
theorem boundary_no_euclidean_nhds {x : M} (hx : x∈(𝓡∂ d).boundary M) {K : Set M}
    (hK : IsCompact K) (xK : x∈K) {ψ : M → Ambient d} (cψ : ContinuousOn ψ K)
    (inj : InjOn ψ K) : ψ '' K∉𝓝 (ψ x) := by
  intro nhd
  haveI : Nonempty M := ⟨x⟩
  let χ := chartAt (EuclideanHalfSpace d) x
  have cinv := continuousOn_invFunOn hK cψ inj
  have back : ∀ k∈K, invFunOn ψ K (ψ k)=k := fun k hk => inj.leftInvOn_invFunOn hk
  obtain ⟨O',openO',eqO'⟩ := (continuousOn_iff'.mp cinv) χ.source χ.open_source
  have openU : IsOpen (interior (ψ '' K) ∩ O') := isOpen_interior.inter openO'
  have subK : interior (ψ '' K) ∩ O' ⊆ ψ '' K := fun u hu => interior_subset hu.1
  have inSource : ∀ u∈interior (ψ '' K) ∩ O', invFunOn ψ K u∈χ.source := fun u hu => by
    have mem : u∈O' ∩ ψ '' K := ⟨hu.2,subK hu⟩
    rw [←eqO'] at mem
    exact mem.1
  have x0 : ψ x∈interior (ψ '' K) ∩ O' := by
    refine ⟨mem_interior_iff_mem_nhds.mpr nhd,?_⟩
    have mem : ψ x∈invFunOn ψ K ⁻¹' χ.source ∩ ψ '' K := by
      refine ⟨?_,mem_image_of_mem ψ xK⟩
      change invFunOn ψ K (ψ x)∈χ.source
      rw [back x xK]
      exact mem_chart_source _ x
    rw [eqO'] at mem
    exact mem.1
  have cg : ContinuousOn (fun u => (𝓡∂ d) (χ (invFunOn ψ K u))) (interior (ψ '' K) ∩ O') :=
    (𝓡∂ d).continuous.comp_continuousOn (χ.continuousOn.comp (cinv.mono subK) inSource)
  have ig : InjOn (fun u => (𝓡∂ d) (χ (invFunOn ψ K u))) (interior (ψ '' K) ∩ O') := by
    intro u hu u' hu' eq
    have e1 := χ.injOn (inSource u hu) (inSource u' hu') ((𝓡∂ d).injective eq)
    obtain ⟨k,hk,rfl⟩ := subK hu
    obtain ⟨k',hk',rfl⟩ := subK hu'
    rw [back k hk,back k' hk'] at e1
    rw [e1]
  have openImage := isOpen_image_of_injOn openU cg ig
  have inRange : (fun u => (𝓡∂ d) (χ (invFunOn ψ K u))) '' (interior (ψ '' K) ∩ O') ⊆
      range (𝓡∂ d) := by
    rintro _ ⟨u,-,rfl⟩
    exact mem_range_self _
  have interiorPt : (𝓡∂ d) (χ (invFunOn ψ K (ψ x)))∈interior (range (𝓡∂ d)) :=
    interior_maximal inRange openImage ⟨ψ x,x0,rfl⟩
  have gx : (𝓡∂ d) (χ (invFunOn ψ K (ψ x)))=extChartAt (𝓡∂ d) x x := by
    rw [back x xK]
    rfl
  rw [gx] at interiorPt
  have front : extChartAt (𝓡∂ d) x x∈frontier (range (𝓡∂ d)) := hx
  exact front.2 interiorPt

/-- **Off the boundary, continuous injective maps are open at the point.** -/
theorem interior_point_image_nhds {x : M} (hx : x∉(𝓡∂ d).boundary M) {W : Set M}
    (hW : W∈𝓝 x) {ψ : M → Ambient d} (cψ : ContinuousOn ψ W) (inj : InjOn ψ W) :
    ψ '' W∈𝓝 (ψ x) := by
  have int : extChartAt (𝓡∂ d) x x∈interior (range (𝓡∂ d)) :=
    ((𝓡∂ d).isInteriorPoint_or_isBoundaryPoint x).resolve_right hx
  obtain ⟨W',W'sub,openW',xW'⟩ := mem_nhds_iff.mp hW
  let χ := chartAt (EuclideanHalfSpace d) x
  have openO : IsOpen (interior (range (𝓡∂ d)) ∩
      (𝓡∂ d).symm ⁻¹' (χ.target ∩ χ.symm ⁻¹' W')) :=
    isOpen_interior.inter ((χ.isOpen_inter_preimage_symm openW').preimage (𝓡∂ d).continuous_symm)
  have inW : ∀ u∈interior (range (𝓡∂ d)) ∩ (𝓡∂ d).symm ⁻¹' (χ.target ∩ χ.symm ⁻¹' W'),
      χ.symm ((𝓡∂ d).symm u)∈W := fun u hu => W'sub hu.2.2
  have ck : ContinuousOn (fun u => ψ (χ.symm ((𝓡∂ d).symm u)))
      (interior (range (𝓡∂ d)) ∩ (𝓡∂ d).symm ⁻¹' (χ.target ∩ χ.symm ⁻¹' W')) :=
    cψ.comp (χ.continuousOn_symm.comp (𝓡∂ d).continuous_symm.continuousOn
      (fun u hu => hu.2.1)) inW
  have ik : InjOn (fun u => ψ (χ.symm ((𝓡∂ d).symm u)))
      (interior (range (𝓡∂ d)) ∩ (𝓡∂ d).symm ⁻¹' (χ.target ∩ χ.symm ⁻¹' W')) := by
    intro u hu u' hu' eq
    have e1 := inj (inW u hu) (inW u' hu') eq
    have e2 := χ.symm.injOn hu.2.1 hu'.2.1 e1
    rw [←(𝓡∂ d).right_inv (interior_subset hu.1),←(𝓡∂ d).right_inv (interior_subset hu'.1),e2]
  have openImage := isOpen_image_of_injOn openO ck ik
  have px : (𝓡∂ d).symm (extChartAt (𝓡∂ d) x x)=χ x := (𝓡∂ d).left_inv (χ x)
  have mem : extChartAt (𝓡∂ d) x x∈interior (range (𝓡∂ d)) ∩
      (𝓡∂ d).symm ⁻¹' (χ.target ∩ χ.symm ⁻¹' W') := by
    refine ⟨int,?_,?_⟩
    · change (𝓡∂ d).symm (extChartAt (𝓡∂ d) x x)∈χ.target
      rw [px]
      exact χ.map_source (mem_chart_source _ x)
    · change χ.symm ((𝓡∂ d).symm (extChartAt (𝓡∂ d) x x))∈W'
      rw [px,χ.left_inv (mem_chart_source _ x)]
      exact xW'
  have value : ψ (χ.symm ((𝓡∂ d).symm (extChartAt (𝓡∂ d) x x)))=ψ x := by
    rw [px,χ.left_inv (mem_chart_source _ x)]
  refine mem_of_superset (openImage.mem_nhds ⟨_,mem,value⟩) ?_
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨_,inW u hu,rfl⟩

/-- **The boundary under a topological embedding into Euclidean space.** -/
theorem mem_boundary_iff_of_embedding [CompactSpace M] {j : M → Ambient d} (cj : Continuous j)
    (ij : Injective j) (x : M) : x∈(𝓡∂ d).boundary M ↔ j x∉interior (range j) := by
  constructor
  · intro hx int
    refine boundary_no_euclidean_nhds hx isCompact_univ (mem_univ x) cj.continuousOn
      ij.injOn ?_
    rw [image_univ]
    exact mem_interior_iff_mem_nhds.mp int
  · intro notInt
    by_contra hx
    apply notInt
    have := interior_point_image_nhds hx univ_mem cj.continuousOn ij.injOn
    rw [image_univ] at this
    exact mem_interior_iff_mem_nhds.mpr this

end ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence.boundary_no_euclidean_nhds
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence.interior_point_image_nhds
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence.mem_boundary_iff_of_embedding
