import ExtendibilityPaper.SectionNine.BridgeFrameOuterLabel
import ExtendibilityPaper.SectionNine.BridgeFrameEndOccurrence
import ExtendibilityPaper.SectionNine.BridgeSpineIndependentEndpoints
import ExtendibilityPaper.Geometry.WorkingCollarLiftSupport

/-! The physical boundary labels of the two marked annuli on an actual bridge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

/-- An exposed annular end maps to the frontier of its filling. Any point
of its marked outer sphere with a material neighborhood in the annulus
therefore belongs to the boundary of the host. -/
theorem MarkedAnnularEnd.outerSource_on_boundary (a : MarkedAnnularEnd f)
    (near : ∀ n, a.mark (n,1)∈interior a.source) :
    a.outerSource ⊆ range f.boundary.inclusion := by
  rintro _ ⟨n,rfl⟩
  let x := a.mark (n,1)
  by_contra interiorPoint
  obtain ⟨U,t,op,mem,ct,sec,fix⟩ := f.exists_local_section_of_interior x interiorPoint
  have ht : ContinuousAt t (f.map x) := (ct _ mem).continuousAt (op.mem_nhds mem)
  have loc : ∀ᶠ y in 𝓝 (f.map x), t y ∈ a.source := ht.preimage_mem_nhds
    (fix.symm ▸ mem_interior_iff_mem_nhds.mp (near n))
  have inside : f.map x∈interior a.outer.image := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [op.mem_nhds mem,loc] with y hy hty
    obtain ⟨z,hz⟩ := hty
    exact a.contained ⟨z,(a.physical z).symm.trans ((congrArg f.map hz).trans (sec y hy))⟩
  apply a.outer.not_mem_range_boundaryMap_of_mem_interior inside
  rw [a.outer_face]
  exact ⟨n,(a.physical (n,1)).symm⟩

/-- Smooth physical and material labels of an exposed outer annular end,
including the side occupied by the inner normal rays. -/
theorem MarkedAnnularEnd.exposed_boundary_label [T2Space M] [T2Space N] [IsManifold (𝓡 (d-1)) ∞ N]
    {b : SmoothBoundary d M N} {R : ℝ} (p : TameParameterSpace.Point b R) (a : MarkedAnnularEnd p.f)
    (near : ∀ z, a.mark (z,1)∈interior a.source) :
    ∃ j : RoundBall.Boundary d → N, IsOpenEmbedding j ∧
      (∀ z, b.inclusion (j z)=a.mark (z,1)) ∧
      range (p.f.boundaryMap ∘ j)=frontier a.outer.image ∧ Injective (p.f.boundaryMap ∘ j) ∧
      ∀ z, ∀ᶠ t in 𝓝[>] (0:ℝ), p.f.boundaryMap (j z)-t • p.normal.map (j z)∈a.outer.image := by
  obtain ⟨j,_,_,emb,label⟩ := a.outer_label_intrinsic p.normal (a.outerSource_on_boundary near)
  have eq : p.f.boundary.inclusion=b.inclusion := congrArg SmoothBoundary.inclusion p.boundary_eq
  have read : p.f.boundaryMap ∘ j=fun z => a.annulus.map (z,1) :=
    funext (fun z => (congrArg p.f.map (label z)).trans (a.physical _))
  refine ⟨j,emb,fun z => (DFunLike.congr_fun eq (j z)).symm.trans (label z),?_,?_,?_⟩
  · rw [read,←a.outer_face,a.outer.boundaryMap_range_eq_frontier]
  · intro z w h
    rw [read] at h
    exact congrArg Prod.fst (a.embedded h)
  · exact inward_germ_of_source_neighborhood a j (fun z => (label z).symm ▸ near z)
      p.normal p.positive p.collar

end ExtendibilityPaper.SectionNine.BridgeFrame
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [T2Space M] [TopologicalSpace N] [T2Space N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N] {b : SmoothBoundary d M N} {R : ℝ}

/-- A material chart carrying the two marked outer spheres to its hole
faces supplies all the endpoint labels, including the inward normal germ.
The conclusion identifies the sector sets as subsets of the original boundary. -/
theorem labels_of_marked_annuli (j : ImmersedRegion d M N) (p : Point b R)
    (u v : Ambient d) (r : ℝ) (a : Bool → MarkedAnnularEnd p.f)
    {T : Set M} (closed : IsClosed T)
    (apart : ∀ i, Disjoint (a i).source (a (!i)).source)
    (cover : ∀ i x, x∈(a i).source ∨ x∈(a (!i)).source ∨ x∈T)
    (seam : ∀ i x, x∈(a i).source∩T → ∃ n, x=(a i).mark (n,0))
    (holes : ∀ i, (a i).outerSource=j.map ⁻¹' closedBall (if i then v else u) r) :
    ∃ L : OuterFaceLabels j p u v r (fun i => (a i).outer),
      ∀ i, range (L.label i)=b.inclusion ⁻¹' (a i).outerSource := by
  have near i := outer_face_in_source_interior (a i) (a (!i)) closed (apart i) (cover i) (seam i)
  choose n op label face inj ray using fun i => (a i).exposed_boundary_label p (near i)
  have material i : b.inclusion '' range (n i)=(a i).outerSource := by
    rw [←range_comp]
    exact congrArg range (funext (label i))
  refine ⟨⟨n,fun i => (op i).continuous,fun i => (op i).isOpen_range,
    fun i => (material i).trans (holes i),face,inj,ray⟩,?_⟩
  · intro i
    change range (n i)=b.inclusion ⁻¹' (a i).outerSource
    rw [←material i,preimage_image_eq _ b.embedding.injective]
end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.labels_of_marked_annuli
