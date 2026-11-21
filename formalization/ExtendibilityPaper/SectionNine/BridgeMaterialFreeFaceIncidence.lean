import ExtendibilityPaper.SectionNine.BridgeMaterialFreeFaceIncidenceBoundary
import ExtendibilityPaper.SectionNine.BridgePhysicalCappedDiagramPrinted
import ExtendibilityPaper.Geometry.SmoothDiskRegularClosed

/-! The free part of the inner sphere of an annular piece lies in the
boundary of the source.

For a `ThreePieceSource` on a manifold `M` modelled on the closed
half-space, `faceDisk T i` is the physical image of the contact set of the
handle with the annular piece `i`, a subset of the inner sphere, and
`faceInterior T i` is its interior relative to that sphere. No parameter of
the disk is used.

* `free_point_mem_boundary`: a point of the annular piece on the inner
  sphere which is not in the handle is a boundary point of `M`. Near such a
  point `M` is the annular piece, which the physical position embeds onto a
  set with the sphere point not in its interior.
* `mem_boundary_of_not_faceInterior`: every point of the annular piece
  whose physical position lies on the inner sphere outside the relative
  interior of the disk is a boundary point, when the boundary is closed.
  Such a point is a limit of points of the first kind. This includes the
  rim of the disk. -/
noncomputable section
open Set Metric Topology Function Filter
open scoped Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
variable {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]
  (T : ThreePieceSource m M) (i : Bool)

/-- The attaching disk of the handle on the inner sphere of piece `i`. -/
def faceDisk : Set (Ambient (m+1)) := T.pos '' (T.ann i ∩ range T.tube)

/-- The interior of the attaching disk relative to the inner sphere. -/
def faceInterior : Set (Ambient (m+1)) :=
  {σ | σ∈frontier (T.inner i).image ∧
    ∃ O : Set (Ambient (m+1)), IsOpen O ∧ σ∈O ∧ O ∩ frontier (T.inner i).image ⊆ faceDisk T i}

theorem sphere_subset_shell :
    frontier (T.inner i).image ⊆ (T.outer i).image \ interior (T.inner i).image := fun _ hσ =>
  ⟨interior_subset (T.nested i ((T.inner i).isClosed_image.frontier_subset hσ)),hσ.2⟩

theorem mem_ann_of_not {y : M} (h : y∉range T.tube) (h' : y∉T.ann (!i)) : y∈T.ann i := by
  rcases T.cover y with ht|⟨k,hk⟩
  · exact absurd ht h
  · cases i <;> cases k
    · exact hk
    · exact absurd hk h'
    · exact absurd hk h'
    · exact hk

variable [T2Space M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]

/-- **Free points of the inner sphere are boundary points.** -/
theorem free_point_mem_boundary {x : M} (hx : x∈T.ann i)
    (hS : T.pos x∈frontier (T.inner i).image) (off : x∉range T.tube) :
    x∈(𝓡∂ (m+1)).boundary M := by
  by_contra notB
  have closedT : IsClosed (range T.tube) := (isCompact_range T.continuous_tube).isClosed
  have closedO : IsClosed (T.ann (!i)) := (T.isCompact_ann (!i)).isClosed
  have other : x∉T.ann (!i) := by
    intro h
    cases i
    · exact Set.disjoint_left.mp T.disjoint hx h
    · exact Set.disjoint_left.mp T.disjoint h hx
  have openW : IsOpen (range T.tube ∪ T.ann (!i))ᶜ := (closedT.union closedO).isOpen_compl
  have xW : x∈(range T.tube ∪ T.ann (!i))ᶜ := fun h => h.elim off other
  have Wsub : (range T.tube ∪ T.ann (!i))ᶜ ⊆ T.ann i := fun y hy =>
    mem_ann_of_not T i (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h))
  have nhd := interior_point_image_nhds notB (openW.mem_nhds xW) T.continuous_pos.continuousOn
    ((T.injOn_ann i).mono Wsub)
  have cl : T.pos x∈closure (interior (T.inner i).image) := by
    rw [(T.inner i).closure_interior_image]
    exact (T.inner i).isClosed_image.frontier_subset hS
  obtain ⟨u,⟨y,hy,rfl⟩,uint⟩ := mem_closure_iff_nhds.mp cl _ nhd
  have inShell : T.pos y∈(T.outer i).image \ interior (T.inner i).image := by
    rw [←T.shell i]
    exact mem_image_of_mem _ (Wsub hy)
  exact inShell.2 uint

/-- **Outside the relative interior of the attaching disk, the inner sphere
of the annular piece lies in the boundary.** -/
theorem mem_boundary_of_not_faceInterior (closedB : IsClosed ((𝓡∂ (m+1)).boundary M)) {x : M}
    (hx : x∈T.ann i) (hS : T.pos x∈frontier (T.inner i).image)
    (out : T.pos x∉faceInterior T i) : x∈(𝓡∂ (m+1)).boundary M := by
  rw [←closedB.closure_eq,mem_closure_iff_nhds]
  intro V hV
  haveI : Nonempty M := ⟨x⟩
  have cinv := continuousOn_invFunOn (T.isCompact_ann i) T.continuous_pos.continuousOn
    (T.injOn_ann i)
  have back : ∀ k∈T.ann i, invFunOn T.pos (T.ann i) (T.pos k)=k :=
    fun k hk => (T.injOn_ann i).leftInvOn_invFunOn hk
  have pre : invFunOn T.pos (T.ann i) ⁻¹' V∈𝓝[T.pos '' T.ann i] (T.pos x) :=
    cinv (T.pos x) (mem_image_of_mem _ hx) (by rw [back x hx]; exact hV)
  obtain ⟨O,openO,xO,sub⟩ := mem_nhdsWithin.mp pre
  have notSub : ¬ (O ∩ frontier (T.inner i).image ⊆ faceDisk T i) :=
    fun h => out ⟨hS,O,openO,xO,h⟩
  obtain ⟨σ',⟨σO,σS⟩,σD⟩ := not_subset.mp notSub
  obtain ⟨x',hx',rfl⟩ : σ'∈T.pos '' T.ann i := by
    rw [T.shell i]
    exact sphere_subset_shell T i σS
  have off : x'∉range T.tube := fun h => σD ⟨x',⟨hx',h⟩,rfl⟩
  have inV : x'∈V := by
    have mem := sub ⟨σO,mem_image_of_mem _ hx'⟩
    change invFunOn T.pos (T.ann i) (T.pos x')∈V at mem
    rwa [back x' hx'] at mem
  exact ⟨x',inV,free_point_mem_boundary T i hx' σS off⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence.free_point_mem_boundary
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence.mem_boundary_of_not_faceInterior
