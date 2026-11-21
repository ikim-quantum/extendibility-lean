import ExtendibilityPaper.SectionNine.BridgeManuscriptDeformingBridges

/-! The physical annuli and the tube determine which side of each outer
sphere the material occupies. Only the attaching incidences at the inner
spheres enter this argument. -/
noncomputable section
open Set Filter Topology
open scoped Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N]
  [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

/-- Build the standard ends from the physical decomposition. The tube may
overlap either annulus in the ambient image. Its intersections in the
material manifold must map to the corresponding inner attaching spheres. -/
def StandardEnds.ofInnerAttachments (outer inner : Bool → SmoothDiskEmbedding d)
    (nested : ∀ i, (inner i).image ⊆ interior (outer i).image)
    (piece : Bool → Set M) (compact : ∀ i, IsCompact (piece i))
    (inj : ∀ i, Set.InjOn f.map (piece i))
    (shell : ∀ i, f.map '' piece i = (outer i).image \ interior (inner i).image)
    (apart : Disjoint (piece false) (piece true)) (tube : Set M) (closed : IsClosed tube)
    (cover : ∀ x, x ∈ piece false ∪ piece true ∪ tube)
    (seam : ∀ i, Set.MapsTo f.map (piece i ∩ tube) (frontier (inner i).image)) :
    StandardEnds f where
  outer := outer
  inner := inner
  nested := nested
  piece := piece
  compact := compact
  injOn := inj
  shell := shell
  disjoint := apart
  inward := by
    intro i x hx face
    have offTube : x ∉ tube := by
      intro ht
      have hi := seam i ⟨hx, ht⟩
      have hclosed := (inner i).isClosed_image.closure_eq
      exact face.2 (nested i (hclosed ▸ hi.1))
    have apart' : Disjoint (piece i) (piece (!i)) := by
      cases i
      · exact apart
      · exact apart.symm
    have offOther : x ∉ piece (!i) := fun h => Set.disjoint_left.mp apart' hx h
    filter_upwards [closed.isOpen_compl.mem_nhds offTube,
      (compact (!i)).isClosed.isOpen_compl.mem_nhds offOther] with y ht ho
    have hy : y ∈ piece i := by
      rcases cover y with (h | h) | h
      · cases i
        · exact h
        · exact False.elim (ho h)
      · cases i
        · exact False.elim (ho h)
        · exact h
      · exact False.elim (ht h)
    exact ((shell i).subset (mem_image_of_mem f.map hy)).1

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.ofInnerAttachments
