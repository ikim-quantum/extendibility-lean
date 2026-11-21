import ExtendibilityPaper.SectionNine.BridgeManuscriptDeformingBridges
import ExtendibilityPaper.SectionNine.BridgeManuscriptOuterNeighborhood

/-! The neighborhood clause for the outer spheres of the standard ends of a
bridge.

The outer sphere `A.outerSphere i` of a standard end is an open set of
boundary points of the source. Labels whose range is its preimage in the
boundary, as produced by the deformation of Lemma 9.4, therefore have open
range, and they cover the sphere. Along every standard connection of such
labels each slice is standard in the sense of the manuscript at the spheres
`A.outerSphere i` themselves: the immersion embeds each sphere onto the
frontier of a disk bounded by a tame embedded hypersurface at the radius
`R` of the bridge and maps an open neighborhood of the sphere in the source
into that disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame

variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N] [T2Space M] {b : SmoothBoundary d M N} {R δ : ℝ}
  {p w : Point b R} {labels : Bool → RoundBall.Boundary d → N}

/-- The outer sphere of a standard end consists of boundary points of the
source and is open in the boundary. -/
theorem StandardEnds.isOpen_preimage_outerSphere (A : StandardEnds p.f) (i : Bool) :
    IsOpen (b.inclusion ⁻¹' A.outerSphere i) ∧ A.outerSphere i ⊆ range b.inclusion := by
  rw [← A.marked_outerSource]
  exact isOpen_preimage_outerSource p (A.marked i) (A.marked_near i)

/-- The labels of the outer spheres of the standard ends have open range
and cover those spheres. -/
theorem StandardEnds.labels_open (A : StandardEnds p.f)
    (start : ∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i) (i : Bool) :
    IsOpen (range (labels i)) ∧ b.inclusion '' range (labels i) = A.outerSphere i := by
  obtain ⟨op,sub⟩ := A.isOpen_preimage_outerSphere i
  exact ⟨start i ▸ op,by rw [start i,image_preimage_eq_of_subset sub]⟩

/-- At every time of a standard connection of the labels of the standard
ends, the immersion maps an open neighborhood of each outer sphere into
the disk of that time. -/
theorem StandardEnds.neighborhood_connection (A : StandardEnds p.f)
    (start : ∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i)
    (h : StandardConnection labels δ p w) : StandardNeighborhoodConnection labels δ p w :=
  h.neighborhood fun i => (A.labels_open start i).1

/-- The projection for Lemma 9.4. Along the same path, every slice of a
standard connection of the labels of the standard ends is standard in the
sense of the manuscript at the outer spheres `A.outerSphere i`. -/
theorem StandardEnds.literal_path (A : StandardEnds p.f)
    (start : ∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i)
    (h : StandardConnection labels δ p w) :
    ∃ H : ℝ → Point b R, H 0 = p ∧ H 1 = w ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
      ∀ t, StandardOuterSlice labels δ (H t) ∧ LiteralStandardSlice A.outerSphere δ (H t) :=
  h.literal_path (fun i => (A.labels_open start i).1) (fun i => (A.labels_open start i).2)

theorem StandardEnds.literal_connection (A : StandardEnds p.f)
    (start : ∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i)
    (h : StandardConnection labels δ p w) : LiteralStandardConnection A.outerSphere δ p w :=
  h.literal (fun i => (A.labels_open start i).1) (fun i => (A.labels_open start i).2)

/-- The same neighborhoods when the fillings are only tame regions. -/
theorem StandardEnds.filled_neighborhood_connection (A : StandardEnds p.f)
    (start : ∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i)
    (h : FilledOuterConnection labels δ p w) : FilledNeighborhoodConnection labels δ p w :=
  h.neighborhood fun i => (A.labels_open start i).1

/-- At the initial bridge the neighborhood of each outer sphere is mapped
into the prescribed outer disk of its end. -/
theorem StandardEnds.start_neighborhood (A : StandardEnds p.f)
    (start : ∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i)
    (h : StandardOuterSlice labels δ p) (i : Bool) :
    ∃ U : Set M, IsOpen U ∧ A.outerSphere i ⊆ U ∧ MapsTo p.f.map U (A.outer i).image := by
  have face (k : Bool) : range (p.f.boundaryMap ∘ labels k) = frontier (A.outer k).image := by
    have read : range (p.f.boundaryMap ∘ labels k) = p.f.map '' (b.inclusion '' range (labels k)) := by
      rw [image_image,← range_comp]
      exact congrArg range (funext fun z => boundaryMap_eq_map_inclusion p (labels k z))
    rw [read,(A.labels_open start k).2]
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro y hy
      have shell : y ∈ p.f.map '' A.piece k := by
        rw [A.shell k]
        exact ⟨(A.outer k).isClosed_image.frontier_subset hy,
          fun hin => hy.2 (A.nested k (interior_subset hin))⟩
      obtain ⟨x,hx,rfl⟩ := shell
      exact ⟨x,⟨hx,hy⟩,rfl⟩
  obtain ⟨U,opU,sub,maps⟩ := h.neighborhood_of_filling (fun k => (A.labels_open start k).1)
    A.outer face i
  exact ⟨U,opU,(A.labels_open start i).2 ▸ sub,maps⟩

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.isOpen_preimage_outerSphere,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.labels_open,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.neighborhood_connection,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.literal_path,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.literal_connection,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.filled_neighborhood_connection,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.start_neighborhood] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.labels_open
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.literal_path
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.start_neighborhood
