import ExtendibilityPaper.SectionNine.BridgeCapMaterialPunctures
import ExtendibilityPaper.SectionNine.BridgeCapConnectedPuncturesInterior

/-! Recover the two holes of a connected material bridge from its two labeled
outer faces alone. No cover of the source by physical shells and the tube is
used. The interior of the connected source is connected and dense, and the
material realization sends it off the boundary of each filled hole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry TameParameterSpace

section Punctures
variable {m : ℕ} {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {S : StandardAttachment F G c} {f : ImmersedRegion (m+1) M N}

theorem StandardAttachment.hole_subset_capOpen (S : StandardAttachment F G c) (i : Bool) :
    S.hole i ⊆ S.capOpen i :=
  (image_mono (closedBall_subset_closedBall (by norm_num : (1/2:ℝ)≤1))).trans (S.filled_cap_inside i)

theorem StandardAttachment.disjoint_holes (S : StandardAttachment F G c) {i j : Bool} (ne : i≠j) :
    Disjoint (S.hole i) (S.hole j) := by
  apply Disjoint.mono (S.hole_subset_capOpen i) (S.hole_subset_capOpen j)
  cases i <;> cases j <;> first | exact (ne rfl).elim | exact S.cap_disjoint | exact S.cap_disjoint.symm

theorem StandardAttachment.frontier_hole_nonempty (S : StandardAttachment F G c) (i : Bool) :
    (frontier (S.hole i)).Nonempty := by
  have ne (j : Bool) : (S.hole j).Nonempty := (nonempty_closedBall.mpr (by norm_num)).image _
  refine nonempty_frontier_iff.mpr ⟨ne i,fun all => ?_⟩
  obtain ⟨z,hz⟩ := ne (!i)
  exact disjoint_left.mp (S.disjoint_holes (by cases i <;> simp : i≠!i)) (all ▸ mem_univ z) hz

namespace MaterialSheets
variable (L : MaterialSheets S f)

/-- A continuous injective material chart which follows the two labeled
boundary faces maps no point of a source component meeting the opposite
face into an open hole. Only the labels are located on the cap sheets. -/
theorem chart_avoids_hole [IsManifold (𝓡∂ (m+1)) ∞ M] {Y : Type*}
    (a : Bool → Y → M) (onCap : ∀ i n, a i n∈L.cap i)
    (onBoundary : ∀ i n, a i n∈(𝓡∂ (m+1)).boundary M)
    (face : ∀ i, range (f.map ∘ a i)=frontier (F i).image)
    {h : M → ℝ × Ambient m} (ch : Continuous h) (ih : Injective h)
    (onSheet : ∀ i x, x∈L.cap i → h x=S.annulus i (f.map x)) (x : M) (j : Bool)
    (meets : ∃ n, a (!j) n∈connectedComponent x) : h x∉interior (S.hole j) := by
  have labeled (i : Bool) := L.labeled_frontier (a i) i (onCap i) (face i) (onSheet i)
  have boundary : frontier (S.hole j) ⊆ h '' (𝓡∂ (m+1)).boundary M := by
    rw [←labeled j]
    rintro _ ⟨n,rfl⟩
    exact ⟨_,onBoundary j n,rfl⟩
  obtain ⟨n,hn⟩ := meets
  have out : h (a (!j) n)∉closure (S.hole j) := by
    rw [(S.compact_hole j).isClosed.closure_eq]
    intro hit
    have other : h (a (!j) n)∈S.hole (!j) :=
      (S.compact_hole (!j)).isClosed.frontier_subset (labeled (!j) ▸ mem_range_self n)
    exact disjoint_left.mp (S.disjoint_holes (by cases j <;> simp : j≠!j)) hit other
  exact ConnectedPunctures.component_avoids_interior (I := 𝓡∂ (m+1)) (n := ∞) (by simp) ch ih
    boundary hn out

/-- If every component of the source meets both labeled faces, then the
occupied set is disjoint from both open holes. -/
theorem occupied_disjoint_hole [NeZero m] [IsManifold (𝓡∂ (m+1)) ∞ M]
    {Y : Type*} (a : Bool → Y → M) (onCap : ∀ i n, a i n∈L.cap i)
    (onBoundary : ∀ i n, a i n∈(𝓡∂ (m+1)).boundary M)
    (face : ∀ i, range (f.map ∘ a i)=frontier (F i).image)
    (meets : ∀ x i, ∃ n, a i n∈connectedComponent x) (j : Bool) :
    Disjoint L.occupied (interior (S.hole j)) := by
  obtain ⟨h,sm,_,ih,im,onSheet,_⟩ := L.realize
  rw [←im,disjoint_left]
  rintro _ ⟨x,rfl⟩
  exact L.chart_avoids_hole a onCap onBoundary face sm.continuous ih onSheet x j (meets x (!j))

/-- Filling the two outer boundary components of a material bridge is
reversed by removing the open caps, if every component of the source meets
both labeled faces. The only other input beyond the sheets is that the
labeled faces consist of boundary points. -/
theorem puncture_capped_of_components [NeZero m] [IsManifold (𝓡∂ (m+1)) ∞ M]
    {Y : Type*} (a : Bool → Y → M) (onCap : ∀ i n, a i n∈L.cap i)
    (onBoundary : ∀ i n, a i n∈(𝓡∂ (m+1)).boundary M)
    (face : ∀ i, range (f.map ∘ a i)=frontier (F i).image)
    (meets : ∀ x i, ∃ n, a i n∈connectedComponent x) :
    L.capped \ (interior (S.hole false) ∪ interior (S.hole true))=L.occupied := by
  obtain ⟨h,_,_,_,im,onSheet,_⟩ := L.realize
  have boundary (i : Bool) : frontier (S.hole i) ⊆ L.occupied := by
    rw [←L.labeled_frontier (a i) i (onCap i) (face i) (onSheet i),←im]
    rintro _ ⟨n,rfl⟩
    exact mem_range_self (a i n)
  have avoid (j : Bool) := L.occupied_disjoint_hole a onCap onBoundary face meets j
  apply Subset.antisymm
  · rintro z ⟨hz,out⟩
    rcases hz with here|left|right
    · exact here
    · exact boundary false ⟨subset_closure left,fun hit => out (Or.inl hit)⟩
    · exact boundary true ⟨subset_closure right,fun hit => out (Or.inr hit)⟩
  · intro z hz
    exact ⟨Or.inl hz,fun hit => hit.elim (disjoint_left.mp (avoid false) hz)
      (disjoint_left.mp (avoid true) hz)⟩

/-- Both labeled faces are nonempty, so a connected source meets them. -/
theorem labels_meet_of_connected [NeZero m] [PreconnectedSpace M] {Y : Type*} (a : Bool → Y → M)
    (onCap : ∀ i n, a i n∈L.cap i) (face : ∀ i, range (f.map ∘ a i)=frontier (F i).image)
    (x : M) (i : Bool) : ∃ n, a i n∈connectedComponent x := by
  obtain ⟨h,_,_,_,_,onSheet,_⟩ := L.realize
  obtain ⟨z,hz⟩ := S.frontier_hole_nonempty i
  rw [←L.labeled_frontier (a i) i (onCap i) (face i) (onSheet i)] at hz
  obtain ⟨n,_⟩ := hz
  exact ⟨n,PreconnectedSpace.connectedComponent_eq_univ x ▸ mem_univ _⟩

/-- Filling the two outer boundary components of a connected material
bridge is reversed by removing the open caps. The only input beyond the
sheets is that the two labeled faces consist of boundary points. -/
theorem puncture_capped_of_connected [NeZero m] [IsManifold (𝓡∂ (m+1)) ∞ M] [PreconnectedSpace M]
    {Y : Type*} (a : Bool → Y → M) (onCap : ∀ i n, a i n∈L.cap i)
    (onBoundary : ∀ i n, a i n∈(𝓡∂ (m+1)).boundary M)
    (face : ∀ i, range (f.map ∘ a i)=frontier (F i).image) :
    L.capped \ (interior (S.hole false) ∪ interior (S.hole true))=L.occupied :=
  L.puncture_capped_of_components a onCap onBoundary face (L.labels_meet_of_connected a onCap face)

end MaterialSheets
end Punctures
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
