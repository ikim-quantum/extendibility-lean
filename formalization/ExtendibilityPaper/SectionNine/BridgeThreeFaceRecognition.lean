import ExtendibilityPaper.SectionNine.BridgeUnmarkedInterior
import ExtendibilityPaper.SectionNine.BridgeMaterialRecapping
import ExtendibilityPaper.SectionNine.BridgeCapConnectedPuncturesInterior

/-! The boundary faces determine an unmarked bridge chart. In particular
one need not determine the image of every interior material point when
constructing an auxiliary embedding of the handle attachment. -/
noncomputable section
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace CapHandle.ConnectedPunctures
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M] [PreconnectedSpace M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N]
  {b : SmoothBoundary d M N} {R : ℝ}
local notation "V" => Ambient d

/-- For an embedded connected material source whose three boundary faces
are the spheres of one disk and two disjoint disks strictly inside it,
the full material image is the closed punctured domain. -/
theorem punctured_image_of_three_faces (hd : 2≤d) (p : Point b R)
    (j : ImmersedRegion d M N) (inj : Injective j.map) (B : SmoothDiskEmbedding d)
    (H : Bool → SmoothDiskEmbedding d) (nest : ∀ i, (H i).image ⊆ interior B.image)
    (apart : Disjoint (H false).image (H true).image)
    (faces : range (j.map ∘ b.inclusion) = ⋃ k, filledFace B H k) :
    range j.map=B.image \ (interior (H false).image ∪ interior (H true).image) := by
  let S := range j.map
  let T := B.image \ (interior (H false).image ∪ interior (H true).image)
  have front : frontier S=⋃ k, filledFace B H k := (material_boundary_frontier p j inj).symm.trans faces
  have cs : IsClosed S := (isCompact_range j.map.contMDiff.continuous).isClosed
  have part (k : Option Bool) : filledFace B H k ⊆ frontier S := front ▸ subset_iUnion _ k
  have exterior : frontier B.image ⊆ S := (part none).trans cs.frontier_subset
  have holes (i : Bool) : frontier (H i).image ⊆ S := (part (some i)).trans cs.frontier_subset
  have marked : j.map '' (𝓡∂ d).boundary M = frontier S := by
    rw [←b.range_eq,←range_comp]; exact material_boundary_frontier p j inj
  have spherePoint (F : SmoothDiskEmbedding d) :
      F.boundaryMap (RoundBall.boundaryBasepoint d)∈frontier F.image :=
    F.boundaryMap_range_eq_frontier ▸ mem_range_self _
  obtain ⟨x,hx⟩ := exterior (spherePoint B)
  have side (K : SmoothDiskEmbedding d) (hK : frontier K.image ⊆ frontier S) :
      S ⊆ K.image ∨ S ⊆ (interior K.image)ᶜ := by
    have h := component_one_side (I:=𝓡∂ d) (n:=∞) (by simp) j.map.contMDiff.continuous inj
      (marked.symm ▸ hK) x
    simpa only [PreconnectedSpace.connectedComponent_eq_univ,image_univ,K.isClosed_image.closure_eq]
      using h
  have inBody : S⊆B.image := by
    rcases side B (part none) with a|a
    · exact a
    · have pt := spherePoint (H false)
      exact (a (holes false pt) (nest false ((H false).isClosed_image.frontier_subset pt))).elim
  have outside (i : Bool) : S⊆(interior (H i).image)ᶜ := by
    rcases side (H i) (part (some i)) with h|h
    · exact ((spherePoint B).2 (nest i (h (exterior (spherePoint B))))).elim
    · exact h
  have sub : S ⊆ T := fun _ h =>
    ⟨inBody h,fun k => k.elim (outside false h) (outside true h)⟩
  have it : interior T=interior B.image \ ((H false).image ∪ (H true).image) := by
    simp only [T,Set.sdiff_eq,interior_inter,interior_compl,closure_union,
      (H false).closure_interior_image,(H true).closure_interior_image]
  have connB : IsPreconnected (interior B.image) := by
    obtain ⟨_,_,_,L,_,_,_,_,round,_⟩ := ((FilledDiskExterior.roundifiable B).change_center 0).exists_prescribed_radius zero_lt_one
    let e := (L 1).toHomeomorph
    have one : e '' B.image=closedBall (0:V) 1 := round
    have im : e '' interior B.image=ball (0:V) 1 := by rw [e.image_interior,one,interior_closedBall _ one_ne_zero]
    have c : IsPreconnected (e '' interior B.image) := im ▸ isPreconnected_ball
    simpa only [preimage_image_eq _ e.injective] using c.preimage_of_isOpenMap e.injective e.isOpenMap
      (by rw [e.surjective.range_eq]; exact subset_univ _)
  have chamber : IsPreconnected (interior T) := by
    rw [it,←Set.sdiff_sdiff]
    exact open_complement_disk_preconnected hd (H true) (isOpen_interior.sdiff (H false).isClosed_image)
      (open_complement_disk_preconnected hd (H false) isOpen_interior connB (nest false))
      (fun _ h => ⟨nest true h,fun k => disjoint_left.mp apart k h⟩)
  have ft : frontier S=frontier T := front.trans (punctured_frontier B H nest apart).symm
  have cov : interior T ⊆ interior S ∪ Sᶜ := by
    intro y hy
    by_cases ys : y∈S
    · left
      by_contra hi
      have t := ft ▸ (show y∈frontier S from ⟨subset_closure ys,hi⟩)
      exact t.2 hy
    · exact Or.inr ys
  have neM : Nonempty M := ⟨x⟩
  obtain ⟨z,hz⟩ := (dense_interior (I:=𝓡∂ d) (M:=M) (n:=∞) (by simp)).nonempty
  have is : j.map z ∈ interior S := by
    by_contra off
    have hs : j.map z ∈ frontier S := ⟨subset_closure (mem_range_self z),off⟩
    obtain ⟨q,hq,eq⟩ := marked.symm ▸ hs
    exact disjoint_left.mp ((𝓡∂ d).disjoint_interior_boundary (M:=M)) hz (inj eq ▸ hq)
  have all : interior T ⊆ S := by
    rcases chamber.subset_or_subset isOpen_interior cs.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) cov with h|h
    · exact h.trans interior_subset
    · exact (h (interior_mono sub is) (interior_subset is)).elim
  apply Subset.antisymm sub
  intro y hy
  by_cases hi : y∈interior T
  · exact all hi
  · exact cs.frontier_subset (ft.symm ▸ (show y∈frontier T from ⟨subset_closure hy,hi⟩))

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.punctured_image_of_three_faces
