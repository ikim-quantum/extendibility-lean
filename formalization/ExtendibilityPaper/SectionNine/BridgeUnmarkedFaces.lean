import ExtendibilityPaper.SectionNine.BridgeMaterialBoundaryFrontier
import ExtendibilityPaper.SectionNine.BridgeMarkedOuterFaces
import ExtendibilityPaper.Geometry.SmoothDiskRegularClosed

/-! Recognizing the image of an exposed annular boundary under an
unmarked smooth embedding into a disk with two holes. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame

private theorem single_face {X Y ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [Finite ι] (f : X → Y) (cf : Continuous f)
    (fi : Injective f) (S : Set X) (cl : IsClopen S) (cs : IsConnected S)
    (D : ι → Set Y) (cd : ∀ i, IsClosed (D i)) (conn : ∀ i, IsPreconnected (D i))
    (apart : Pairwise (fun i j => Disjoint (D i) (D j))) (cover : range f = ⋃ i, D i) :
    ∃ i, f '' S = D i := by
  classical
  obtain ⟨x,hx⟩ := cs.nonempty
  obtain ⟨i,hit⟩ := mem_iUnion.mp (cover ▸ mem_range_self (f:=f) x)
  let U := ⋃ k : {l : ι // l≠i}, D k.val
  have sep : Disjoint (D i) U := by
    apply disjoint_left.mpr
    intro y hy hU
    obtain ⟨k,hk⟩ := mem_iUnion.mp hU
    exact disjoint_left.mp (apart k.property.symm) hy hk
  have partition : range f ⊆ D i ∪ U := by
    rw [cover]
    intro y hy
    obtain ⟨l,hl⟩ := mem_iUnion.mp hy
    by_cases h : l=i
    · exact Or.inl (h ▸ hl)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨l,h⟩,hl⟩)
  have chooseSide {A B C : Set Y} (pre : IsPreconnected A) (b : IsClosed B) (c : IsClosed C)
      (bc : Disjoint B C) (sub : A ⊆ B∪C) (atB : (A∩B).Nonempty) : A ⊆ B := by
    obtain first|second := isPreconnected_iff_subset_of_disjoint_closed.mp pre B C b c sub
      (by rw [bc.inter_eq, inter_empty])
    · exact first
    · obtain ⟨y,hA,hB⟩ := atB
      exact (disjoint_left.mp bc hB (second hA)).elim
  refine ⟨i,Subset.antisymm (chooseSide (cs.isPreconnected.image f cf.continuousOn) (cd i)
    (isClosed_iUnion_of_finite fun k : {l : ι // l≠i} => cd k.val) sep ((image_subset_range _ _).trans partition)
    ⟨f x,mem_image_of_mem f hx,hit⟩) ?_⟩
  have split : D i ⊆ f '' S ∪ f '' Sᶜ := by
    intro y hy
    obtain ⟨z,rfl⟩ := cover.symm ▸ (mem_iUnion.mpr ⟨i,hy⟩ : y ∈ ⋃ i, D i)
    by_cases hz : z∈S
    · exact Or.inl (mem_image_of_mem _ hz)
    · exact Or.inr (mem_image_of_mem _ hz)
  exact chooseSide (conn i) (cl.isClosed.isCompact.image cf).isClosed
    (cl.compl.isClosed.isCompact.image cf).isClosed (by
      apply disjoint_left.mpr
      rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
      exact hw (fi eq ▸ hz)) split ⟨f x,hit,mem_image_of_mem f hx⟩

variable {d : ℕ} [NeZero d]
local notation "V" => Ambient d
def filledFace (B : SmoothDiskEmbedding d) (H : Bool → SmoothDiskEmbedding d) :
    Option Bool → Set V := Option.elim' (frontier B.image) (fun i => frontier (H i).image)

theorem punctured_frontier (B : SmoothDiskEmbedding d) (H : Bool → SmoothDiskEmbedding d)
    (nested : ∀ i, (H i).image ⊆ interior B.image) (apart : Disjoint (H false).image (H true).image) :
    frontier (B.image \ (interior (H false).image ∪ interior (H true).image)) =
      ⋃ i, filledFace B H i := by
  have cl : IsClosed (B.image \ (interior (H false).image ∪ interior (H true).image)) := B.isClosed_image.sdiff (isOpen_interior.union isOpen_interior)
  rw [frontier,cl.closure_eq]
  simp only [sdiff_eq,interior_inter,interior_compl,closure_union,
    (H false).closure_interior_image,(H true).closure_interior_image]
  ext x
  have n₀ := @nested false x
  have n₁ := @nested true x
  have ds : x∈(H false).image → x∈(H true).image → False := fun h k => disjoint_left.mp apart h k
  have iB := @interior_subset _ _ B.image x
  have i₀ := @interior_subset _ _ (H false).image x
  have i₁ := @interior_subset _ _ (H true).image x
  simp only [mem_inter_iff,mem_compl_iff,mem_union,mem_iUnion]
  have test (k : Option Bool) : x∈filledFace B H k ↔
      match k with
      | none => x∈B.image ∧ x∉interior B.image
      | some i => x∈(H i).image ∧ x∉interior (H i).image := by
    cases k with
    | none => exact (show x∈frontier B.image ↔ _ by rw [frontier,B.isClosed_image.closure_eq]; rfl)
    | some i => exact (show x∈frontier (H i).image ↔ _ by rw [frontier,(H i).isClosed_image.closure_eq]; rfl)
  constructor
  · intro h
    by_cases o : x∈interior B.image
    · by_cases l : x∈(H false).image
      · exact ⟨some false,(test _).mpr (by dsimp; tauto)⟩
      · exact ⟨some true,(test _).mpr (by dsimp; tauto)⟩
    · exact ⟨none,(test _).mpr (by dsimp; tauto)⟩
  · rintro ⟨k,h⟩
    rw [test] at h
    cases k with
    | none => dsimp only at h; tauto
    | some k => cases k <;> dsimp only at h <;> tauto

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N]
  {b : SmoothBoundary d M N} {r : ℝ}

theorem boundary_label_has_one_face (hd : 2≤d) (p : Point b r) (j : ImmersedRegion d M N)
    (inj : Injective j.map) (B : SmoothDiskEmbedding d) (H : Bool → SmoothDiskEmbedding d)
    (nested : ∀ i, (H i).image ⊆ interior B.image) (apart : Disjoint (H false).image (H true).image)
    (body : range j.map=B.image \ (interior (H false).image ∪ interior (H true).image))
    (label : RoundBall.Boundary d → N) (op : IsOpenEmbedding label) :
    ∃ i, j.map '' (b.inclusion '' range label)=filledFace B H i := by
  let : T2Space N := b.embedding.t2Space
  let : CompactSpace N := b.compactSpace
  have dim : 1 < Module.rank ℝ V := Module.one_lt_rank_of_one_lt_finrank (by simpa [Ambient] using (show 1<d by omega))
  let : PreconnectedSpace (RoundBall.Boundary d) := isPreconnected_iff_preconnectedSpace.mp
    (isPathConnected_sphere dim 0 zero_le_one).isConnected.isPreconnected
  have three := (material_boundary_frontier p j inj).trans
    ((congrArg frontier body).trans (punctured_frontier B H nested apart))
  have conn (K : SmoothDiskEmbedding d) : IsPreconnected (frontier K.image) := by
    rw [←K.boundaryMap_range_eq_frontier]; exact isPreconnected_range K.boundaryMap.contMDiff.continuous
  have ds (i : Bool) : Disjoint (frontier B.image) (frontier (H i).image) :=
    disjoint_left.mpr fun _ h k => h.2 (nested _ ((H i).isClosed_image.frontier_subset k))
  have dh := apart.mono (H false).isClosed_image.frontier_subset (H true).isClosed_image.frontier_subset
  have pair : Pairwise (fun i k => Disjoint (filledFace B H i) (filledFace B H k)) := by
    intro i k ne
    cases i with
    | none => cases k with
      | none => exact (ne rfl).elim
      | some u => exact ds u
    | some u => cases k with
      | none => exact (ds u).symm
      | some v => cases u <;> cases v <;> first | exact (ne rfl).elim | exact dh | exact dh.symm
  let : Nonempty (RoundBall.Boundary d) := ⟨⟨RoundBall.e0 d,mem_sphere_zero_iff_norm.mpr (RoundBall.norm_e0 d)⟩⟩
  have ss : IsConnected (range label) := ⟨range_nonempty _,isPreconnected_range op.continuous⟩
  obtain ⟨i,eq⟩ := single_face (j.map ∘ b.inclusion) (j.map.contMDiff.continuous.comp b.inclusion.contMDiff.continuous)
    (inj.comp b.embedding.injective) (range label) ⟨(isCompact_range op.continuous).isClosed,op.isOpen_range⟩ ss
    (filledFace B H) (by rintro (_|i) <;> exact isClosed_frontier) (by rintro (_|i) <;> exact conn _) pair three
  exact ⟨i,by rwa [←image_comp]⟩

/-- A smooth chart for the unmarked twice-punctured domain automatically
takes every exposed marked annular end onto one entire boundary sphere. -/
theorem marked_end_has_one_face (hd : 2≤d) (p : Point b r) (j : ImmersedRegion d M N)
    (inj : Injective j.map) (B : SmoothDiskEmbedding d) (H : Bool → SmoothDiskEmbedding d)
    (nested : ∀ i, (H i).image ⊆ interior B.image) (apart : Disjoint (H false).image (H true).image)
    (body : range j.map=B.image \ (interior (H false).image ∪ interior (H true).image))
    (a : MarkedAnnularEnd p.f) (near : ∀ n, a.mark (n,1)∈interior a.source) :
    ∃ i, j.map '' a.outerSource=filledFace B H i := by
  let : T2Space N := b.embedding.t2Space
  obtain ⟨label,op,mark,_⟩ := a.exposed_boundary_label p near
  have trans : b.inclusion '' range label=a.outerSource := by
    rw [←range_comp]; exact congrArg range (funext mark)
  rw [←trans]
  exact boundary_label_has_one_face hd p j inj B H nested apart body label op

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.marked_end_has_one_face
