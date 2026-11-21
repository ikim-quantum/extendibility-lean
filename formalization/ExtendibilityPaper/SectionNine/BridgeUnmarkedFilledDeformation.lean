import ExtendibilityPaper.SectionNine.BridgeFilledBallScale

/-! Lemma 9.4 at the original prescribed radius for unmarked material
presentations. The endpoint outer fillings only need to be tame balls
in the manuscript's region sense. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] {b : SmoothBoundary d M N} {R r δ : ℝ}

private theorem original_face (p : Point b R) (a : MarkedAnnularEnd p.f)
    (near : ∀ n, a.mark (n,1)∈interior a.source) :
    p.f.boundaryMap '' (b.inclusion ⁻¹' a.outerSource)=frontier a.outer.image := by
  let : T2Space N := b.embedding.t2Space
  obtain ⟨j,_,mark,face,_⟩ := a.exposed_boundary_label p near
  have h : b.inclusion '' range j=a.outerSource := by
    rw [←range_comp]; exact congrArg range (funext mark)
  rw [←h,preimage_image_eq _ b.embedding.injective,←range_comp,face]

private theorem endpoint_slice {p : Point b R} {n : Bool → RoundBall.Boundary d → N}
    (hr : 0<r) (sub : r≤R) (small : StandardOuterSlice n δ (p.restrictScale hr sub))
    (F : Bool → SmoothDiskEmbedding d) (tame : ∀ i, (F i).toImmersedRegion.IsTame R)
    (face : ∀ i,range (p.f.boundaryMap ∘ n i)=frontier (F i).image) :
    FilledOuterSlice n δ p := by
  obtain ⟨D,std,gap⟩ := small
  have eq (i) : (D i).image=(F i).image := by
    apply FilledDiskExterior.compact_body_of_disk_frontier _ (D i).isCompact_image (D i).interior_image_nonempty
    rw [(F i).boundaryMap_range_eq_frontier,←face i,←(std i).2.2.1]
    exact Subset.rfl
  refine ⟨F,fun i => ⟨tame i,(std i).2.1,face i,?_⟩,?_⟩
  · rw [←eq i]
    exact (std i).2.2.2
  · simpa only [eq] using gap

variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M'] {b' : SmoothBoundary d M' N'}

/-- At every time the host and both inward-filled balls have their original
tame radius. The marked ends can overlap and the exact lower bound on their
separation is preserved. The source presentations are unmarked. -/
theorem unmarked_filled_bridge_deformation (hd : 2≤d) (p : Point b R) (q : Point b' R)
    (P : PuncturedPresentation d M N) (Q : PuncturedPresentation d M' N')
    (a : Bool → MarkedAnnularEnd p.f) (c : Bool → MarkedAnnularEnd q.f)
    (apart : Disjoint (a false).source (a true).source) (apart' : Disjoint (c false).source (c true).source)
    (near : ∀ i n, (a i).mark (n,1)∈interior (a i).source)
    (near' : ∀ i n, (c i).mark (n,1)∈interior (c i).source)
    (tame : ∀ i, (a i).outer.toImmersedRegion.IsTame R) (tame' : ∀ i, (c i).outer.toImmersedRegion.IsTame R)
    (pos : 0≤δ) (gap : ∀ x∈(a false).outer.image, ∀ y∈(a true).outer.image, δ≤dist x y)
    (gap' : ∀ x∈(c false).outer.image, ∀ y∈(c true).outer.image, δ≤dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i)=b.inclusion ⁻¹' (a i).outerSource) ∧
      (∀ i, e.boundary '' range (labels i)=b'.inclusion ⁻¹' (c i).outerSource) ∧
      FilledOuterConnection labels δ p (e.point q) := by
  obtain ⟨s,hs,sub,e,L,start,endmark,H⟩ := unmarked_bridge_deformation_some_radius hd p q P Q a c apart apart'
    near near' pos gap gap'
  have eq : e.point (q.restrictScale hs sub)=(e.point q).restrictScale hs sub :=
    Point.eq_of_map_eq _ _ (fun _ => rfl)
  rw [eq] at H
  have proof := H
  obtain ⟨path,h₀,h₁,_,faces⟩ := proof
  have left : StandardOuterSlice L δ (p.restrictScale hs sub) := h₀ ▸ faces 0
  have right : StandardOuterSlice L δ ((e.point q).restrictScale hs sub) := h₁ ▸ faces 1
  refine ⟨e,L,start,endmark,restore_filled_connection hs sub pos
    (endpoint_slice hs sub left (fun i => (a i).outer) tame ?_)
    (endpoint_slice hs sub right (fun i => (c i).outer) tame' ?_) H⟩
  · intro i
    rw [range_comp,start i]
    exact original_face p (a i) (near i)
  · intro i
    have exchange : (e.point q).f.boundaryMap ∘ L i = q.f.boundaryMap ∘ (e.boundary ∘ L i) :=
      funext fun z => DFunLike.congr_fun (e.boundaryMap_eq q.f q.boundary_eq) (L i z)
    rw [exchange,range_comp,range_comp,endmark i]
    exact original_face q (c i) (near' i)

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.unmarked_filled_bridge_deformation
