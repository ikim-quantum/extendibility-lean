import ExtendibilityPaper.SectionNine.BridgeInwardSectorTransferPath
import ExtendibilityPaper.SectionNine.BridgeUnmarkedFilledDeformation
import ExtendibilityPaper.SectionNine.BridgeInwardExteriorGapDisk
import ExtendibilityPaper.Geometry.SmoothDiskReach

/-! Two-sided tameness of the outer boundaries in Lemma 9.4, at the
endpoints and along the deformation.

The manuscript calls an outer boundary standard when it is a tame embedded
hypersurface bounding a ball that contains the image of a neighborhood of
the boundary. A tame embedded hypersurface has a two-sided normal tube.
Under the embedding convention in Section 5, the outer sphere inherits
this tube from its annulus, as proved in `BridgeManuscriptDeformingBridgesExact`.
The variant here also treats a shell with a curvature bound and an inward
collar at the full radius when its two-sided tube is known at a smaller radius.

For unmarked presentations and prescribed endpoint fillings that are tame
regions at the radius `R` of the bridge and have two-sided normal tubes at
a radius `e ≤ R`, the deformation of Lemma 9.4 keeps the inward collar at
`R` and the two-sided tube at this same `e` at every time, with the
original separation. For `e = R` every slice is standard in the literal
sense of the manuscript.

The exterior condition on the endpoints is necessary. A deformation with
two-sided radius `e` along the whole path forces reach `e` of both labeled
outer spheres at both endpoints. Inward tameness at `R` gives no such
radius proportional to `R`, by the planar disks with a narrow exterior gap
of `BridgeInwardExteriorGapDisk`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame

section Slices
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R r δ e : ℝ} {n : Bool → RoundBall.Boundary d → N}

/-- With the exterior radius equal to the radius of the host, a slice is
standard in the two-sided sense. -/
theorem InwardOuterSlice.standard {p : Point b R} (h : InwardOuterSlice n δ R p) :
    StandardOuterSlice n δ p := by
  obtain ⟨D,faces,gap⟩ := h
  exact ⟨D,fun i => ⟨(faces i).2.1,(faces i).2.2⟩,gap⟩

theorem inwardOuterSlice_self_iff {p : Point b R} :
    InwardOuterSlice n δ R p ↔ StandardOuterSlice n δ p :=
  ⟨InwardOuterSlice.standard,StandardOuterSlice.inward⟩

/-- Forgetting the exterior tube. -/
theorem InwardOuterSlice.filled {p : Point b R} (h : InwardOuterSlice n δ e p) :
    FilledOuterSlice n δ p := by
  obtain ⟨D,faces,gap⟩ := h
  exact ⟨D,fun i => ⟨(faces i).1,(faces i).2.2⟩,gap⟩

theorem InwardOuterSlice.mono {p : Point b R} (h : InwardOuterSlice n δ e p) {e' : ℝ}
    (pos : 0 < e') (le : e' ≤ e) : InwardOuterSlice n δ e' p := by
  obtain ⟨D,faces,gap⟩ := h
  exact ⟨D,fun i => ⟨(faces i).1,(faces i).2.1.mono pos le,(faces i).2.2⟩,gap⟩

/-- Every filling of a slice has the same image as a prescribed smooth disk
bounded by the labeled sphere. -/
theorem InwardOuterSlice.exists_filling {p : Point b R} (h : InwardOuterSlice n δ e p)
    (F : Bool → SmoothDiskEmbedding d)
    (face : ∀ i, range (p.f.boundaryMap ∘ n i) = frontier (F i).image) :
    ∃ D : Bool → SmoothDiskEmbedding d, ∀ i, (D i).image = (F i).image ∧
      (D i).toImmersedRegion.IsTame R ∧ (D i).IsTameBoundary e := by
  obtain ⟨D,faces,_⟩ := h
  refine ⟨D,fun i => ⟨?_,(faces i).1,(faces i).2.1⟩⟩
  apply FilledDiskExterior.compact_body_of_disk_frontier _ (D i).isCompact_image
    (D i).interior_image_nonempty
  rw [(F i).boundaryMap_range_eq_frontier,← face i,← (faces i).2.2.2.1]

/-- Necessity of the exterior condition on one slice. Each labeled outer
sphere has reach equal to the exterior radius. -/
theorem InwardOuterSlice.face_hasReach {p : Point b R} (h : InwardOuterSlice n δ e p) (i : Bool) :
    HasReach (range (p.f.boundaryMap ∘ n i)) e := by
  obtain ⟨D,faces,_⟩ := h
  rw [(faces i).2.2.2.1]
  exact (D i).frontier_hasReach (faces i).2.1

theorem InwardOuterSlice.filling_hasReach {p : Point b R} (h : InwardOuterSlice n δ e p)
    (F : Bool → SmoothDiskEmbedding d)
    (face : ∀ i, range (p.f.boundaryMap ∘ n i) = frontier (F i).image) (i : Bool) :
    HasReach (frontier (F i).image) e ∧ HasReach (F i).image e := by
  have reach : HasReach (frontier (F i).image) e := face i ▸ h.face_hasReach i
  exact ⟨reach,reach.of_frontier (F i).isCompact_image⟩

/-- A slice with inward-tame fillings acquires the exterior radius of any
prescribed two-sided fillings of the same labeled spheres. -/
theorem FilledOuterSlice.inward_of_exterior {p : Point b R} (h : FilledOuterSlice n δ p)
    (F : Bool → SmoothDiskEmbedding d) (tame : ∀ i, (F i).toImmersedRegion.IsTame R)
    (ext : ∀ i, (F i).IsTameBoundary e)
    (face : ∀ i, range (p.f.boundaryMap ∘ n i) = frontier (F i).image) :
    InwardOuterSlice n δ e p := by
  obtain ⟨D,std,gap⟩ := h
  have eq (i) : (D i).image = (F i).image := by
    apply FilledDiskExterior.compact_body_of_disk_frontier _ (D i).isCompact_image
      (D i).interior_image_nonempty
    rw [(F i).boundaryMap_range_eq_frontier,← face i,← (std i).2.2.1]
  refine ⟨F,fun i => ⟨tame i,ext i,(std i).2.1,face i,?_⟩,?_⟩
  · rw [← eq i]
    exact (std i).2.2.2
  · simpa only [eq] using gap

theorem InwardOuterConnection.standard {p q : Point b R} (h : InwardOuterConnection n δ R p q) :
    StandardConnection n δ p q := by
  obtain ⟨H,h₀,h₁,smooth,faces⟩ := h
  exact ⟨H,h₀,h₁,smooth,fun t => (faces t).standard⟩

theorem StandardConnection.inward {p q : Point b R} (h : StandardConnection n δ p q) :
    InwardOuterConnection n δ R p q := by
  obtain ⟨H,h₀,h₁,smooth,faces⟩ := h
  exact ⟨H,h₀,h₁,smooth,fun t => (faces t).inward⟩

/-- At the exterior radius `R` the deformation is one along which the outer
boundaries remain standard in the two-sided sense. -/
theorem inwardOuterConnection_self_iff {p q : Point b R} :
    InwardOuterConnection n δ R p q ↔ StandardConnection n δ p q :=
  ⟨InwardOuterConnection.standard,StandardConnection.inward⟩

theorem InwardOuterConnection.filled {p q : Point b R} (h : InwardOuterConnection n δ e p q) :
    FilledOuterConnection n δ p q := by
  obtain ⟨H,h₀,h₁,smooth,faces⟩ := h
  exact ⟨H,h₀,h₁,smooth,fun t => (faces t).filled⟩

theorem InwardOuterConnection.mono {p q : Point b R} (h : InwardOuterConnection n δ e p q)
    {e' : ℝ} (pos : 0 < e') (le : e' ≤ e) : InwardOuterConnection n δ e' p q := by
  obtain ⟨H,h₀,h₁,smooth,faces⟩ := h
  exact ⟨H,h₀,h₁,smooth,fun t => (faces t).mono pos le⟩

theorem InwardOuterConnection.start_slice {p q : Point b R} (h : InwardOuterConnection n δ e p q) :
    InwardOuterSlice n δ e p := by
  obtain ⟨H,h₀,_,_,faces⟩ := h
  exact h₀ ▸ faces 0

theorem InwardOuterConnection.finish_slice {p q : Point b R} (h : InwardOuterConnection n δ e p q) :
    InwardOuterSlice n δ e q := by
  obtain ⟨H,_,h₁,_,faces⟩ := h
  exact h₁ ▸ faces 1

/-- Necessity of the endpoint exterior conditions. A deformation with
exterior radius `e` at all times exists only if all four labeled endpoint
spheres have reach `e`. -/
theorem InwardOuterConnection.endpoint_faces_hasReach {p q : Point b R}
    (h : InwardOuterConnection n δ e p q) (i : Bool) :
    HasReach (range (p.f.boundaryMap ∘ n i)) e ∧ HasReach (range (q.f.boundaryMap ∘ n i)) e :=
  ⟨h.start_slice.face_hasReach i,h.finish_slice.face_hasReach i⟩

/-- The contrapositive for a prescribed initial filling. -/
theorem not_inwardOuterConnection_of_not_hasReach {p q : Point b R}
    (F : Bool → SmoothDiskEmbedding d)
    (face : ∀ i, range (p.f.boundaryMap ∘ n i) = frontier (F i).image) {i : Bool}
    (slit : ¬HasReach (frontier (F i).image) e) : ¬InwardOuterConnection n δ e p q :=
  fun h => slit (h.start_slice.filling_hasReach F face i).1

/-- The generic upgrade. A standard deformation at any smaller radius `r`
between the restricted endpoints, together with prescribed endpoint
fillings that are tame regions at `R` and have two-sided tubes at `e ≤ R`,
gives a deformation between the original endpoints with the inward collar
at `R` and the two-sided tube at `e` at every time. -/
theorem inward_connection_of_small_standard {p q : Point b R} (hr : 0 < r) (sub : r ≤ R)
    (hδ : 0 ≤ δ) (eR : e ≤ R)
    (small : StandardConnection n δ (p.restrictScale hr sub) (q.restrictScale hr sub))
    (F G : Bool → SmoothDiskEmbedding d)
    (ft : ∀ i, (F i).toImmersedRegion.IsTame R) (gt : ∀ i, (G i).toImmersedRegion.IsTame R)
    (fe : ∀ i, (F i).IsTameBoundary e) (ge : ∀ i, (G i).IsTameBoundary e)
    (face : ∀ i, range (p.f.boundaryMap ∘ n i) = frontier (F i).image)
    (face' : ∀ i, range (q.f.boundaryMap ∘ n i) = frontier (G i).image) :
    InwardOuterConnection n δ e p q := by
  have he : 0 < e := (fe false).1
  have proof := small
  obtain ⟨path,h₀,h₁,_,faces⟩ := proof
  have left : StandardOuterSlice n δ (p.restrictScale hr sub) := h₀ ▸ faces 0
  have right : StandardOuterSlice n δ (q.restrictScale hr sub) := h₁ ▸ faces 1
  exact restore_inward_connection hr sub hδ he eR
    (endpoint_inward_slice hr sub left F ft fe face)
    (endpoint_inward_slice hr sub right G gt ge face') small

/-- The two-sided case of the generic upgrade. Endpoint fillings with
two-sided tubes at the radius of the host give a deformation along which
both outer boundaries remain standard at that radius. -/
theorem standard_connection_of_small_standard {p q : Point b R} (hr : 0 < r) (sub : r ≤ R)
    (hδ : 0 ≤ δ)
    (small : StandardConnection n δ (p.restrictScale hr sub) (q.restrictScale hr sub))
    (F G : Bool → SmoothDiskEmbedding d)
    (fe : ∀ i, (F i).IsTameBoundary R) (ge : ∀ i, (G i).IsTameBoundary R)
    (face : ∀ i, range (p.f.boundaryMap ∘ n i) = frontier (F i).image)
    (face' : ∀ i, range (q.f.boundaryMap ∘ n i) = frontier (G i).image) :
    StandardConnection n δ p q := by
  have region (D : SmoothDiskEmbedding d) (h : D.IsTameBoundary R) : D.toImmersedRegion.IsTame R := by
    obtain ⟨pos,normal,curv,inj⟩ := h
    exact D.isTame_of_normalTube normal pos curv inj
  exact (inward_connection_of_small_standard hr sub hδ le_rfl small F G
    (fun i => region _ (fe i)) (fun i => region _ (ge i)) fe ge face face').standard

end Slices

section Unmarked
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] {b : SmoothBoundary d M N} {R δ e : ℝ}

omit [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] in
/-- The labeled outer sphere of an exposed marked end is the frontier of
its prescribed outer filling. -/
theorem marked_outer_face (p : Point b R) (a : MarkedAnnularEnd p.f)
    (near : ∀ z, a.mark (z,1) ∈ interior a.source) :
    p.f.boundaryMap '' (b.inclusion ⁻¹' a.outerSource) = frontier a.outer.image := by
  let : T2Space N := b.embedding.t2Space
  obtain ⟨j,_,mark,face,_⟩ := a.exposed_boundary_label p near
  have h : b.inclusion '' range j = a.outerSource := by
    rw [← range_comp]; exact congrArg range (funext mark)
  rw [← h,preimage_image_eq _ b.embedding.injective,← range_comp,face]

variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M'] {b' : SmoothBoundary d M' N'}

/-- Lemma 9.4 for unmarked presentations with a fixed exterior radius.
The four prescribed endpoint fillings are tame regions at the radius `R` of
the bridges and have two-sided normal tubes at the radius `e ≤ R`. At every
time both fillings have an inward collar at `R` and a two-sided tube at this
same `e`, and the original lower bound on their separation holds. The marked
ends of either bridge can overlap. -/
theorem unmarked_inward_bridge_deformation (hd : 2 ≤ d) (p : Point b R) (q : Point b' R)
    (P : PuncturedPresentation d M N) (Q : PuncturedPresentation d M' N')
    (a : Bool → MarkedAnnularEnd p.f) (c : Bool → MarkedAnnularEnd q.f)
    (apart : Disjoint (a false).source (a true).source)
    (apart' : Disjoint (c false).source (c true).source)
    (near : ∀ i z, (a i).mark (z,1) ∈ interior (a i).source)
    (near' : ∀ i z, (c i).mark (z,1) ∈ interior (c i).source)
    (tame : ∀ i, (a i).outer.toImmersedRegion.IsTame R)
    (tame' : ∀ i, (c i).outer.toImmersedRegion.IsTame R)
    (ext : ∀ i, (a i).outer.IsTameBoundary e) (ext' : ∀ i, (c i).outer.IsTameBoundary e)
    (eR : e ≤ R) (pos : 0 ≤ δ)
    (gap : ∀ x ∈ (a false).outer.image, ∀ y ∈ (a true).outer.image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (c false).outer.image, ∀ y ∈ (c true).outer.image, δ ≤ dist x y) :
    ∃ (E : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) = b.inclusion ⁻¹' (a i).outerSource) ∧
      (∀ i, E.boundary '' range (labels i) = b'.inclusion ⁻¹' (c i).outerSource) ∧
      InwardOuterConnection labels δ e p (E.point q) := by
  have he : 0 < e := (ext false).1
  obtain ⟨E,L,start,endmark,H⟩ := unmarked_bridge_deformation hd (p.restrictScale he eR)
    (q.restrictScale he eR) P Q a c apart apart' near near' ext ext' pos gap gap'
  have eq : E.point (q.restrictScale he eR) = (E.point q).restrictScale he eR :=
    Point.eq_of_map_eq _ _ (fun _ => rfl)
  rw [eq] at H
  refine ⟨E,L,start,endmark,inward_connection_of_small_standard he eR pos eR H
    (fun i => (a i).outer) (fun i => (c i).outer) tame tame' ext ext' ?_ ?_⟩
  · intro i
    rw [range_comp,start i]
    exact marked_outer_face p (a i) (near i)
  · intro i
    have exchange : (E.point q).f.boundaryMap ∘ L i = q.f.boundaryMap ∘ (E.boundary ∘ L i) :=
      funext fun z => DFunLike.congr_fun (E.boundaryMap_eq q.f q.boundary_eq) (L i z)
    rw [exchange,range_comp,range_comp,endmark i]
    exact marked_outer_face q (c i) (near' i)

/-- Lemma 9.4 with outer boundaries that remain standard in the two-sided
sense at the radius of the bridges. The hypothesis is the two-sided tube at
that radius on the four endpoint fillings. -/
theorem unmarked_two_sided_bridge_deformation (hd : 2 ≤ d) (p : Point b R) (q : Point b' R)
    (P : PuncturedPresentation d M N) (Q : PuncturedPresentation d M' N')
    (a : Bool → MarkedAnnularEnd p.f) (c : Bool → MarkedAnnularEnd q.f)
    (apart : Disjoint (a false).source (a true).source)
    (apart' : Disjoint (c false).source (c true).source)
    (near : ∀ i z, (a i).mark (z,1) ∈ interior (a i).source)
    (near' : ∀ i z, (c i).mark (z,1) ∈ interior (c i).source)
    (ext : ∀ i, (a i).outer.IsTameBoundary R) (ext' : ∀ i, (c i).outer.IsTameBoundary R)
    (pos : 0 ≤ δ)
    (gap : ∀ x ∈ (a false).outer.image, ∀ y ∈ (a true).outer.image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (c false).outer.image, ∀ y ∈ (c true).outer.image, δ ≤ dist x y) :
    ∃ (E : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) = b.inclusion ⁻¹' (a i).outerSource) ∧
      (∀ i, E.boundary '' range (labels i) = b'.inclusion ⁻¹' (c i).outerSource) ∧
      StandardConnection labels δ p (E.point q) ∧
      InwardOuterConnection labels δ R p (E.point q) ∧
      FilledOuterConnection labels δ p (E.point q) := by
  have region (D : SmoothDiskEmbedding d) (h : D.IsTameBoundary R) : D.toImmersedRegion.IsTame R := by
    obtain ⟨hR,normal,curv,inj⟩ := h
    exact D.isTame_of_normalTube normal hR curv inj
  obtain ⟨E,L,start,endmark,H⟩ := unmarked_inward_bridge_deformation hd p q P Q a c apart apart'
    near near' (fun i => region _ (ext i)) (fun i => region _ (ext' i)) ext ext' le_rfl pos gap gap'
  exact ⟨E,L,start,endmark,H.standard,H,H.filled⟩

omit [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] in
/-- The endpoint exterior conditions are necessary for the conclusion of
`unmarked_inward_bridge_deformation`. If a deformation with exterior radius
`e` starts at a bridge whose labeled outer spheres bound the prescribed
fillings of its marked ends, then both fillings and their boundary spheres
have reach `e`. -/
theorem unmarked_endpoint_reach_of_inward_connection (p : Point b R) {w : Point b R}
    (a : Bool → MarkedAnnularEnd p.f) (near : ∀ i z, (a i).mark (z,1) ∈ interior (a i).source)
    {labels : Bool → RoundBall.Boundary d → N}
    (start : ∀ i, range (labels i) = b.inclusion ⁻¹' (a i).outerSource)
    (H : InwardOuterConnection labels δ e p w) (i : Bool) :
    HasReach (frontier (a i).outer.image) e ∧ HasReach (a i).outer.image e := by
  apply H.start_slice.filling_hasReach (fun i => (a i).outer) _ i
  intro i
  rw [range_comp,start i]
  exact marked_outer_face p (a i) (near i)

end Unmarked

/-- The exterior condition is not a consequence of inward tameness. No
constant bounds the two-sided radius of a filled disk below by a multiple
of its inward tame radius. -/
theorem inward_tame_gives_no_exterior_radius :
    ¬∃ c : ℝ, 0 < c ∧ ∀ (F : SmoothDiskEmbedding 2) (R : ℝ),
      F.toImmersedRegion.IsTame R → F.IsTameBoundary (c * R) :=
  ExteriorGap.not_exists_uniform_two_sided_radius

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.inwardOuterSlice_self_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.inwardOuterConnection_self_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.FilledOuterSlice.inward_of_exterior,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.InwardOuterSlice.exists_filling,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.InwardOuterConnection.endpoint_faces_hasReach,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.not_inwardOuterConnection_of_not_hasReach,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.inward_connection_of_small_standard,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.standard_connection_of_small_standard,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.unmarked_inward_bridge_deformation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.unmarked_two_sided_bridge_deformation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.unmarked_endpoint_reach_of_inward_connection,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.inward_tame_gives_no_exterior_radius] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.unmarked_inward_bridge_deformation
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.unmarked_two_sided_bridge_deformation
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.inward_connection_of_small_standard
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.standard_connection_of_small_standard
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.unmarked_endpoint_reach_of_inward_connection
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.inward_tame_gives_no_exterior_radius
