import ExtendibilityPaper.SectionNine.BridgeStandardHandleEnds
import ExtendibilityPaper.SectionNine.BridgeHandleFilletRecognition

/-! The marked annular ends of a full fillet attachment.

The annular pieces of a fillet attachment fill their shells, so each of
them has the marked end of `shellPieceEnd`. The added pieces at the rims
and the tube stay away from the outer faces: in the handle chart the
outer face is the boundary of the removed hole, which lies in the distal
part of the cap, while the rim zones and the closed handle lie in the
open handle chart. Hence each annular piece is again a neighborhood of
its outer face, and Lemma 9.4 at the original radius holds with no marked
end among its hypotheses.

The fillet attachment is stated relative to a standard attachment in
round normal form, and nesting of the two disks of each end is a separate
hypothesis since it is not a field of the standard attachment. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame

namespace CapHandle
variable {m : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
variable {S : StandardAttachment F G c} {f : ImmersedRegion (m+1) M N}

namespace FilletAttachment

/-- In the handle chart the outer face of an end lies outside the open
handle chart. -/
theorem outer_face_not_mem_tubeOpen (S : StandardAttachment F G c) (i : Bool) {y : Ambient (m+1)}
    (face : y∈frontier (F i).image) : S.annulus i y∉S.tubeOpen := by
  intro inTube
  have onHole : S.annulus i y∈frontier (S.placement i '' closedBall 0 (1/2)) := by
    rw [←S.outer_label i]
    exact mem_image_of_mem _ face
  have closed : IsClosed (S.placement i '' closedBall (0:Ambient (m+1)) (1/2)) :=
    ((isCompact_closedBall _ _).image (S.placement i).continuous).isClosed
  have distal := S.holes_away i (closed.frontier_subset onHole)
  exact absurd (S.tube_band _ inTube) (not_lt.mpr distal.1.le)

/-- The tube does not accumulate at the outer face of an annular piece. -/
theorem outer_face_not_mem_closure_tube (B : FilletAttachment S f) (round : S.Round) (i : Bool) {x : M}
    (hx : x∈B.ann i) (face : f.map x∈frontier (F i).image) : x∉closure B.tube := by
  intro hcl
  have ne : (𝓝[B.tube] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  let Hc : Set (ℝ × Ambient m) := physicalHandle '' (Icc (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1)
  have closedH : IsClosed Hc :=
    ((isCompact_Icc.prod (isCompact_closedBall (0:Ambient m) 1)).image
      smooth_physicalHandle.continuous).isClosed
  have sq : portSign i*portSign i=1 := by cases i <;> norm_num [portSign]
  have ev : ∀ᶠ y in 𝓝[B.tube] x, S.annulus i (f.map y)∈Hc := by
    have near := eventually_nhdsWithin_of_eventually_nhds (s:=B.tube)
      (B.near_attach i x ⟨Or.inl hx,hcl⟩)
    filter_upwards [near,self_mem_nhdsWithin] with y hy inTube
    obtain ⟨deep,phys⟩ := hy inTube
    have cyl := B.cylinder inTube
    have below : portSign i*(B.coord y).1 < 1 := by
      cases i
      · have : portSign false*(B.coord y).1= -(B.coord y).1 := by norm_num [portSign]
        rw [this]; linarith [cyl.1.1]
      · have : portSign true*(B.coord y).1=(B.coord y).1 := by norm_num [portSign]
        rw [this]; exact cyl.1.2
    have inSeam : (portSign i*(B.coord y).1-1,(B.coord y).2)∈S.seam i :=
      B.seam_depth i ⟨⟨by linarith,by linarith⟩,cyl.2⟩
    have glued := (S.material_end i _ inSeam cyl.2).2
    rw [←phys] at glued
    have eq : portSign i*(1+(portSign i*(B.coord y).1-1))=(B.coord y).1 := by
      rw [show portSign i*(1+(portSign i*(B.coord y).1-1))=portSign i*portSign i*(B.coord y).1
        by ring,sq,one_mul]
    rw [glued]
    refine ⟨B.coord y,⟨Ioo_subset_Icc_self cyl.1,cyl.2⟩,?_⟩
    change physicalHandle (B.coord y)=physicalHandle (portSign i*(1+(portSign i*(B.coord y).1-1)),(B.coord y).2)
    rw [eq]
  have inSource : f.map x∈(S.annulus i).source := S.shell_source i (B.ann_shell i hx)
  have cont : Tendsto (fun y => S.annulus i (f.map y)) (𝓝[B.tube] x) (𝓝 (S.annulus i (f.map x))) :=
    (((S.annulus i).continuousAt inSource).tendsto.comp (f.map.contMDiff.continuous.tendsto x)).mono_left
      nhdsWithin_le_nhds
  exact outer_face_not_mem_tubeOpen S i face (round.handle_inside (closedH.mem_of_tendsto cont ev))

variable (B : FilletAttachment S f) (nested : ∀ i, (G i).image ⊆ interior (F i).image)
  (full : ∀ i, (F i).image \ interior (G i).image ⊆ f.map '' B.ann i)

/-- The marked annular end of a full fillet attachment at one of its two
annular pieces. -/
def canonicalEnd (i : Bool) : MarkedAnnularEnd f :=
  shellPieceEnd (nested i) (B.compact_ann i) ((B.ext_injective i).mono subset_union_left) (full i)

@[simp] theorem canonicalEnd_outer (i : Bool) : (B.canonicalEnd nested full i).outer=F i := rfl

/-- The source of the canonical end is the whole annular piece. -/
theorem canonicalEnd_source (i : Bool) : (B.canonicalEnd nested full i).source=B.ann i :=
  shellPieceEnd_source _ _ _ _ (B.ann_shell i)

/-- The two canonical ends have disjoint sources. -/
theorem canonicalEnd_apart :
    Disjoint (B.canonicalEnd nested full false).source (B.canonicalEnd nested full true).source := by
  rw [canonicalEnd_source,canonicalEnd_source]
  exact B.ext_disjoint.mono subset_union_left subset_union_left

/-- The outer face of the canonical end on the source: the points of the
annular piece on the frontier of the outer disk. -/
theorem canonicalEnd_outerSource (i : Bool) :
    (B.canonicalEnd nested full i).outerSource=B.ann i ∩ f.map ⁻¹' frontier (F i).image :=
  shellPieceEnd_outerSource _ _ _ _

/-- Each annular piece is a neighborhood in the source of its outer face.
The added pieces may meet the annular piece away from this face. -/
theorem canonicalEnd_near [T2Space M] (round : S.Round) (i : Bool) (n : RoundBall.Boundary (m+1)) :
    (B.canonicalEnd nested full i).mark (n,1)∈interior (B.canonicalEnd nested full i).source := by
  have outer : (B.canonicalEnd nested full i).mark (n,1)∈(B.canonicalEnd nested full i).outerSource :=
    mem_range_self n
  rw [canonicalEnd_outerSource] at outer
  obtain ⟨hx,face⟩ := outer
  change f.map ((B.canonicalEnd nested full i).mark (n,1))∈frontier (F i).image at face
  rw [canonicalEnd_source]
  generalize (B.canonicalEnd nested full i).mark (n,1)=x at hx face
  let other : Set M := B.ann (!i) ∪ B.fil (!i)
  have closedOther : IsClosed other := ((B.compact_ann (!i)).union (B.compact_fil (!i))).isClosed
  have apart : Disjoint (B.ann i ∪ B.fil i) other := by
    cases i
    · exact B.ext_disjoint
    · exact B.ext_disjoint.symm
  have notFil : x∉B.fil i := fun hf =>
    outer_face_not_mem_tubeOpen S i face (B.fil_zone i hf).2.1.2
  have notTube := B.outer_face_not_mem_closure_tube round i hx face
  have sub : otherᶜ ∩ (B.fil i)ᶜ ∩ (closure B.tube)ᶜ ⊆ B.ann i := by
    rintro y ⟨⟨ho,hf⟩,ht⟩
    rcases B.cover y with ⟨j,hj⟩|tube
    · by_cases same : j=i
      · subst same
        exact hj.resolve_right hf
      · have opp : j=!i := by cases i <;> cases j <;> simp_all
        subst opp
        exact (ho hj).elim
    · exact (ht (subset_closure tube)).elim
  exact interior_maximal sub
    ((closedOther.isOpen_compl.inter (B.compact_fil i).isClosed.isOpen_compl).inter
      isClosed_closure.isOpen_compl)
    ⟨⟨fun h => disjoint_left.mp apart (Or.inl hx) h,notFil⟩,notTube⟩

end FilletAttachment
end CapHandle

section Deformation
variable {m : ℕ} [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N] [IsManifold (𝓡∂ (m+1)) ∞ M]
  [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (m+1)) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient ((m+1)-1)) N'] [IsManifold (𝓡∂ (m+1)) ∞ M']
  [IsManifold (𝓡 ((m+1)-1)) ∞ N'] [CompactSpace M'] [T2Space M']
variable {b : SmoothBoundary (m+1) M N} {b' : SmoothBoundary (m+1) M' N'} {R δ : ℝ}
variable {F G F' G' : Bool → SmoothDiskEmbedding (m+1)}
  {c c' : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}

/-- Lemma 9.4 at the original tame radius and clearance for two bridges
with full fillet attachments whose capped bodies are disks. The hypotheses
at the ends concern only the outer disks: they are tame at the radius of
the host and the two disks of each bridge have the clearance `δ`. The
labeled boundary spheres are the outer faces of the annular pieces. No
marked annular end is supplied. -/
theorem fillet_bridge_deformation (p : Point b R) (q : Point b' R)
    {S : CapHandle.StandardAttachment F G c} {S' : CapHandle.StandardAttachment F' G' c'}
    (round : S.Round) (round' : S'.Round)
    (B : CapHandle.FilletAttachment S p.f) (B' : CapHandle.FilletAttachment S' q.f)
    (nested : ∀ i, (G i).image ⊆ interior (F i).image)
    (nested' : ∀ i, (G' i).image ⊆ interior (F' i).image)
    (full : ∀ i, (F i).image \ interior (G i).image ⊆ p.f.map '' B.ann i)
    (full' : ∀ i, (F' i).image \ interior (G' i).image ⊆ q.f.map '' B'.ann i)
    (disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=B.cappedBody)
    (disk' : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=B'.cappedBody)
    (tame : ∀ i, (F i).toImmersedRegion.IsTame R) (tame' : ∀ i, (F' i).toImmersedRegion.IsTame R)
    (pos : 0≤δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(F' false).image, ∀ y∈(F' true).image, δ≤dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary (m+1) → N),
      (∀ i, range (labels i)=b.inclusion ⁻¹' (B.ann i ∩ p.f.map ⁻¹' frontier (F i).image)) ∧
      (∀ i, e.boundary '' range (labels i)=
        b'.inclusion ⁻¹' (B'.ann i ∩ q.f.map ⁻¹' frontier (F' i).image)) ∧
      FilledOuterConnection labels δ p (e.point q) := by
  obtain ⟨P⟩ := B.puncturedPresentation_of_disk round full disk
  obtain ⟨P'⟩ := B'.puncturedPresentation_of_disk round' full' disk'
  have hd : 2 ≤ m+1 := by have := NeZero.pos m; omega
  obtain ⟨e,labels,start,finish,connection⟩ := unmarked_filled_bridge_deformation hd p q P P'
    (B.canonicalEnd nested full) (B'.canonicalEnd nested' full')
    (B.canonicalEnd_apart nested full) (B'.canonicalEnd_apart nested' full')
    (B.canonicalEnd_near nested full round) (B'.canonicalEnd_near nested' full' round')
    tame tame' pos gap gap'
  refine ⟨e,labels,fun i => ?_,fun i => ?_,connection⟩
  · rw [start i,B.canonicalEnd_outerSource]
  · rw [finish i,B'.canonicalEnd_outerSource]

end Deformation
end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.outer_face_not_mem_tubeOpen,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.outer_face_not_mem_closure_tube,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.canonicalEnd,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.canonicalEnd_source,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.canonicalEnd_outerSource,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.canonicalEnd_near,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.fillet_bridge_deformation] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.fillet_bridge_deformation
