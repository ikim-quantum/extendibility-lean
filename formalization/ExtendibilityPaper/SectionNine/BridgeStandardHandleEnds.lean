import ExtendibilityPaper.SectionNine.BridgeHandleUnmarkedRecognitionDeformation
import ExtendibilityPaper.SectionNine.RoundShellStraighteningNested
import ExtendibilityPaper.SectionNine.BridgeFrameEndOccurrence
import ExtendibilityPaper.SectionNine.BridgeFrameRadialEnd
import ExtendibilityPaper.Geometry.RoundAnnulusRegions

/-! The marked annular ends of a standard handle presentation.

A standard handle presentation of the source already determines its two
marked ends. The shell between the two nested disks of an end is
parametrized by the round annulus through the straightening of the nested
pair. The annular piece of the source is compact and the immersion is
injective on it, so the inverse of the immersion on the piece lifts this
parametrization to a continuous marking. The source of the resulting end
is the whole annular piece and its outer disk is the outer disk of the
presentation.

The tube meets an annular piece only on the inner face, since near such a
point the immersion is the attaching collar chart at depths tending to
zero. The pieces and the tube cover the source, hence each piece is a
neighborhood of its outer face.

Lemma 9.4 at the original radius follows with no marked end among its
hypotheses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame

section Shell
variable {d : ℕ} [NeZero d]

private def depthFlip : Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞ := by
  let e : RoundAnnulus.Source d → RoundAnnulus.Source d := fun z => (z.1,unitInterval.symm z.2)
  have hs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ unitInterval.symm := contMDiff_iff_comp_subtypeVal_Icc.mpr
    ⟨unitInterval.continuous_symm,contMDiff_const.sub contMDiff_subtypeVal_Icc⟩
  have es : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ e := (ProductHalfSpaceModel.contMDiff_toHalfSpace d (RoundAnnulus.Source d)).comp
    ((contMDiff_id.prodMap hs).comp (ProductHalfSpaceModel.contMDiff_fromHalfSpace d (RoundAnnulus.Source d)))
  exact ⟨⟨e,e,fun x => Prod.ext rfl (unitInterval.symm_symm _),fun x => Prod.ext rfl (unitInterval.symm_symm _)⟩,es,es⟩

/-- The closed shell between two nested smooth disks is the image of an
embedded round annulus. Its faces at heights one and zero are the
frontiers of the outer and of the inner disk. -/
theorem exists_shell_annulus (F G : SmoothDiskEmbedding d) (nested : G.image ⊆ interior F.image) :
    ∃ T : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d), Injective T.map ∧
      range T.map=F.image \ interior G.image ∧
      range (fun n : RoundBall.Boundary d => T.map (n,1))=frontier F.image ∧
      range (fun n : RoundBall.Boundary d => T.map (n,0))=frontier G.image := by
  obtain ⟨A,_,_,outer,inner⟩ := RoundShellStraightening.exists_nested_disk_motion F G nested
  let H := A 1
  have half : (0:ℝ) < 1/2 := by norm_num
  have less : (1/2:ℝ) < 1 := by norm_num
  let Q := RoundAnnulus.immersion d 0 1 (1/2) half less
  let P := Q.postcompose H.symm
  let T : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d) :=
    ⟨RoundAnnulus.boundary d,P.map.comp ⟨depthFlip,depthFlip.contMDiff⟩,fun z => by
      change Injective (mfderiv (𝓡∂ d) (𝓡 d) (P.map ∘ depthFlip) z)
      rw [mfderiv_comp z (P.map.contMDiff.mdifferentiableAt (by simp)) (depthFlip.contMDiff.mdifferentiableAt (by simp))]
      exact (P.differential_injective _).comp ((depthFlip.mfderivToContinuousLinearEquiv (by simp) _).injective)⟩
  have back (S : Set (Ambient d)) : H.symm '' (H '' S)=S := H.toEquiv.symm_image_image S
  have frontierImage (D : SmoothDiskEmbedding d) {r : ℝ} (hr : r ≠ 0) (round : H '' D.image=closedBall 0 r) :
      H.symm '' sphere 0 r=frontier D.image := by
    rw [←frontier_closedBall (0:Ambient d) hr,←round,
      show H '' D.image=H.toHomeomorph '' D.image from rfl,←H.toHomeomorph.image_frontier]
    exact back _
  refine ⟨T,H.symm.injective.comp ((RoundAnnulus.physicalMap_injective d 0 1 (1/2) half less).comp
    depthFlip.injective),?_,?_,?_⟩
  · change range ((H.symm ∘ RoundAnnulus.physicalMap d 0 1 (1/2)) ∘ depthFlip)=_
    have sur : Surjective (depthFlip : RoundAnnulus.Source d → RoundAnnulus.Source d) := depthFlip.surjective
    rw [sur.range_comp,range_comp,RoundAnnulus.physicalMap_range d 0 1 (1/2) half less]
    have occ : RoundAnnulus.shell d 0 1 (1/2)=closedBall (0:Ambient d) 1 \ ball 0 (1/2) := by
      ext x
      change (1-1/2≤dist x 0 ∧ dist x 0≤1) ↔ dist x 0≤1 ∧ ¬dist x 0 < 1/2
      constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith
    have hole : H '' interior G.image=ball 0 (1/2) := by
      rw [show H '' interior G.image=H.toHomeomorph '' interior G.image from rfl,
        H.toHomeomorph.image_interior,show H.toHomeomorph '' G.image=H '' G.image from rfl,inner,
        interior_closedBall _ (by norm_num : (1/2:ℝ) ≠ 0)]
    rw [occ,←outer,←hole,show H '' F.image \ H '' interior G.image=H '' (F.image \ interior G.image) from
      (image_sdiff (f:=H) H.injective _ _).symm]
    exact back _
  · have fe : (fun n : RoundBall.Boundary d => T.map (n,1))=
        H.symm ∘ (RoundAnnulus.physicalMap d 0 1 (1/2) ∘ RoundAnnulus.outerInclusion d) := by
      funext n
      change H.symm (RoundAnnulus.physicalMap d 0 1 (1/2) (n,unitInterval.symm 1))=
        H.symm (RoundAnnulus.physicalMap d 0 1 (1/2) (n,0))
      rw [unitInterval.symm_one]
    rw [fe,range_comp,RoundAnnulus.physicalMap_outer_range d 0 1 (1/2) half less]
    exact frontierImage F one_ne_zero outer
  · have fe : (fun n : RoundBall.Boundary d => T.map (n,0))=
        H.symm ∘ (RoundAnnulus.physicalMap d 0 1 (1/2) ∘ RoundAnnulus.innerInclusion d) := by
      funext n
      change H.symm (RoundAnnulus.physicalMap d 0 1 (1/2) (n,unitInterval.symm 0))=
        H.symm (RoundAnnulus.physicalMap d 0 1 (1/2) (n,1))
      rw [unitInterval.symm_zero]
    rw [fe,range_comp,RoundAnnulus.physicalMap_inner_range d 0 1 (1/2) half less,
      show (1:ℝ)-1/2=1/2 by norm_num]
    exact frontierImage G (by norm_num) inner

/-- A chosen round parametrization of the shell between two nested disks. -/
def shellAnnulus (F G : SmoothDiskEmbedding d) (nested : G.image ⊆ interior F.image) :
    ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d) :=
  (exists_shell_annulus F G nested).choose

theorem shellAnnulus_injective (F G : SmoothDiskEmbedding d) (nested : G.image ⊆ interior F.image) :
    Injective (shellAnnulus F G nested).map := (exists_shell_annulus F G nested).choose_spec.1

theorem shellAnnulus_range (F G : SmoothDiskEmbedding d) (nested : G.image ⊆ interior F.image) :
    range (shellAnnulus F G nested).map=F.image \ interior G.image :=
  (exists_shell_annulus F G nested).choose_spec.2.1

theorem shellAnnulus_outer (F G : SmoothDiskEmbedding d) (nested : G.image ⊆ interior F.image) :
    range (fun n : RoundBall.Boundary d => (shellAnnulus F G nested).map (n,1))=frontier F.image :=
  (exists_shell_annulus F G nested).choose_spec.2.2.1

theorem shellAnnulus_inner (F G : SmoothDiskEmbedding d) (nested : G.image ⊆ interior F.image) :
    range (fun n : RoundBall.Boundary d => (shellAnnulus F G nested).map (n,0))=frontier G.image :=
  (exists_shell_annulus F G nested).choose_spec.2.2.2

end Shell

/-- A continuous map into the image of a compact piece on which `φ` is
continuous and injective lifts continuously into the piece. -/
theorem exists_compact_piece_lift {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] {K : Set X} (hK : IsCompact K) {φ : X → Y} (cφ : ContinuousOn φ K)
    (inj : InjOn φ K) {g : Z → Y} (cg : Continuous g) (sub : range g ⊆ φ '' K) :
    ∃ s : C(Z,X), (∀ z, s z∈K) ∧ ∀ z, φ (s z)=g z := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let r : K → Y := fun x => φ x.val
  have cr : Continuous r := continuousOn_iff_continuous_domRestrict.mp cφ
  have ir : Injective r := fun x y h => Subtype.ext (inj x.property y.property h)
  let e : K ≃ₜ range r := (cr.isClosedEmbedding ir).isEmbedding.toHomeomorph
  have mem (z : Z) : g z∈range r := by
    obtain ⟨x,hx,eq⟩ := sub (mem_range_self z)
    exact ⟨⟨x,hx⟩,eq⟩
  refine ⟨⟨fun z => (e.symm ⟨g z,mem z⟩).val,
    continuous_subtype_val.comp (e.symm.continuous.comp (cg.subtype_mk mem))⟩,
    fun z => (e.symm ⟨g z,mem z⟩).property,fun z => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨g z,mem z⟩)

section Piece
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}
  {F G : SmoothDiskEmbedding d} {K : Set M}

/-- The marking of a compact piece of the source by the round
parametrization of the shell which it fills: the inverse of the immersion
on the piece. -/
theorem exists_shell_mark (nested : G.image ⊆ interior F.image) (compact : IsCompact K)
    (inj : InjOn f.map K) (full : F.image \ interior G.image ⊆ f.map '' K) :
    ∃ s : C(RoundAnnulus.Source d,M), (∀ z, s z∈K) ∧ ∀ z, f.map (s z)=(shellAnnulus F G nested).map z := by
  apply exists_compact_piece_lift compact f.map.contMDiff.continuous.continuousOn inj
    (shellAnnulus F G nested).map.contMDiff.continuous
  rw [shellAnnulus_range]
  exact full

/-- The marked annular end on a compact piece of the source which the
immersion maps injectively onto the whole shell between two nested disks.
Its outer disk is the outer disk of the shell. -/
def shellPieceEnd (nested : G.image ⊆ interior F.image) (compact : IsCompact K)
    (inj : InjOn f.map K) (full : F.image \ interior G.image ⊆ f.map '' K) : MarkedAnnularEnd f where
  annulus := shellAnnulus F G nested
  embedded := shellAnnulus_injective F G nested
  mark := (exists_shell_mark nested compact inj full).choose
  physical := (exists_shell_mark nested compact inj full).choose_spec.2
  outer := F
  contained := by
    rw [shellAnnulus_range]
    exact sdiff_subset
  outer_face := by
    rw [F.boundaryMap_range_eq_frontier,shellAnnulus_outer]

variable (nested : G.image ⊆ interior F.image) (compact : IsCompact K) (inj : InjOn f.map K)
  (full : F.image \ interior G.image ⊆ f.map '' K)

@[simp] theorem shellPieceEnd_outer : (shellPieceEnd nested compact inj full).outer=F := rfl

theorem shellPieceEnd_mark_mem (z : RoundAnnulus.Source d) :
    (shellPieceEnd nested compact inj full).mark z∈K :=
  (exists_shell_mark nested compact inj full).choose_spec.1 z

/-- A point of the piece is the mark of every parameter with the same
physical position. -/
theorem shellPieceEnd_mark_eq {x : M} (hx : x∈K) {z : RoundAnnulus.Source d}
    (eq : (shellAnnulus F G nested).map z=f.map x) : (shellPieceEnd nested compact inj full).mark z=x :=
  inj (shellPieceEnd_mark_mem nested compact inj full z) hx
    (((shellPieceEnd nested compact inj full).physical z).trans eq)

/-- The source of the end is the whole piece. -/
theorem shellPieceEnd_source (shell : MapsTo f.map K (F.image \ interior G.image)) :
    (shellPieceEnd nested compact inj full).source=K := by
  apply Subset.antisymm
  · rintro _ ⟨z,rfl⟩
    exact shellPieceEnd_mark_mem nested compact inj full z
  · intro x hx
    have mem : f.map x∈range (shellAnnulus F G nested).map := by
      rw [shellAnnulus_range]
      exact shell hx
    obtain ⟨z,hz⟩ := mem
    exact ⟨z,shellPieceEnd_mark_eq nested compact inj full hx hz⟩

/-- The outer face of the end on the source: the points of the piece on
the frontier of the outer disk. -/
theorem shellPieceEnd_outerSource :
    (shellPieceEnd nested compact inj full).outerSource=K ∩ f.map ⁻¹' frontier F.image := by
  apply Subset.antisymm
  · rintro _ ⟨n,rfl⟩
    refine ⟨shellPieceEnd_mark_mem nested compact inj full _,?_⟩
    change f.map ((shellPieceEnd nested compact inj full).mark (n,1))∈frontier F.image
    rw [(shellPieceEnd nested compact inj full).physical,←shellAnnulus_outer F G nested]
    exact mem_range_self n
  · rintro x ⟨hx,face⟩
    change f.map x∈frontier F.image at face
    rw [←shellAnnulus_outer F G nested] at face
    obtain ⟨n,hn⟩ := face
    exact ⟨n,shellPieceEnd_mark_eq nested compact inj full hx hn⟩

/-- A point of the piece on the frontier of the inner disk is a mark of
the inner face. -/
theorem shellPieceEnd_inner {x : M} (hx : x∈K) (face : f.map x∈frontier G.image) :
    ∃ n, x=(shellPieceEnd nested compact inj full).mark (n,0) := by
  rw [←shellAnnulus_inner F G nested] at face
  obtain ⟨n,hn⟩ := face
  exact ⟨n,(shellPieceEnd_mark_eq nested compact inj full hx hn).symm⟩

end Piece

namespace CapHandle
variable {m : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {f : ImmersedRegion (m+1) M N}

/-- A point of an annular piece in the closure of the tube lies physically
on the attaching face. Along the tube the depth of the collar chart tends
to zero and the transverse coordinate stays in the compact unit disk. -/
theorem CollarAttachment.seam_on_face (B : CollarAttachment F G c f)
    (cover : ∀ i, {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ (c i).source)
    (face : ∀ i x, x∈closedBall (0:Ambient m) 1 → c i (0,x)∈frontier (G i).image)
    {i : Bool} {x : M} (hx : x∈B.ann i ∩ closure B.tube) : f.map x∈frontier (G i).image := by
  have ne : (𝓝[B.tube] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx.2
  let U : Ultrafilter M := Ultrafilter.of (𝓝[B.tube] x)
  have le : (U : Filter M) ≤ 𝓝[B.tube] x := Ultrafilter.of_le _
  have inBall : ((U.map fun y => (B.coord y).2 : Ultrafilter (Ambient m)) : Filter (Ambient m)) ≤
      𝓟 (closedBall (0:Ambient m) 1) := by
    rw [le_principal_iff]
    exact le (mem_of_superset self_mem_nhdsWithin fun y hy => (B.cylinder hy).2)
  obtain ⟨x₀,hx₀,lim⟩ := (isCompact_closedBall (0:Ambient m) 1).ultrafilter_le_nhds _ inBall
  have transverse : Tendsto (fun y => (B.coord y).2) U (𝓝 x₀) := lim
  have sq : portSign i*portSign i=1 := by cases i <;> norm_num [portSign]
  have depth : Tendsto (fun y => portSign i*(B.coord y).1-1) U (𝓝 0) := by
    have h := ((tendsto_const_nhds (x:=portSign i)).mul ((B.ends i x hx).mono_left le)).sub
      (tendsto_const_nhds (x:=(1:ℝ)))
    rwa [sq,sub_self] at h
  have inSource : ((0:ℝ),x₀)∈({0} : Set ℝ) ×ˢ closedBall (0:Ambient m) 1 := ⟨mem_singleton _,hx₀⟩
  have chart : Tendsto (fun y => c i (portSign i*(B.coord y).1-1,(B.coord y).2)) U (𝓝 (c i (0,x₀))) :=
    ((c i).continuousAt (cover i inSource)).tendsto.comp (depth.prodMk_nhds transverse)
  have phys : Tendsto f.map U (𝓝 (f.map x)) :=
    (f.map.contMDiff.continuous.tendsto x).mono_left (le.trans nhdsWithin_le_nhds)
  have same : f.map x=c i (0,x₀) :=
    tendsto_nhds_unique (phys.congr' (le (B.attach i x hx))) chart
  rw [same]
  exact face i x₀ hx₀

namespace StandardHandlePresentation

/-- The marked annular end of a standard handle presentation at one of its
two annular pieces. -/
def canonicalEnd (A : StandardHandlePresentation f) (i : Bool) : MarkedAnnularEnd f :=
  shellPieceEnd (A.nested i) (A.attachment.compact_ann i) (A.attachment.ann_injective i) (A.full i)

@[simp] theorem canonicalEnd_outer (A : StandardHandlePresentation f) (i : Bool) :
    (A.canonicalEnd i).outer=A.outer i := rfl

/-- The source of the canonical end is the whole annular piece. -/
theorem canonicalEnd_source (A : StandardHandlePresentation f) (i : Bool) :
    (A.canonicalEnd i).source=A.attachment.ann i :=
  shellPieceEnd_source _ _ _ _ (A.attachment.ann_shell i)

/-- The two canonical ends have disjoint sources. -/
theorem canonicalEnd_apart (A : StandardHandlePresentation f) :
    Disjoint (A.canonicalEnd false).source (A.canonicalEnd true).source := by
  rw [canonicalEnd_source,canonicalEnd_source]
  exact A.attachment.ann_disjoint

/-- The outer face of the canonical end on the source: the points of the
annular piece on the frontier of the outer disk. -/
theorem canonicalEnd_outerSource (A : StandardHandlePresentation f) (i : Bool) :
    (A.canonicalEnd i).outerSource=A.attachment.ann i ∩ f.map ⁻¹' frontier (A.outer i).image :=
  shellPieceEnd_outerSource _ _ _ _

/-- The tube meets the canonical end only on its inner face. -/
theorem canonicalEnd_seam (A : StandardHandlePresentation f) (i : Bool) {x : M}
    (hx : x∈(A.canonicalEnd i).source ∩ closure A.attachment.tube) :
    ∃ n, x=(A.canonicalEnd i).mark (n,0) := by
  rw [canonicalEnd_source] at hx
  exact shellPieceEnd_inner _ _ _ _ hx.1 (A.attachment.seam_on_face A.cover A.face hx)

/-- Each annular piece is a neighborhood in the source of its outer face. -/
theorem canonicalEnd_near [T2Space M] (A : StandardHandlePresentation f) (i : Bool)
    (n : RoundBall.Boundary (m+1)) :
    (A.canonicalEnd i).mark (n,1)∈interior (A.canonicalEnd i).source := by
  have apart : Disjoint (A.canonicalEnd i).source (A.canonicalEnd (!i)).source := by
    cases i
    · exact A.canonicalEnd_apart
    · exact A.canonicalEnd_apart.symm
  refine outer_face_in_source_interior (A.canonicalEnd i) (A.canonicalEnd (!i))
    (isClosed_closure (s:=A.attachment.tube)) apart (fun x => ?_) (fun x hx => A.canonicalEnd_seam i hx) n
  rcases A.attachment.cover x with ⟨j,hj⟩|tube
  · by_cases same : j=i
    · exact Or.inl (by rw [canonicalEnd_source]; exact same ▸ hj)
    · have other : j=!i := by cases i <;> cases j <;> simp_all
      exact Or.inr (Or.inl (by rw [canonicalEnd_source]; exact other ▸ hj))
  · exact Or.inr (Or.inr (subset_closure tube))

end StandardHandlePresentation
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

/-- Lemma 9.4 at the original tame radius and clearance for two bridges
with standard handle presentations whose capped bodies are disks. The
hypotheses at the ends concern only the outer disks of the presentations:
they are tame at the radius of the host and the two disks of each bridge
have the clearance `δ`. The labeled boundary spheres are the outer faces
of the annular pieces. No marked annular end is supplied. -/
theorem standard_handle_bridge_deformation (p : Point b R) (q : Point b' R)
    (A : CapHandle.StandardHandlePresentation p.f) (A' : CapHandle.StandardHandlePresentation q.f)
    (disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=A.cappedBody)
    (disk' : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=A'.cappedBody)
    (tame : ∀ i, (A.outer i).toImmersedRegion.IsTame R)
    (tame' : ∀ i, (A'.outer i).toImmersedRegion.IsTame R)
    (pos : 0≤δ) (gap : ∀ x∈(A.outer false).image, ∀ y∈(A.outer true).image, δ≤dist x y)
    (gap' : ∀ x∈(A'.outer false).image, ∀ y∈(A'.outer true).image, δ≤dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary (m+1) → N),
      (∀ i, range (labels i)=
        b.inclusion ⁻¹' (A.attachment.ann i ∩ p.f.map ⁻¹' frontier (A.outer i).image)) ∧
      (∀ i, e.boundary '' range (labels i)=
        b'.inclusion ⁻¹' (A'.attachment.ann i ∩ q.f.map ⁻¹' frontier (A'.outer i).image)) ∧
      FilledOuterConnection labels δ p (e.point q) := by
  obtain ⟨e,labels,start,finish,connection⟩ := handle_presented_bridge_deformation p q A A' disk disk'
    A.canonicalEnd A'.canonicalEnd A.canonicalEnd_apart A'.canonicalEnd_apart
    A.canonicalEnd_near A'.canonicalEnd_near tame tame' pos gap gap'
  refine ⟨e,labels,fun i => ?_,fun i => ?_,connection⟩
  · rw [start i,A.canonicalEnd_outerSource]
  · rw [finish i,A'.canonicalEnd_outerSource]

/-- The same statement with the disk realizations of the two capped bodies
replaced by the local tests on the free boundaries of the tubes at their
rim heights. -/
theorem standard_handle_rim_bridge_deformation (p : Point b R) (q : Point b' R)
    (A : CapHandle.StandardHandlePresentation p.f) (A' : CapHandle.StandardHandlePresentation q.f)
    {ε ε' : ℝ} (hε : 0 < ε) (small : ε≤1/16) (hε' : 0 < ε') (small' : ε'≤1/16)
    (tubeFull : ∀ z∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, (|z.1|≤1-ε ∨ ‖z.2‖≤1-ε) →
      z∈A.attachment.coord '' A.attachment.tube)
    (tubeFull' : ∀ z∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, (|z.1|≤1-ε' ∨ ‖z.2‖≤1-ε') →
      z∈A'.attachment.coord '' A'.attachment.tube)
    (transverse : ∀ t x, 3-8*ε < |t| → |t|≤3 → (t,x)∈frontier A.cappedBody →
      ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ z in 𝓝 (t,x), (z∈A.cappedBody ↔ φ z≤0)) ∧ 0 < fderiv ℝ (fun y => φ (t,y)) x x)
    (transverse' : ∀ t x, 3-8*ε' < |t| → |t|≤3 → (t,x)∈frontier A'.cappedBody →
      ∃ φ : ℝ × Ambient m → ℝ, ContDiffAt ℝ ∞ φ (t,x) ∧
        (∀ᶠ z in 𝓝 (t,x), (z∈A'.cappedBody ↔ φ z≤0)) ∧ 0 < fderiv ℝ (fun y => φ (t,y)) x x)
    (tame : ∀ i, (A.outer i).toImmersedRegion.IsTame R)
    (tame' : ∀ i, (A'.outer i).toImmersedRegion.IsTame R)
    (pos : 0≤δ) (gap : ∀ x∈(A.outer false).image, ∀ y∈(A.outer true).image, δ≤dist x y)
    (gap' : ∀ x∈(A'.outer false).image, ∀ y∈(A'.outer true).image, δ≤dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary (m+1) → N),
      (∀ i, range (labels i)=
        b.inclusion ⁻¹' (A.attachment.ann i ∩ p.f.map ⁻¹' frontier (A.outer i).image)) ∧
      (∀ i, e.boundary '' range (labels i)=
        b'.inclusion ⁻¹' (A'.attachment.ann i ∩ q.f.map ⁻¹' frontier (A'.outer i).image)) ∧
      FilledOuterConnection labels δ p (e.point q) :=
  standard_handle_bridge_deformation p q A A'
    (A.disk_of_rim_transversal hε small tubeFull transverse)
    (A'.disk_of_rim_transversal hε' small' tubeFull' transverse')
    tame tame' pos gap gap'

end Deformation
end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.exists_shell_annulus,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.exists_compact_piece_lift,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.shellPieceEnd,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.shellPieceEnd_source,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.shellPieceEnd_outerSource,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.shellPieceEnd_inner,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.CollarAttachment.seam_on_face,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.canonicalEnd,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.canonicalEnd_source,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.canonicalEnd_apart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.canonicalEnd_outerSource,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.canonicalEnd_seam,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.canonicalEnd_near,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.standard_handle_bridge_deformation,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.standard_handle_rim_bridge_deformation] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.standard_handle_rim_bridge_deformation
