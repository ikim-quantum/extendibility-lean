import ExtendibilityPaper.SectionNine.MergingPuncturedOldHostSeam
import ExtendibilityPaper.SectionNine.MergingBufferedRetainedSheet

/-! # The glued bridge and old host as the enlarged material quotient

The smooth gluing of Section 8 forms the quotient of the bridge quotient `Q`
and the native old host along the two labeled spheres. The physical exterior
gluing forms the quotient of the same two parents along the set
`⋃ j, ∂(O j)` and identifies it with the enlarged quotient `Q'`. The two
seams differ by the parametrization of each sphere by `(O j).boundaryMap`,
so the two quotients are homeomorphic over the ambient space, with the tube
sheet and the old sheet preserved.

Consequently the buffered retained section of `Q'` is a section of the glued
immersion to which the attachment theorem applies. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost
open ExtendibilityPaper.Geometry MaterialCollar ImmersedHalfSpaceAtlas ImmersedRegion SectionEight

section Reparam
variable {N N' M M' : Type*} (l : N ↪ M) (k : N ↪ M') (l' : N' ↪ M) (k' : N' ↪ M') (φ : N → N')

/-- A surjective change of seam parameter does not change the seam relation. -/
theorem seamRel_reparam (hφ : Surjective φ) (hl : ∀ z, l' (φ z)=l z) (hk : ∀ z, k' (φ z)=k z)
    (a b : M ⊕ M') : seamRel l k a b ↔ seamRel l' k' a b := by
  rcases a with x|x <;> rcases b with y|y
  · exact Iff.rfl
  · constructor
    · rintro ⟨z,h1,h2⟩
      exact ⟨φ z,(hl z).trans h1,(hk z).trans h2⟩
    · rintro ⟨w,h1,h2⟩
      obtain ⟨z,rfl⟩ := hφ w
      exact ⟨z,(hl z).symm.trans h1,(hk z).symm.trans h2⟩
  · constructor
    · rintro ⟨z,h1,h2⟩
      exact ⟨φ z,(hl z).trans h1,(hk z).trans h2⟩
    · rintro ⟨w,h1,h2⟩
      obtain ⟨z,rfl⟩ := hφ w
      exact ⟨z,(hl z).symm.trans h1,(hk z).symm.trans h2⟩
  · exact Iff.rfl

variable [TopologicalSpace M] [TopologicalSpace M']

/-- The glued spaces of two parametrizations of one seam are homeomorphic by
the identity on both parents. -/
def gluedReparam (hφ : Surjective φ) (hl : ∀ z, l' (φ z)=l z) (hk : ∀ z, k' (φ z)=k z) :
    Glued l k ≃ₜ Glued l' k' where
  toFun := Quotient.map' id fun a b h => (seamRel_reparam l k l' k' φ hφ hl hk a b).mp h
  invFun := Quotient.map' id fun a b h => (seamRel_reparam l k l' k' φ hφ hl hk a b).mpr h
  left_inv := fun q => Quotient.inductionOn q fun _ => rfl
  right_inv := fun q => Quotient.inductionOn q fun _ => rfl
  continuous_toFun := continuous_id.quotient_map' _
  continuous_invFun := continuous_id.quotient_map' _

@[simp] theorem gluedReparam_left (hφ : Surjective φ) (hl : ∀ z, l' (φ z)=l z)
    (hk : ∀ z, k' (φ z)=k z) (x : M) :
    gluedReparam l k l' k' φ hφ hl hk (Glued.left l k x)=Glued.left l' k' x := rfl

@[simp] theorem gluedReparam_right (hφ : Surjective φ) (hl : ∀ z, l' (φ z)=l z)
    (hk : ∀ z, k' (φ z)=k z) (y : M') :
    gluedReparam l k l' k' φ hφ hl hk (Glued.right l k y)=Glued.right l' k' y := rfl

end Reparam

variable {d : ℕ} [NeZero d]

section Quotient
variable {T S K Wn D : Set (Ambient d)} {r : ℝ} {O : Bool → SmoothDiskEmbedding d}
  {c : Ambient d} {L R δ : ℝ}

/-- **The Section 8 glued source is the enlarged quotient.** The quotient of
the bridge and the native old host along the two labeled spheres is
homeomorphic to `Q'`. The homeomorphism commutes with the physical maps, is
the given identification on the bridge and on the old host, and sends the
tube sheet to the tube sheet. -/
theorem glued_homeomorph_overlap (Q : Overlap T S K Wn D r)
    (Q' : Overlap T (S ∪ oldHost O c L) K Wn D r)
    (glue : IsExteriorGluing Q Q' (⋃ j, frontier (O j).image)) (AQ : AtlasData Q.phys)
    (P : Placement O c L R δ) (A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d))
    (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O c L)}) :
    letI := AQ.chartedSpace
    letI := AQ.boundaryChartedSpace
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ (E : EndLabels AQ.immersedRegion O), (∀ j x, (E.lab j x).val ∈ range Q.annulusPoint) →
      ∃ Φ : Glued (boundaryMark (f:=AQ.immersedRegion) (E.seamMark P))
          (boundaryMark (f:=A.immersedRegion) (hostMark P A edge)) ≃ₜ Q'.Bridge,
        (∀ p, Q'.phys (Φ (Glued.left _ _ p))=Q.phys p) ∧
        (∀ y, Q'.phys (Φ (Glued.right _ _ y))=y.val) ∧
        (∀ x, Φ (Glued.left _ _ (Q.tubePoint x))=Q'.tubePoint x) ∧
        (∀ y, Φ (Glued.right _ _ y) ∈ range Q'.annulusPoint) ∧
        ∀ q, Q'.phys (Φ q)=Glued.physicalMap _ _ AQ.immersedRegion.map A.immersedRegion.map
          (agree_marks P A edge E) q := by
  letI := AQ.chartedSpace
  letI := AQ.boundaryChartedSpace
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro E onSheet
  obtain ⟨l,r',e,hl,hleft,hright,htube,hann⟩ := glue
  let φ (z : Bool × RoundBall.Boundary d) : ↥(⋃ j, frontier (O j).image) :=
    ⟨(O z.1).boundaryMap z.2,mem_iUnion.mpr ⟨z.1,boundaryMap_mem_frontier (O z.1) z.2⟩⟩
  have surj : Surjective φ := by
    rintro ⟨w,hw⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    rw [←(O j).boundaryMap_range_eq_frontier] at hj
    obtain ⟨x,hx⟩ := hj
    exact ⟨(j,x),Subtype.ext hx⟩
  have hl' (z : Bool × RoundBall.Boundary d) :
      l (φ z)=boundaryMark (f:=AQ.immersedRegion) (E.seamMark P) z := by
    apply Q.phys_injOn_annulus (hl (φ z)).2.2 (onSheet z.1 z.2)
    exact (hl (φ z)).1.trans (E.mark z.1 z.2).symm
  have hk' (z : Bool × RoundBall.Boundary d) :
      r' (φ z)=boundaryMark (f:=A.immersedRegion) (hostMark P A edge) z :=
    Subtype.ext (hl (φ z)).2.1
  let Ψ := gluedReparam (boundaryMark (f:=AQ.immersedRegion) (E.seamMark P))
    (boundaryMark (f:=A.immersedRegion) (hostMark P A edge)) l r' φ surj hl' hk'
  refine ⟨Ψ.trans e,fun p => hleft p,fun y => hright y,fun x => htube x,fun y => hann y,?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | _ a =>
    rcases a with p|y
    · exact hleft p
    · exact hright y

end Quotient

section Retained
open InnerCap Geometry.RoundBall
variable (F : SmoothDiskEmbedding d) (i : Fin d) (ν : F.toImmersedRegion.UnitNormal)
  {s b w a : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
  (O I : Bool → SmoothDiskEmbedding d) {Rm : Set (Ambient d)} {r : ℝ} {o : Ambient d} {L R δ : ℝ}

/-- **The retained section in the glued immersion.** In the physical merging
recipe with the old host `closedBall o L` minus the two open disks, the
buffered retained region `closedBall o L \ thickening (a/2) Γ` has an
embedded continuous section of the Section 8 glued immersion of the bridge
and the native old host. The section uses the tube wherever the tube is
present, its physical coordinate is the identity, and its domain contains the
`a/4`-buffer of `B`, `C` and the exterior inside the ball. -/
theorem retained_section_in_glued
    (Q : Overlap (roundedTubeBody F i ν hs tube b w) (⋃ j,(O j).image \ interior (I j).image)
      (⋃ j,windowCore F i ν hs tube j b) (⋃ j,faceWindow F i ν hs tube j b) Rm r)
    (sheet : HasBufferedRetainedSheet F i ν hs tube (a:=a) O I Q) (AQ : AtlasData Q.phys)
    (P : Placement O o L R δ) (A : AtlasData (Subtype.val : ↥(oldHost O o L) → Ambient d))
    (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O o L)}) :
    letI := AQ.chartedSpace
    letI := AQ.boundaryChartedSpace
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ (E : EndLabels AQ.immersedRegion O), (∀ j x, (E.lab j x).val ∈ range Q.annulusPoint) →
      ∃ g : C(↥(closedBall o L \ thickening (a/2) (F.boundaryMap '' band i)),
          Glued (boundaryMark (f:=AQ.immersedRegion) (E.seamMark P))
            (boundaryMark (f:=A.immersedRegion) (hostMark P A edge))),
        IsEmbedding g ∧
        (∀ x, Glued.physicalMap _ _ AQ.immersedRegion.map A.immersedRegion.map
          (agree_marks P A edge E) (g x)=x.val) ∧
        (∀ (x : ↥(closedBall o L \ thickening (a/2) (F.boundaryMap '' band i)))
          (ht : x.val ∈ roundedTubeBody F i ν hs tube b w),
          g x=Glued.left _ _ (Q.tubePoint ⟨x.val,ht⟩)) ∧
        closedBall o L ∩ cthickening (a/4) ((configuration F i a).B ∪ (configuration F i a).C ∪
          (closedBall o L \ (configuration F i a).support)) ⊆
            closedBall o L \ thickening (a/2) (F.boundaryMap '' band i) := by
  letI := AQ.chartedSpace
  letI := AQ.boundaryChartedSpace
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro E onSheet
  obtain ⟨Q',glue,fsec,emb,phys,pref,_,buf⟩ := sheet (closedBall o L) (isCompact_closedBall o L)
    (fun j => (P.image_subset_ball j).trans ball_subset_closedBall)
  obtain ⟨Φ,_,_,ht,_,hphys⟩ := glued_homeomorph_overlap Q Q' glue AQ P A edge E onSheet
  refine ⟨⟨fun x => Φ.symm (fsec x),Φ.symm.continuous.comp fsec.continuous⟩,
    Φ.symm.isEmbedding.comp emb,fun x => ?_,fun x hx => ?_,buf⟩
  · rw [←hphys]
    change Q'.phys (Φ (Φ.symm (fsec x)))=x.val
    rw [Φ.apply_symm_apply]
    exact phys x
  · change Φ.symm (fsec x)=_
    rw [pref x hx,←ht,Φ.symm_apply_apply]

end Retained
end ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.gluedReparam,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.glued_homeomorph_overlap,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.retained_section_in_glued] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
