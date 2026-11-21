import ExtendibilityPaper.SectionNine.MergingRetainedOccurrence

/-! Filling out the annulus sheet with the old exterior is exactly the
Section 8 quotient along their common material faces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open SectionEight
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T S K Wn D old seam : Set E} {r : ℝ}
    (Q : Overlap T S K Wn D r) (Q' : Overlap T (S∪old) K Wn D r)

def IsExteriorGluing (seam : Set E) : Prop :=
    ∃ (l : ↥seam ↪ Q.Bridge) (r' : ↥seam ↪ ↥old) (e : Glued l r' ≃ₜ Q'.Bridge),
      (∀ z, Q.phys (l z)=z.val ∧ (r' z).val=z.val ∧ l z∈range Q.annulusPoint) ∧
      (∀ p,Q'.phys (e (Glued.left l r' p))=Q.phys p) ∧
      (∀ y,Q'.phys (e (Glued.right l r' y))=y.val) ∧
      (∀ x,e (Glued.left l r' (Q.tubePoint x))=Q'.tubePoint x) ∧
      (∀ y,e (Glued.right l r' y)∈range Q'.annulusPoint)

/-- The homeomorphism commutes with physical projection on each parent
and carries the original tube to the retained tube sheet, pointwise. -/
theorem exterior_gluing (compact : IsCompact old) (face : seam=Q.annulusPiece ∩ old) :
    IsExteriorGluing Q Q' seam := by
  let := isCompact_iff_compactSpace.mp compact
  have incl : Q.annulusPiece ⊆ Q'.annulusPiece := fun _ h => h.imp Or.inl id
  let inc (x : ↥Q.annulusPiece) : ↥Q'.annulusPiece := ⟨x.val,incl x.property⟩
  let o (y : ↥old) := Q'.annulusPoint ⟨y.val,Or.inl (Or.inr y.property)⟩
  let a (x : ↥Q.annulusPiece) := Q'.annulusPoint (inc x)
  have agree (z : ↥(T ∩ K)) : Q'.tubePoint (Overlap.seamTube z)=a (Q.seamAnnulus z) :=
    Q'.tubePoint_eq_annulusPoint_iff.mpr ⟨rfl,z.property.2⟩
  let g := Glued.physicalMap Overlap.seamTube Q.seamAnnulus Q'.tubePoint a agree
  have cg : Continuous g := Glued.continuous_physicalMap _ _ _ _ _ Q'.continuous_tubePoint
    (Q'.continuous_annulusPoint.comp (continuous_subtype_val.subtype_mk _))
  have co : Continuous o := Q'.continuous_annulusPoint.comp (continuous_subtype_val.subtype_mk _)
  have coord (x : Q.Bridge) : Q'.phys (g x)=Q.phys x := by
    rcases Q.bridge_cover x with ⟨x,rfl⟩|⟨y,rfl⟩ <;> rfl
  have ig : Injective g := by
    intro x y h
    rcases Q.bridge_cover x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases Q.bridge_cover y with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact congrArg Q.tubePoint (Q'.tubePoint_injective h)
    · exact Q.tubePoint_eq_annulusPoint_iff.mpr (Q'.tubePoint_eq_annulusPoint_iff.mp h)
    · exact (Q.tubePoint_eq_annulusPoint_iff.mpr (Q'.tubePoint_eq_annulusPoint_iff.mp h.symm)).symm
    · apply congrArg Q.annulusPoint
      exact Subtype.ext (congrArg Q'.phys h)
  have io : Injective o := fun _ _ h => Subtype.ext (congrArg Q'.phys h)
  have parts (z : ↥seam) : z.val∈Q.annulusPiece ∩ old := (Set.ext_iff.mp face z.val).mp z.property
  let l : ↥seam ↪ Q.Bridge := ⟨fun x => Q.annulusPoint ⟨x.val,(parts x).1⟩,
    fun _ _ h => Subtype.ext (congrArg Q.phys h)⟩
  let r' : ↥seam ↪ ↥old := ⟨fun x => ⟨x.val,(parts x).2⟩,fun _ _ h => Subtype.ext (congrArg (fun y : ↥old => y.val) h)⟩
  let h := Glued.physicalMap l r' g o (fun _ => rfl)
  have ch : Continuous h := Glued.continuous_physicalMap _ _ _ _ _ cg co
  have cross (x : Q.Bridge) (y : ↥old) (he : g x=o y) : Glued.left l r' x=Glued.right l r' y := by
    have shared : ∃ w : ↥Q.annulusPiece, w.val=y.val ∧ Q.annulusPoint w=x := by
      rcases Q.bridge_cover x with ⟨u,rfl⟩|⟨w,rfl⟩
      · obtain ⟨eq,hit⟩ := Q'.tubePoint_eq_annulusPoint_iff.mp he
        exact ⟨⟨u.val,Q.seam_subset_annulusPiece ⟨u.property,hit⟩⟩,eq,
          (Q.tubePoint_eq_annulusPoint_iff.mpr ⟨rfl,hit⟩).symm⟩
      · exact ⟨w,congrArg Q'.phys he,rfl⟩
    obtain ⟨w,eq,matchW⟩ := shared
    let z : ↥seam := ⟨w.val,face.symm ▸ ⟨w.property,eq ▸ y.property⟩⟩
    exact (Glued.left_eq_right_iff l r').mpr ⟨z,matchW,Subtype.ext eq⟩
  have inject : Injective h := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ u =>
      induction y using Quotient.inductionOn with
      | _ v =>
        rcases u with x|x <;> rcases v with y|y <;> intro he
        · exact congrArg (Glued.left l r') (ig he)
        · exact cross x y he
        · exact (cross y x he.symm).symm
        · exact congrArg (Glued.right l r') (io he)
  have onto : Surjective h := by
    intro p
    rcases Q'.bridge_cover p with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨Glued.left l r' (Q.tubePoint x),rfl⟩
    · rcases y.property with (oldShell|exterior)|core
      · exact ⟨Glued.left l r' (Q.annulusPoint ⟨y.val,Or.inl oldShell⟩),rfl⟩
      · exact ⟨Glued.right l r' ⟨y.val,exterior⟩,rfl⟩
      · exact ⟨Glued.left l r' (Q.annulusPoint ⟨y.val,Or.inr core⟩),rfl⟩
  let e := (Equiv.ofBijective h ⟨inject,onto⟩).toHomeomorphOfContinuousClosed ch ch.isClosedMap
  exact ⟨l,r',e,fun _ => ⟨rfl,rfl,mem_range_self _⟩,coord,fun _ => rfl,fun _ => rfl,fun _ => mem_range_self _⟩

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.exterior_gluing
