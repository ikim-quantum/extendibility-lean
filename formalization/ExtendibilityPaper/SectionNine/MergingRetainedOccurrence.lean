import ExtendibilityPaper.SectionNine.MergingPhysicalOverlap

/-! Across the physical frontier of the tube, the preferred occurrence of
a retained point switches to the annulus precisely on the identified seam. -/
noncomputable section
open Set Topology Function
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T S K Wn D : Set E} {r : ℝ} (Q : Overlap T S K Wn D r)

omit [InnerProductSpace ℝ E] in
include Q in
/-- Extending the old sheet outside the attaching windows leaves their
gluing relation and the native tube unchanged. -/
theorem Overlap.extend_sheet {S' : Set E} (compact : IsCompact S') (incl : S⊆S')
    (localOld : S' ∩ Wn ⊆ S) : Overlap T S' K Wn D r where
  pos := Q.pos
  compact_T := Q.compact_T
  compact_A := compact
  closed_K := Q.closed_K
  compact_RK := Q.compact_RK
  buffer := Q.buffer
  fill := fun _ hx => Q.fill ⟨hx.1.imp (fun h => localOld ⟨h,hx.2⟩) id,hx.2⟩
  cover := (Q.cover.trans (union_subset_union_left _ (union_subset_union_left _ incl)))
  sep := fun _ hx => Q.sep ⟨⟨hx.1.1,localOld ⟨hx.1.2,hx.2⟩⟩,hx.2⟩

/-- An embedded continuous section on the retained physical set, with
the tube preferred at every point it occupies. -/
theorem retained_section (V : Set E) (covered : V \ T ⊆ Q.annulusPiece)
    (switch : frontier T ∩ closure (V \ T) ⊆ K) :
    ∃ f : C(↥V,Q.Bridge), IsEmbedding f ∧ (∀ x,Q.phys (f x)=x.val) ∧
      (∀ (x : ↥V) (h : x.val∈T), f x=Q.tubePoint ⟨x.val,h⟩) ∧
      ∀ (x : ↥V) (h : x.val∉T), f x=Q.annulusPoint ⟨x.val,covered ⟨x.property,h⟩⟩ := by
  classical
  let f (x : ↥V) := if h : x.val∈T then Q.tubePoint ⟨x.val,h⟩ else Q.annulusPoint ⟨x.val,covered ⟨x.property,h⟩⟩
  have left (x : ↥V) (h : x.val∈T) : f x=Q.tubePoint ⟨x.val,h⟩ := dite_eq_left h
  have right (x : ↥V) (h : x.val∉T) : f x=Q.annulusPoint ⟨x.val,covered ⟨x.property,h⟩⟩ := dite_eq_right h
  have phys (x : ↥V) : Q.phys (f x)=x.val := by by_cases h : x.val∈T <;> simp [f,h]
  let U : Set (↥V) := Subtype.val ⁻¹' T
  let L : Set (↥V) := Subtype.val ⁻¹' closure (V \ T)
  have clT : IsClosed U := Q.compact_T.isClosed.preimage continuous_subtype_val
  have clL : IsClosed L := isClosed_closure.preimage continuous_subtype_val
  have annClosed : IsClosed Q.annulusPiece := (Q.compact_A.union Q.compact_RK).isClosed
  have cov := closure_minimal covered annClosed
  have meet (x : ↥V) (hx : x∈L) : f x=Q.annulusPoint ⟨x.val,cov hx⟩ := by
    by_cases ht : x.val∈T
    · rw [left x ht]
      refine Q.tubePoint_eq_annulusPoint_iff.mpr ⟨rfl,switch ⟨⟨subset_closure ht,?_⟩,hx⟩⟩
      exact fun interior => (mem_closure_iff.mp hx _ isOpen_interior interior).elim
        (fun y hy => hy.2.2 (interior_subset hy.1))
    · exact right x ht
  have ct : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g (z : U) : ↥T := ⟨z.val.val,z.property⟩
    exact (Q.continuous_tubePoint.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun z : U => z.property) : Continuous g)).congr (fun z => (left z.val z.property).symm)
  have ca : ContinuousOn f L := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g (z : L) : ↥Q.annulusPiece := ⟨z.val.val,cov z.property⟩
    exact (Q.continuous_annulusPoint.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun z : L => cov z.property) : Continuous g)).congr (fun z => (meet z.val z.property).symm)
  have full : U∪L=univ := eq_univ_of_forall (fun x => by
    by_cases h : x.val∈T
    · exact Or.inl h
    · exact Or.inr (subset_closure (show x.val∈V \ T from ⟨x.property,h⟩)))
  have cont : Continuous f := continuousOn_univ.mp (full ▸ ct.union_of_isClosed ca clT clL)
  refine ⟨⟨f,cont⟩,?_,phys,left,right⟩
  apply IsEmbedding.of_comp cont Q.continuous_phys
  exact (show Q.phys ∘ f=Subtype.val from funext phys) ▸ IsEmbedding.subtypeVal

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.retained_section
