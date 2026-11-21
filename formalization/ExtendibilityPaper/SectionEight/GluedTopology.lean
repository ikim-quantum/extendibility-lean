import ExtendibilityPaper.SectionEight.GluedSpace

/-! The boundary pushout is Hausdorff. Both original spaces embed as
closed subspaces and retain their original off-seam topology. -/

namespace ExtendibilityPaper.SectionEight.Glued
open Set Topology
variable {M M' N : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N]
variable (l : N ↪ M) (r : N ↪ M')

omit [TopologicalSpace N] in
theorem isClosed_iff_pieces (S : Set (Glued l r)) :
    IsClosed S ↔ IsClosed (left l r ⁻¹' S) ∧ IsClosed (right l r ⁻¹' S) := by
  let q := @Quotient.mk' (M ⊕ M') (seamSetoid l r)
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  exact hq.isCoinducing.isClosed_preimage.symm.trans isClosed_sum_iff

theorem closedEmbedding_left (hl : Continuous l) (hr : IsClosedEmbedding r) :
    IsClosedEmbedding (left l r) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_quot_mk.comp continuous_inl) (left_injective l r)
  intro C hC
  change IsClosed (left l r '' C)
  apply (isClosed_iff_pieces _ _ _).mpr
  constructor
  · rwa [Set.preimage_image_eq _ (left_injective l r)]
  · have he : right l r ⁻¹' (left l r '' C) = r '' (l ⁻¹' C) := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        obtain ⟨z, rfl, rfl⟩ := (left_eq_right_iff _ _).mp hxy
        exact ⟨z, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨l z, hz, (left_eq_right_iff _ _).mpr ⟨z,rfl,rfl⟩⟩
    rw [he]
    exact hr.isClosedMap _ (hC.preimage hl)

theorem closedEmbedding_right (hl : IsClosedEmbedding l) (hr : Continuous r) :
    IsClosedEmbedding (right l r) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_quot_mk.comp continuous_inr) (right_injective l r)
  intro C hC
  change IsClosed (right l r '' C)
  apply (isClosed_iff_pieces _ _ _).mpr
  constructor
  · have he : left l r ⁻¹' (right l r '' C) = l '' (r ⁻¹' C) := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        obtain ⟨z, rfl, rfl⟩ := (left_eq_right_iff _ _).mp hyx.symm
        exact ⟨z, hy, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨r z, hz, ((left_eq_right_iff _ _).mpr ⟨z,rfl,rfl⟩).symm⟩
    rw [he]
    exact hl.isClosedMap _ (hC.preimage hr)
  · rwa [Set.preimage_image_eq _ (right_injective l r)]

theorem hausdorff [T2Space M] [T2Space M'] (hl : IsClosedEmbedding l) (hr : IsClosedEmbedding r) :
    T2Space (Glued l r) := by
  let L := left l r
  let R := right l r
  have hL := closedEmbedding_left l r hl.continuous hr
  have hR := closedEmbedding_right l r hl hr.continuous
  have hd : diagonal (Glued l r) =
      Prod.map L L '' diagonal M ∪ Prod.map R R '' diagonal M' := by
    ext ⟨x,y⟩
    constructor
    · rintro (h : x = y)
      subst y
      induction x using Quotient.inductionOn with
      | _ z =>
        rcases z with z | z
        · exact Or.inl ⟨(z,z),rfl,rfl⟩
        · exact Or.inr ⟨(z,z),rfl,rfl⟩
    · rintro (⟨⟨u,v⟩, (h : u = v), hxy⟩ | ⟨⟨u,v⟩, (h : u = v), hxy⟩)
      · exact (congrArg Prod.fst hxy).symm.trans ((congrArg L h).trans (congrArg Prod.snd hxy))
      · exact (congrArg Prod.fst hxy).symm.trans ((congrArg R h).trans (congrArg Prod.snd hxy))
  rw [t2_iff_isClosed_diagonal, hd]
  exact ((hL.prodMap hL).isClosedMap _ isClosed_diagonal).union
    ((hR.prodMap hR).isClosedMap _ isClosed_diagonal)

end ExtendibilityPaper.SectionEight.Glued
