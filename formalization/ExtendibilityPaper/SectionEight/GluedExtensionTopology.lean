import ExtendibilityPaper.SectionEight.GluedExtensionPlacements

/-! The placements are genuine topological embeddings at the attachment
height zero as well as on the open strips. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionEight.ExtensionSide
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
variable {M S X D N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S] [T2Space S] [CompactSpace S]
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace d) X] [T2Space X]
  [TopologicalSpace D] [ChartedSpace (Ambient (d-1)) D]
  [TopologicalSpace N] [CompactSpace N]
  (b : SmoothBoundary d M S) (B : SmoothBoundary d X D)
  (j : N ↪ S) (hj : IsOpenEmbedding j)
  {a : ℝ} (e : Placement (M := M) j a (D := D) (X := X))

theorem embedding_original (x : M) : embedding (B := B) b e (original b a x) = original B a (e.own x) :=
  embedding_parentPoint (B := B) b e (.inl x)

include hj in
/-- Pasting the compact original and the two compact closed strips supplies
continuity across the seam, including the two representations of depth zero. -/
theorem closedEmbedding (own_cont : Continuous e.own) (keep_cont : Continuous e.keep)
    (keep_edge : ∀ s, B.inclusion (e.keep s) = e.own (b.inclusion s.val))
    (crossing : N × Icc (-a) 0 → X) (cross_cont : Continuous crossing)
    (cross_edge : ∀ p, p.2.val = 0 → crossing p = e.own (b.inclusion (j p.1)))
    (cross_neg : ∀ (p : N × Ico (-a) 0), crossing (p.1,closedDepth a p.2) = e.cross p) :
    IsClosedEmbedding (embedding (B := B) b e) := by
  let ι := embedding (B := B) b e
  have h₁ (p : ↥(range j)ᶜ × Icc (-a) 0) :
      ι (outer b a (p.1.val,p.2)) = outer B a (e.keep p.1,p.2) := by
    by_cases ht : p.2.val = 0
    · have h := (original_eq_outer_iff b a (b.inclusion p.1.val) (p.1.val,p.2)).mpr ⟨rfl,ht⟩
      rw [←h,show ι (original b a (b.inclusion p.1.val)) = original B a (e.own (b.inclusion p.1.val)) from embedding_original b B j e _]
      exact (original_eq_outer_iff B a _ _).mpr ⟨(keep_edge _).symm,ht⟩
    · let t : Ico (-a) 0 := ⟨p.2.val,p.2.property.1,lt_of_le_of_ne p.2.property.2 ht⟩
      exact embedding_parentPoint (B := B) b e (.inr (.inl (p.1,t)))
  have h₂ (p : N × Icc (-a) 0) :
      ι (outer b a (j p.1,p.2)) = original B a (crossing p) := by
    by_cases ht : p.2.val = 0
    · have h := (original_eq_outer_iff b a (b.inclusion (j p.1)) (j p.1,p.2)).mpr ⟨rfl,ht⟩
      rw [←h,cross_edge p ht]
      exact embedding_original b B j e _
    · let t : Ico (-a) 0 := ⟨p.2.val,p.2.property.1,lt_of_le_of_ne p.2.property.2 ht⟩
      have hh : crossing p = e.cross (p.1,t) := cross_neg (p.1,t)
      rw [hh]
      exact embedding_parentPoint (B := B) b e (.inr (.inr (p.1,t)))
  apply Continuous.isClosedEmbedding _ ι.injective
  apply (continuous_iff_on_pieces b a ι).mpr
  constructor
  · have hh : ι ∘ original b a = original B a ∘ e.own := funext (embedding_original b B j e)
    rw [hh]; exact (continuous_original B a).comp own_cont
  · letI : CompactSpace ↥(range j)ᶜ := isCompact_iff_compactSpace.mp hj.isOpen_range.isClosed_compl.isCompact
    let q : ((↥(range j)ᶜ × Icc (-a) 0) ⊕ (N × Icc (-a) 0)) → S × Icc (-a) 0 :=
      Sum.elim (Prod.map Subtype.val id) (Prod.map j id)
    have hq : IsQuotientMap q := by
      apply IsQuotientMap.of_surjective_continuous
      · rintro ⟨s,t⟩
        by_cases hs : s ∈ range j
        · obtain ⟨z,rfl⟩ := hs; exact ⟨.inr (z,t),rfl⟩
        · exact ⟨.inl (⟨s,hs⟩,t),rfl⟩
      · exact (continuous_subtype_val.prodMap continuous_id).sumElim (hj.continuous.prodMap continuous_id)
    apply hq.continuous_iff.mpr
    apply continuous_sum_dom.mpr
    constructor
    · change Continuous (fun p : ↥(range j)ᶜ × Icc (-a) 0 => ι (outer b a (p.1.val,p.2)))
      simp_rw [h₁]
      exact (continuous_outer B a).comp (keep_cont.prodMap continuous_id)
    · change Continuous (fun p : N × Icc (-a) 0 => ι (outer b a (j p.1,p.2)))
      simp_rw [h₂]
      exact (continuous_original B a).comp cross_cont

end ExtendibilityPaper.SectionEight.ExtensionSide
