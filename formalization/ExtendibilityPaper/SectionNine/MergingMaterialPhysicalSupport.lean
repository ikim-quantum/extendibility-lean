import ExtendibilityPaper.SectionNine.MergingStandardMaterialAttachment

/-! # Physical location of the complete merging material

The abstract bridge contains the portions added in rounding the two rims.
Every occurrence of that material still projects into BCDE. The two
outer seams, with a buffer on both sides, stay in the channel input BE.
-/
noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry MaterialCollar
variable {m : ℕ} [NeZero m] (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    {O I : Bool → SmoothDiskEmbedding (m+1)}
    (caps : HasPhysicalCapPlacement F i ha hρ O I)

omit [NeZero m] in
include caps in
/-- Around either physical gluing sphere the entire closed eighth-width
buffer is inside the input, even on its outer side. -/
theorem seam_neighborhood_in_input (j : Bool) :
    cthickening (a/8) (frontier (O j).image) ⊆ (configuration F i a).input := by
  have h := (cthickening_subset_thickening' (by linarith : 0<a/4) (by linarith : a/8<a/4)
    (frontier (O j).image)).trans (thickening_subset_of_subset _ (O j).isCompact_image.isClosed.frontier_subset)
  rw [input]
  cases j
  · exact (h.trans (caps false).2.1).trans subset_union_left
  · exact (h.trans (caps true).2.1).trans subset_union_right

variable (ν : F.toImmersedRegion.UnitNormal) {s c : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "T" => roundedTubeBody F i ν hs tube (a/8) c
local notation "K" => ⋃ j, windowCore F i ν hs tube j (a/8)
local notation "Wn" => ⋃ j, faceWindow F i ν hs tube j (a/8)

include caps in
/-- The core lies in the tube. All points of the rounded quotient,
including both added rim pieces, project to the original BCDE support. -/
theorem rounded_material_in_support (hsmall : a ≤ s/4) (hc : 0 < c) (hc' : c ≤ 1/32)
    {D : Set (Ambient (m+1))} {r : ℝ} (Q : Overlap T (⋃ j, (O j).image \ interior (I j).image) K Wn D r) :
    (configuration F i a).C ⊆ T ∧ range Q.phys ⊆ (configuration F i a).support := by
  have dim : 2 ≤ m+1 := by have := NeZero.pos m; omega
  obtain ⟨core,inside,-⟩ := roundedTubeBody_regions F i ν hs tube dim (by positivity : 0<a/8)
    (by linarith : a/8≤a) hsmall hc hc'
  have capSub (j : Bool) : thickening a (capImage F i j) ⊆ (configuration F i a).support := by
    rw [support_eq_thickening F i ha]
    exact thickening_subset_of_subset _ (fun _ hz => by
      obtain ⟨x,_,rfl⟩ := hz
      exact ⟨_,rfl⟩)
  refine ⟨core,?_⟩
  rintro _ ⟨p,rfl⟩
  rcases Q.bridge_cover p with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact inside x.property
  · change x.val ∈ _
    rcases x.property with hshell | rim
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hshell
      exact capSub j ((caps j).2.1 (self_subset_thickening (by positivity : 0<a/4) _ hj.1))
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (Q.core_subset_window rim.2)
      exact capSub j (thickening_mono (by linarith : a/8≤a) _
        (faceWindow_subset_thickening F i ν hs tube j (by positivity) hj))

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.rounded_material_in_support
