import ExtendibilityPaper.SectionNine.SeparatedEquator
import ExtendibilityPaper.Geometry.SmoothDiskInnerNeighborhood

/-! Cutting the occupied tube of the buffered reverse recipe in the actual
smooth core. The equator of the inward parallel disk has a physical buffer
from both surviving arms, even after enlarging the erased region. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.ReverseParallelCore
open Set Metric Geometry MicroRecipe

variable {d : ℕ} [NeZero d] (J : SmoothDiskEmbedding d) (i : Fin d)

def lowerBody : Set (Ambient d) := J.map '' {x | x.val i ≤ 0}
def upperBody : Set (Ambient d) := J.map '' {x | 0 ≤ x.val i}
def cut : Set (Ambient d) := J.map '' {x | x.val i = 0}

theorem half_union : lowerBody J i ∪ upperBody J i = J.image := by
  rw [lowerBody, upperBody, ← image_union]
  have h : {x : RoundBall.Source d | x.val i ≤ 0} ∪ {x | 0 ≤ x.val i} = univ :=
    eq_univ_of_forall fun x => le_total (x.val i) 0
  rw [h, image_univ]
  rfl

theorem half_inter : lowerBody J i ∩ upperBody J i = cut J i := by
  rw [lowerBody, upperBody, ← image_inter J.injective, cut]
  congr 1
  ext x
  change (x.val i ≤ 0 ∧ 0 ≤ x.val i) ↔ x.val i = 0
  exact le_antisymm_iff.symm

variable (F : SmoothDiskEmbedding d)

private theorem difference_le (x y : Ambient d) :
    patchDifference F i x - patchDifference F i y ≤ 2 * dist x y := by
  have h₁ : infDist x (F.lowerPatch i) ≤ infDist y (F.lowerPatch i) + dist x y :=
    infDist_le_infDist_add_dist
  have h₂ : infDist y (F.upperPatch i) ≤ infDist x (F.upperPatch i) + dist y x :=
    infDist_le_infDist_add_dist
  rw [dist_comm y x] at h₂
  unfold patchDifference
  linarith

/-- In the smooth inward parallel disk the marked lower and upper faces
lie on the respective sides of the physical distance bisector. -/
theorem parallel_patch_signs {R a : ℝ} (ha : 0 < a) (haR : a ≤ R/4)
    (normal : F.toImmersedRegion.UnitNormal) (hR : 0 < R)
    (ht : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))
    (hc : F.toImmersedRegion.CurvatureBound normal R) :
    let K := F.smoothInnerDisk normal hR ht ha haR hc
    (∀ x ∈ K.lowerPatch i, patchDifference F i x ≤ 0) ∧
    (∀ x ∈ K.upperPatch i, 0 ≤ patchDifference F i x) := by
  let K := F.smoothInnerDisk normal hR ht ha haR hc
  let n := F.outwardNormal normal hR ht
  have at_foot (p : RoundBall.Boundary d) :
      infDist (K.boundaryMap p) (range F.boundaryMap) = a ∧
      dist (K.boundaryMap p) (F.boundaryMap p) = a := by
    have h := F.toImmersedRegion.normalTube_infDist n
      (F.outwardNormal_normalTube_injOn normal hR ht) p (-a)
      (by rw [abs_neg, abs_of_pos ha]; linarith)
    change infDist (F.boundaryMap p + (-a) • n.map p) (range F.boundaryMap) = |-a| at h
    rw [neg_smul, ← sub_eq_add_neg, abs_neg, abs_of_pos ha] at h
    change infDist ((F.smoothInnerDisk normal hR ht ha haR hc).boundaryMap p) _ = _ ∧ _
    rw [F.smoothInnerDisk_boundaryMap]
    refine ⟨h,?_⟩
    rw [dist_eq_norm]
    rw [show F.boundaryMap p - a • (F.outwardNormal normal hR ht).map p - F.boundaryMap p =
      -(a • (F.outwardNormal normal hR ht).map p) by abel, norm_neg, norm_smul,
      (F.outwardNormal normal hR ht).norm_one, Real.norm_eq_abs, abs_of_pos ha, mul_one]
  have hl (x : Ambient d) : infDist x (range F.boundaryMap) ≤ infDist x (F.lowerPatch i) :=
    infDist_le_infDist_of_subset (image_subset_range _ _) (F.lowerPatch_nonempty i)
  have hu (x : Ambient d) : infDist x (range F.boundaryMap) ≤ infDist x (F.upperPatch i) :=
    infDist_le_infDist_of_subset (image_subset_range _ _) (F.upperPatch_nonempty i)
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    have h := infDist_le_dist_of_mem (x := K.boundaryMap p)
      (show F.boundaryMap p ∈ F.lowerPatch i from ⟨p,hp,rfl⟩)
    exact sub_nonpos.mpr (h.trans ((at_foot p).2.le.trans ((at_foot p).1.ge.trans (hu _))))
  · rintro _ ⟨p,hp,rfl⟩
    have h := infDist_le_dist_of_mem (x := K.boundaryMap p)
      (show F.boundaryMap p ∈ F.upperPatch i from ⟨p,hp,rfl⟩)
    exact sub_nonneg.mpr (h.trans ((at_foot p).2.le.trans ((at_foot p).1.ge.trans (hl _))))

/-- The same cut separates the occupied tube into complementary pieces and
has a buffer at its rim in the physical metric. -/
structure OccupiedCut (q : Configuration (Ambient d)) (a : ℝ) : Prop where
  image : J.image = q.C
  cover : (q.B ∪ lowerBody J i) ∪ (q.D ∪ upperBody J i) = q.B ∪ q.C ∪ q.D
  overlap : (q.B ∪ lowerBody J i) ∩ (q.D ∪ upperBody J i) = cut J i
  lower_clear : ∀ x ∈ J.lowerPatch i, ∀ y ∈ q.D, a/8 < dist x y
  upper_clear : ∀ x ∈ J.upperPatch i, ∀ y ∈ q.B, a/8 < dist x y
  rim : ∀ x ∈ J.equator i, ∀ y ∈ closedBall x (a/8), y ∈ q.B ∪ q.C ∪ q.D ↔ y ∈ q.C

theorem exists_occupiedCut {a : ℝ} (ha : 0 < a) (htame : F.IsTameBoundary (8*a))
    (Z : Set (Ambient d)) (inner : balancedBand F i a (a/4) ⊆ Z)
    (sub : Z ⊆ (F.configuration i a).B ∪ (F.configuration i a).D ∪ (F.configuration i a).E) :
    ∃ J : SmoothDiskEmbedding d, OccupiedCut J i (enlargeErased (F.configuration i a) Z sub) a := by
  obtain ⟨hR,normal,hc,ht⟩ := htame
  have haR : a ≤ 8*a/4 := by linarith
  let J := F.smoothInnerDisk normal hR ht ha haR hc
  let q := enlargeErased (F.configuration i a) Z sub
  have hJ : J.image = q.C := F.smoothInnerDisk_image_configuration normal hR ht ha haR hc i
  obtain ⟨hl,hu⟩ := parallel_patch_signs i F ha haR normal hR ht hc
  have hB (y : Ambient d) (hy : y ∈ q.B) : patchDifference F i y < -(a/4) := by
    change y ∈ thickening a (F.lowerPatch i) \ thickening a (F.upperPatch i) ∧ y ∉ Z at hy
    have hgap : ¬ |patchDifference F i y| ≤ a/4 := fun h => hy.2 (inner ⟨Or.inl hy.1.1,h⟩)
    simp only [mem_sdiff,mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty i),
      mem_thickening_iff_infDist_lt (F.upperPatch_nonempty i),not_lt] at hy
    have hs : patchDifference F i y < 0 := sub_neg.mpr (hy.1.1.trans_le hy.1.2)
    rw [abs_of_neg hs] at hgap
    linarith
  have hD (y : Ambient d) (hy : y ∈ q.D) : a/4 < patchDifference F i y := by
    change y ∈ thickening a (F.upperPatch i) \ thickening a (F.lowerPatch i) ∧ y ∉ Z at hy
    have hgap : ¬ |patchDifference F i y| ≤ a/4 := fun h => hy.2 (inner ⟨Or.inr hy.1.1,h⟩)
    simp only [mem_sdiff,mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty i),
      mem_thickening_iff_infDist_lt (F.upperPatch_nonempty i),not_lt] at hy
    have hs : 0 < patchDifference F i y := sub_pos.mpr (hy.1.1.trans_le hy.1.2)
    rwa [abs_of_pos hs, not_le] at hgap
  have lc (x : Ambient d) (hx : x ∈ J.lowerPatch i) (y : Ambient d) (hy : y ∈ q.D) :
      a/8 < dist x y := by
    have h := difference_le i F y x
    rw [dist_comm y x] at h
    linarith [hl x hx,hD y hy]
  have uc (x : Ambient d) (hx : x ∈ J.upperPatch i) (y : Ambient d) (hy : y ∈ q.B) :
      a/8 < dist x y := by linarith [difference_le i F x y, hu x hx, hB y hy]
  have hUnion := (half_union J i).trans hJ
  refine ⟨J,hJ,?_,?_,lc,uc,?_⟩
  · rw [← hUnion]
    ext x
    simp only [mem_union]
    tauto
  · rw [← half_inter]
    ext x
    have hcL : lowerBody J i ⊆ q.C := hUnion ▸ subset_union_left
    have hcU : upperBody J i ⊆ q.C := hUnion ▸ subset_union_right
    have hbc : x ∈ q.B → x ∈ q.C → False := fun h k => disjoint_left.mp q.disjoint_BC h k
    have hbd : x ∈ q.B → x ∈ q.D → False := fun h k => disjoint_left.mp q.disjoint_BD h k
    have hcd : x ∈ q.C → x ∈ q.D → False := fun h k => disjoint_left.mp q.disjoint_CD h k
    have h₁ := @hcL x
    have h₂ := @hcU x
    simp only [mem_union,mem_inter_iff]
    tauto
  · intro x hx y hy
    have hdist : dist x y ≤ a/8 := by simpa [dist_comm] using hy
    have h₁ : y ∉ q.B := fun h => (uc x (J.equator_subset_upperPatch i hx) y h).not_ge hdist
    have h₂ : y ∉ q.D := fun h => (lc x (J.equator_subset_lowerPatch i hx) y h).not_ge hdist
    simp only [mem_union]
    tauto

end ExtendibilityPaper.SectionNine.ReverseParallelCore
