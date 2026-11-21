import ExtendibilityPaper.SectionNine.ThickenedEquator
import ExtendibilityPaper.Geometry.RawRecipeSmoothScaleReduction
import ExtendibilityPaper.Geometry.SmoothDiskPatchSmoothing

/-! A buffered variant of the widening in Theorem 9.13. The difference of
distances to the two physical hemisphere images controls the separation of
the surviving B and D pieces. The estimate is stable under rounding between
the two displayed bands. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine
open Set Metric Geometry Geometry.MicroRecipe
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

def patchDifference (x : Ambient d) :=
  infDist x (F.lowerPatch i) - infDist x (F.upperPatch i)

def balancedBand (a b : ℝ) : Set (Ambient d) :=
  (thickening a (F.lowerPatch i) ∪ thickening a (F.upperPatch i)) ∩
    {x | |patchDifference F i x| ≤ b}

private theorem band_in_sides (a b : ℝ) : balancedBand F i a b ⊆
    (F.configuration i a).B ∪ (F.configuration i a).D ∪ (F.configuration i a).E := by
  intro x h
  have hh := h.1
  change x ∈ (_ \ _) ∪ (_ \ _) ∪ (_ ∩ _)
  simp only [mem_union,mem_sdiff,mem_inter_iff] at *
  tauto

private theorem band_in_target {a : ℝ} (ha : 0 < a) : balancedBand F i a (a/2) ⊆
    (F.configuration i (2*a)).input ∩ (F.configuration i (2*a)).discardedSide := by
  rw [F.configuration_input,F.configuration_discardedSide]
  intro x h
  have hm := h.1
  have hb := abs_le.mp (show |patchDifference F i x| ≤ a/2 from h.2)
  unfold patchDifference at hb
  simp only [mem_union,mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty i),
    mem_thickening_iff_infDist_lt (F.upperPatch_nonempty i)] at hm
  simp only [mem_inter_iff,mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty i),
    mem_thickening_iff_infDist_lt (F.upperPatch_nonempty i)]
  rcases hm with hl | hu <;> constructor <;> linarith [hb.1,hb.2]

/-- Any smoothing confined between the two distance bands leaves the
whole surviving B a definite distance from the whole surviving D. -/
theorem separated_equator {a : ℝ} (ha : 0 < a) (Z : Set (Ambient d))
    (hinner : balancedBand F i a (a/4) ⊆ Z) (houter : Z ⊆ balancedBand F i a (a/2)) :
    let q := enlargeErased (F.configuration i a) Z (houter.trans (band_in_sides F i a _))
    Configuration.Stronger q (F.configuration i (2*a)) ∧
      ∀ x ∈ q.B, ∀ y ∈ q.D, a/4 < dist x y := by
  refine ⟨enlargeErased_stronger (F.configuration_stronger i (by linarith)) Z _
    (houter.trans (band_in_target F i ha)),?_⟩
  intro x hx y hy
  change (x ∈ (thickening a (F.lowerPatch i) \ thickening a (F.upperPatch i))) ∧ x ∉ Z at hx
  change (y ∈ (thickening a (F.upperPatch i) \ thickening a (F.lowerPatch i))) ∧ y ∉ Z at hy
  have hx' : ¬ |patchDifference F i x| ≤ a/4 :=
    fun h => hx.2 (hinner ⟨Or.inl hx.1.1,h⟩)
  have hy' : ¬ |patchDifference F i y| ≤ a/4 :=
    fun h => hy.2 (hinner ⟨Or.inr hy.1.1,h⟩)
  simp only [patchDifference] at hx' hy'
  simp only [mem_sdiff,mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty i),
    mem_thickening_iff_infDist_lt (F.upperPatch_nonempty i),not_lt] at hx hy
  rw [abs_of_neg (by linarith [hx.1.1,hx.1.2])] at hx'
  rw [abs_of_pos (by linarith [hy.1.1,hy.1.2])] at hy'
  have hL : infDist y (F.lowerPatch i) ≤ infDist x (F.lowerPatch i) + dist y x :=
    infDist_le_infDist_add_dist
  rw [dist_comm y x] at hL
  have hU : infDist x (F.upperPatch i) ≤ infDist y (F.upperPatch i) + dist x y :=
    infDist_le_infDist_add_dist
  linarith

/-- A single threshold works for every standard configuration. At the
prescribed macroscopic thickness m*r the disk, the equator and the
separation of the two attaching regions have uniform quantitative bounds. -/
theorem exists_separated_scale_reduction {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (2*m) 4*r ≤ b) :
    let a := m*r
    let j := Fin.last n
    ∃ F : SmoothDiskEmbedding (n+1),
      F.IsTameBoundary (8*a) ∧ HasReach (F.equator j) (8*a) ∧
      ∃ q : Configuration (Ambient (n+1)), Configuration.Stronger q p.configuration ∧
        q.C = (F.configuration j a).C ∧ q.support = (F.configuration j a).support ∧
        ∀ x ∈ q.B, ∀ y ∈ q.D, a/4 < dist x y := by
  dsimp only
  have ha := mul_pos hm hr
  obtain ⟨F,hT,hreach,hstrong,_,_⟩ := p.exists_smooth_scale_reduction
    (by linarith : 0 < 2*m) (by norm_num : (0:ℝ)<4) hr hlarge
  have he : 4*(2*m*r)=8*(m*r) := by ring
  rw [he] at hT hreach
  rw [show 2*m*r=2*(m*r) by ring] at hstrong
  let j := Fin.last n
  let Z := balancedBand F j (m*r) (m*r/4)
  have houter : Z ⊆ balancedBand F j (m*r) (m*r/2) := by
    intro x h
    exact ⟨h.1,le_trans h.2 (by linarith : m*r/4 ≤ m*r/2)⟩
  have hsub := houter.trans (band_in_sides F j (m*r) _)
  let q := enlargeErased (F.configuration j (m*r)) Z hsub
  obtain ⟨horder,hsep⟩ := separated_equator F j ha Z (Subset.refl _) houter
  refine ⟨F,hT,hreach,q,horder.trans hstrong,rfl,?_,hsep⟩
  ext x
  change x ∈ ((_ \ _) ∪ _ ∪ (_ \ _) ∪ (_ ∪ Z)) ↔ x ∈ _
  have hz := @hsub x
  simp only [Configuration.support,mem_sdiff,mem_union] at *
  tauto

end ExtendibilityPaper.SectionNine
