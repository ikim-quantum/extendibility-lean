import ExtendibilityPaper.SectionNine.ReverseArmMetricLevelWall
import ExtendibilityPaper.SectionNine.ReverseArmHeightWallEquator

/-! For a wall radius strictly larger than the slab thickness, the exact
metric level is smooth near its boundary. Where the nearest foot changes
from the interior of the patch to its rim, the smooth maximum uses only
the slab branch. Where the rim branch contributes, its squared distance
is the smooth squared distance to the equator. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricLevel
open _root_.ExtendibilityPaper.Geometry RoundBall ReverseArmHeightWall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

private theorem slab_smooth {R a : ℝ} (tame : F.IsTameBoundary R) {x : Ambient d}
    (hx : x ∈ thickening R (range F.boundaryMap)) :
    ContDiffAt ℝ ∞ (patchWall (range F.boundaryMap) a) x := by
  obtain ⟨_,ν,curv,tube⟩ := tame
  have sm := F.contDiffAt_signedNormalHeight ν tube curv hx
  apply ((sm.pow 2).sub contDiffAt_const).congr_of_eventuallyEq
  filter_upwards [isOpen_thickening.mem_nhds hx] with y hy
  change infDist y (range F.boundaryMap)^2-a^2 = (F.signedNormalHeight ν tube y)^2-a^2
  rw [← F.abs_signedNormalHeight ν tube hy,sq_abs]

/-- Smoothness on the open patch tube when the seam between the two
nearest-foot regimes lies strictly inside the pure slab branch. -/
theorem metricLevel_contDiffAt {R η a c : ℝ} (tame : F.IsTameBoundary R)
    (equator : ContDiffOn ℝ ∞ (fun y : Ambient d => infDist y (F.equator i)^2)
      (thickening R (F.equator i)))
    (hη : 0 < η) (gap : η < c^2-a^2) {x : Ambient d}
    (hx : infDist x (F.upperPatch i) < R) : ContDiffAt ℝ ∞ (metricLevel F i η a c) x := by
  have unionEq := F.lowerPatch_union_upperPatch i
  have sub : F.upperPatch i ⊆ range F.boundaryMap := unionEq ▸ subset_union_right
  have hxU := (mem_thickening_iff_infDist_lt (upperPatch_nonempty F i)).mpr hx
  have hxB : x ∈ thickening R (range F.boundaryMap) :=
    (mem_thickening_iff_infDist_lt (ReverseArmPhysicalDefiners.boundary_nonempty F)).mpr
      ((infDist_le_infDist_of_subset sub (upperPatch_nonempty F i)).trans_lt hx)
  have slab := slab_smooth (a:=a) F tame hxB
  by_cases below : infDist x (F.lowerPatch i) < infDist x (F.upperPatch i)
  · have hxL := (mem_thickening_iff_infDist_lt (lowerPatch_nonempty F i)).mpr (below.trans hx)
    have hxE : x ∈ thickening R (F.equator i) := by
      rw [← F.thickening_lowerPatch_inter_upperPatch i tame le_rfl]
      exact ⟨hxL,hxU⟩
    have eqSmooth := equator.contDiffAt (isOpen_thickening.mem_nhds hxE)
    have wall : ContDiffAt ℝ ∞ (patchWall (F.upperPatch i) c) x := by
      apply (eqSmooth.sub contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)).mem_nhds below,
        (isOpen_lt (continuous_infDist_pt _) continuous_const).mem_nhds hx] with y side small
      change infDist y (F.upperPatch i)^2-c^2 = infDist y (F.equator i)^2-c^2
      rw [infDist_equator_eq_upper F i tame (le_of_lt side) small]
    exact (smoothMaximum_contDiff η).contDiffAt.comp x (wall.prodMk slab)
  · obtain ⟨q,hq,distq⟩ := F.isCompact_boundary.exists_infDist_eq_dist
      (ReverseArmPhysicalDefiners.boundary_nonempty F) x
    have upper_le : infDist x (F.upperPatch i) ≤ infDist x (range F.boundaryMap) := by
      rw [distq]
      rw [← unionEq] at hq
      rcases hq with h|h
      · exact (not_lt.mp below).trans (infDist_le_dist_of_mem h)
      · exact infDist_le_dist_of_mem h
    have eq : infDist x (F.upperPatch i) = infDist x (range F.boundaryMap) :=
      le_antisymm upper_le (infDist_le_infDist_of_subset sub (upperPatch_nonempty F i))
    have cW (S : Set (Ambient d)) (b : ℝ) : Continuous (patchWall S b) :=
      ((continuous_infDist_pt S).pow 2).sub continuous_const
    have pure : η < patchWall (range F.boundaryMap) a x - patchWall (F.upperPatch i) c x := by
      unfold patchWall
      rw [eq]
      linarith
    apply slab.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const ((cW _ a).sub (cW _ c))).mem_nhds pure] with y hy
    exact smoothMaximum_eq_right hη (le_of_lt hy)

/-- Every boundary point of the physical hole lies in the smooth regime. -/
theorem metricLevel_contDiffAt_zero {R η a c : ℝ} (tame : F.IsTameBoundary R)
    (equator : ContDiffOn ℝ ∞ (fun y : Ambient d => infDist y (F.equator i)^2)
      (thickening R (F.equator i)))
    (hη : 0 < η) (gap : η < c^2-a^2) (hc : 0 ≤ c) (small : c < R)
    {x : Ambient d} (level : metricLevel F i η a c x = 0) :
    ContDiffAt ℝ ∞ (metricLevel F i η a c) x := by
  apply metricLevel_contDiffAt F i tame equator hη gap
  apply lt_of_le_of_lt _ small
  apply (patchWall_nonpos_iff hc x).mp
  apply (le_max_left _ _).trans
  exact (max_le_smoothMaximum hη _ _).trans (le_of_eq level)

end ExtendibilityPaper.SectionNine.ReverseArmMetricLevel
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.metricLevel_contDiffAt
