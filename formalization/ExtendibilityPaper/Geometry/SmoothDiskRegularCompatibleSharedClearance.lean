import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHost
import ExtendibilityPaper.Geometry.ThickeningFrontier

/-!
# Quantitative clearance of the actual shared region

The whole closed eighth-scale patch neighborhoods lie in the two actual
hole interiors. Shared points avoid both interiors and the original disk
interior. A genuine nearest frontier point therefore gives strict clearance
from the entire disk. No boundary-level, reach, curvature, or outer-cover
hypothesis is needed for this estimate.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {X : Set (Ambient d)} {a : ℝ} (ha : 0<a)

/-- A shared point avoids each actual closed eighth-scale patch buffer. -/
theorem regularCompatibleSharedRegion_not_mem_patch_buffers {z : Ambient d}
    (hz : z∈F.regularCompatibleSharedRegion i X a ha) :
    z∉cthickening (a/8) (F.upperPatch i) ∧
      z∉cthickening (a/8) (F.lowerPatch i) :=
  ⟨fun h => hz.1.1.2 (F.eighth_neighborhood_subset_interior_regularCompatibleUpperHole i ha h),
    fun h => hz.1.2.2 (F.eighth_neighborhood_subset_interior_regularCompatibleLowerHole i ha h)⟩

/-- Strict clearance holds for all shared points, including their retained
inner boundaries and all outer-boundary points. -/
theorem regularCompatibleSharedRegion_infDist_gt_eighth {z : Ambient d}
    (hz : z∈F.regularCompatibleSharedRegion i X a ha) : a/8 < infDist z F.image := by
  obtain ⟨p,hp,hd⟩ := exists_frontier_nearest F.isCompact_image
    ⟨F.outerBallCenter,F.outerBallCenter_mem_image⟩ hz.2
  have havoid := F.regularCompatibleSharedRegion_not_mem_patch_buffers i ha hz
  apply lt_of_not_ge
  intro hle
  have hdist : dist z p≤a/8 := hd ▸ hle
  rw [← F.boundaryMap_range_eq_frontier,← F.lowerPatch_union_upperPatch i] at hp
  rcases hp with hp | hp
  · exact havoid.2 (mem_cthickening_of_dist_le z p (a/8) _ hp hdist)
  · exact havoid.1 (mem_cthickening_of_dist_le z p (a/8) _ hp hdist)

/-- The weak bound is convenient when combining source collar margins. -/
theorem regularCompatibleSharedRegion_infDist_ge_eighth {z : Ambient d}
    (hz : z∈F.regularCompatibleSharedRegion i X a ha) : a/8 ≤ infDist z F.image :=
  (F.regularCompatibleSharedRegion_infDist_gt_eighth i ha hz).le

/-- Even the full closed eighth-scale ball remains exterior to the disk. -/
theorem regularCompatibleSharedRegion_closedBall_subset_exterior {z : Ambient d}
    (hz : z∈F.regularCompatibleSharedRegion i X a ha) :
    closedBall z (a/8) ⊆ F.imageᶜ := by
  intro y hy hK
  have hd := F.regularCompatibleSharedRegion_infDist_gt_eighth i ha hz
  have hp : infDist z F.image≤dist z y := infDist_le_dist_of_mem hK
  have hzy : dist z y≤a/8 := by simpa only [mem_closedBall,dist_comm] using hy
  exact (not_lt_of_ge (hp.trans hzy)) hd

/-- The requested open sixteenth-scale neighborhood is an actual exterior window. -/
theorem regularCompatibleSharedRegion_ball_subset_exterior {z : Ambient d}
    (hz : z∈F.regularCompatibleSharedRegion i X a ha) :
    ball z (a/16) ⊆ F.imageᶜ :=
  (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans
    (F.regularCompatibleSharedRegion_closedBall_subset_exterior i ha hz)

/-- Points in the smaller closed ball retain strict sixteenth-scale clearance. -/
theorem regularCompatibleSharedRegion_nearby_infDist {z y : Ambient d}
    (hz : z∈F.regularCompatibleSharedRegion i X a ha)
    (hy : y∈closedBall z (a/16)) : a/16 < infDist y F.image := by
  have hd := F.regularCompatibleSharedRegion_infDist_gt_eighth i ha hz
  have hb : infDist z F.image≤ infDist y F.image+dist z y := infDist_le_infDist_add_dist
  have hzy : dist z y≤a/16 := by simpa only [mem_closedBall,dist_comm] using hy
  linarith

/-- Any bounded normal displacement of a shared point stays in the genuine
physical exterior. The direction need only have norm at most one. -/
theorem regularCompatibleSharedRegion_normalOffset_exterior {z n : Ambient d} {t : ℝ}
    (hz : z∈F.regularCompatibleSharedRegion i X a ha)
    (hn : ‖n‖≤1) (ht : |t|≤a/8) : z+t • n∈F.imageᶜ := by
  apply F.regularCompatibleSharedRegion_closedBall_subset_exterior i ha hz
  change dist (z+t • n) z≤a/8
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hn (abs_nonneg t)).trans (by simpa using ht)

/-- Smaller normal displacements preserve a quantitative margin for further
chart continuation or gluing. -/
theorem regularCompatibleSharedRegion_normalOffset_infDist {z n : Ambient d} {t : ℝ}
    (hz : z∈F.regularCompatibleSharedRegion i X a ha)
    (hn : ‖n‖≤1) (ht : |t|≤a/16) : a/16 < infDist (z+t • n) F.image := by
  apply F.regularCompatibleSharedRegion_nearby_infDist i ha hz
  change dist (z+t • n) z≤a/16
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hn (abs_nonneg t)).trans (by simpa using ht)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_not_mem_patch_buffers,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_infDist_gt_eighth,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_infDist_ge_eighth,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_closedBall_subset_exterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_ball_subset_exterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_nearby_infDist,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_normalOffset_exterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_normalOffset_infDist] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
