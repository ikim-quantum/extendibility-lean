import ExtendibilityPaper.SectionNine.MergingInnerAttachStart
import ExtendibilityPaper.SectionNine.MergingSmoothRimDistance

/-! # The boundary of the cap-side attaching set -/

noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
  (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
  (j : Bool)

theorem attachingPlanar_subset_open_cap (hd : 2 ≤ d) {b c : ℝ} (hb : 0 < b)
    (hbs : b ≤ s/4) (hc : 0 < c) :
    attachingPlanar F i ν hs tube j b c ⊆ ball 0 capRadius := by
  intro v hv
  have le := mem_closedBall_zero_iff.mp hv.1
  apply mem_ball_zero_iff.mpr
  apply lt_of_le_of_ne le
  intro eq
  have foot := (inverseStereoSphere_mem_rim i j v).mpr (by rw [eq])
  have zero := raisedExcess_eq_zero_of_foot_mem_rim F i ν hs tube hd j hb hbs foot
  change raisedRimDistanceSq F i ν hs tube j b v - (b/2)^2 = 0 at zero
  have level : (5/16+c)*b^2 ≤ raisedRimDistanceSq F i ν hs tube j b v := hv.2
  nlinarith [mul_pos hc (sq_pos_of_pos hb), sq_pos_of_pos hb]

/-- Restricting the distance superlevel to the material cap adds no boundary
at the rim of the stereographic disk. -/
theorem frontier_attachingPlanar (curv : F.toImmersedRegion.CurvatureBound ν s)
    (reach : HasReach (F.boundaryMap '' rim i j) s) (hd : 2 ≤ d) {b c : ℝ}
    (hb : 0 < b) (hbs : b ≤ s/4) (hc : 0 < c) (small : c ≤ 1/32) :
    frontier (attachingPlanar F i ν hs tube j b c) =
      {v | raisedRimDistanceSq F i ν hs tube j b v = (5/16+c)*b^2} ∩ ball 0 capRadius := by
  let A := attachingPlanar F i ν hs tube j b c
  let S := {v | (5/16+c)*b^2 ≤ raisedRimDistanceSq F i ν hs tube j b v}
  let U : Set (normalHyperplane (capAxis i j)) := ball 0 capRadius
  have incl : A ⊆ U := attachingPlanar_subset_open_cap F i ν hs tube j hd hb hbs hc
  have cmp : A ∩ U = S ∩ U := by
    ext v
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨ball_subset_closedBall h.2,h.1⟩,h.2⟩⟩
  have subset : frontier A ⊆ U :=
    (frontier_subset_iff_isClosed.mpr (isCompact_attachingPlanar F i ν hs tube j b c).isClosed).trans incl
  change frontier A = _ ∩ U
  rw [← inter_eq_left.mpr subset, ← frontier_inter_open_inter (s:=A) isOpen_ball, cmp,
    frontier_inter_open_inter isOpen_ball]
  rw [show frontier S = _ from frontier_raised_superlevel F i ν hs tube curv j reach hb hbs hd hc small]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
