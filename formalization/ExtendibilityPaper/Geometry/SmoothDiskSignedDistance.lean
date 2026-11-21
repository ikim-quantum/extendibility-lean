import ExtendibilityPaper.Geometry.SmoothDiskNormalSides
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistanceRegularity
import ExtendibilityPaper.Geometry.ThickeningFrontier

/-!
# Outward signed distance and the actual filled-disk neighborhoods

The outward normal is constructed from the raw disk. Its signed height is
smooth throughout the full boundary tube, identifies the inside and outside,
and has positive part equal to the actual distance to the filled disk.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

/-- Actual outward signed boundary distance, totalized by zero off the tube. -/
def outwardSignedDistance : Ambient d → ℝ :=
  F.signedNormalHeight (F.outwardNormal normal hR hTube)
    (F.outwardNormal_normalTube_injOn normal hR hTube)

@[simp] theorem outwardSignedDistance_normalRay (x : RoundBall.Boundary d)
    (t : ℝ) (ht : |t| < R) :
    F.outwardSignedDistance normal hR hTube
      (F.normalRay (F.outwardNormal normal hR hTube) x t) = t :=
  F.signedNormalHeight_normalTube _ _ x t ht

theorem contDiffOn_outwardSignedDistance
    (hc : F.toImmersedRegion.CurvatureBound normal R) :
    ContDiffOn ℝ ∞ (F.outwardSignedDistance normal hR hTube)
      (thickening R (range F.boundaryMap)) :=
  F.contDiffOn_signedNormalHeight _ _
    (F.outwardNormal_curvatureBound normal hR hTube hc)

theorem abs_outwardSignedDistance {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    |F.outwardSignedDistance normal hR hTube z| = infDist z (frontier F.image) := by
  rw [← F.boundaryMap_range_eq_frontier]
  exact F.abs_signedNormalHeight _ _ hz

theorem mem_image_iff_outwardSignedDistance_nonpos {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    z ∈ F.image ↔ F.outwardSignedDistance normal hR hTube z ≤ 0 := by
  let n := F.outwardNormal normal hR hTube
  let hn := F.outwardNormal_normalTube_injOn normal hR hTube
  let p := F.toImmersedRegion.normalTubeCoordinates n hn ⟨z,hz⟩
  have hpz : F.normalRay n p.val.1 p.val.2 = z :=
    F.toImmersedRegion.normalTubeCoordinates_right n hn ⟨z,hz⟩
  rw [← hpz,F.outwardSignedDistance_normalRay normal hR hTube _ _
    (abs_lt.mpr p.property.2)]
  exact F.outwardNormal_mem_image_iff normal hR hTube p.val.1 (abs_lt.mpr p.property.2)

theorem mem_interior_iff_outwardSignedDistance_neg {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    z ∈ interior F.image ↔ F.outwardSignedDistance normal hR hTube z < 0 := by
  let n := F.outwardNormal normal hR hTube
  let hn := F.outwardNormal_normalTube_injOn normal hR hTube
  let p := F.toImmersedRegion.normalTubeCoordinates n hn ⟨z,hz⟩
  have hpz : F.normalRay n p.val.1 p.val.2 = z :=
    F.toImmersedRegion.normalTubeCoordinates_right n hn ⟨z,hz⟩
  rw [← hpz,F.outwardSignedDistance_normalRay normal hR hTube _ _
    (abs_lt.mpr p.property.2)]
  exact F.outwardNormal_mem_interior_iff normal hR hTube p.val.1 (abs_lt.mpr p.property.2)

theorem notMem_image_iff_outwardSignedDistance_pos {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    z ∉ F.image ↔ 0 < F.outwardSignedDistance normal hR hTube z := by
  rw [F.mem_image_iff_outwardSignedDistance_nonpos normal hR hTube hz,not_le]

/-- The positive part of the true signed boundary distance is exactly
distance to the entire filled disk, including its interior. -/
theorem infDist_image_eq_max_outwardSignedDistance {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    infDist z F.image = max 0 (F.outwardSignedDistance normal hR hTube z) := by
  by_cases hi : z ∈ F.image
  · rw [infDist_zero_of_mem hi,max_eq_left
      ((F.mem_image_iff_outwardSignedDistance_nonpos normal hR hTube hz).mp hi)]
  · have hpos := (F.notMem_image_iff_outwardSignedDistance_pos normal hR hTube hz).mp hi
    rw [max_eq_right hpos.le,← abs_of_pos hpos,F.abs_outwardSignedDistance normal hR hTube hz]
    exact (infDist_frontier_eq_of_not_mem_interior F.isCompact_image
      (fun h => hi (interior_subset h))).symm

theorem infDist_image_normalRay (x : RoundBall.Boundary d) (t : ℝ) (ht : |t| < R) :
    infDist (F.normalRay (F.outwardNormal normal hR hTube) x t) F.image = max 0 t := by
  have hz : F.normalRay (F.outwardNormal normal hR hTube) x t ∈
      thickening R (range F.boundaryMap) :=
    mem_thickening_iff.mpr ⟨F.boundaryMap x,⟨x,rfl⟩,
      (F.toImmersedRegion.normalTube_dist _ x t).trans_lt ht⟩
  rw [F.infDist_image_eq_max_outwardSignedDistance normal hR hTube hz,
    F.outwardSignedDistance_normalRay normal hR hTube x t ht]

/-- The open outer neighborhood is the original disk together with its
literal nonnegative outward normal band. -/
theorem thickening_image_eq_union_outward_band {a : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    thickening a F.image = F.image ∪
      WorkingCollar.normalTube F.toImmersedRegion (F.outwardNormal normal hR hTube) ''
        (univ ×ˢ Ico 0 a) := by
  ext z
  constructor
  · intro hz
    by_cases hi : z ∈ F.image
    · exact Or.inl hi
    have hzB : z ∈ thickening a (range F.boundaryMap) := by
      rw [thickening_eq_interior_union_frontier F.isCompact_image ha] at hz
      rcases hz with hin | hout
      · exact (hi (interior_subset hin)).elim
      · simpa only [F.boundaryMap_range_eq_frontier] using hout
    have hzR := thickening_mono haR _ hzB
    let n := F.outwardNormal normal hR hTube
    let hn := F.outwardNormal_normalTube_injOn normal hR hTube
    let p := F.toImmersedRegion.normalTubeCoordinates n hn ⟨z,hzR⟩
    have hpz : F.normalRay n p.val.1 p.val.2 = z :=
      F.toImmersedRegion.normalTubeCoordinates_right n hn ⟨z,hzR⟩
    have hnonneg : 0 ≤ p.val.2 := by
      have hpos := (F.notMem_image_iff_outwardSignedDistance_pos normal hR hTube hzR).mp hi
      rw [← hpz,F.outwardSignedDistance_normalRay normal hR hTube _ _
        (abs_lt.mpr p.property.2)] at hpos
      exact hpos.le
    have hlt : p.val.2 < a := by
      obtain ⟨y,hy,hyd⟩ := mem_thickening_iff.mp hzB
      have hdist := (infDist_le_dist_of_mem hy).trans_lt hyd
      have hh : infDist (F.normalRay n p.val.1 p.val.2) (range F.boundaryMap) = |p.val.2| :=
        F.toImmersedRegion.normalTube_infDist n hn p.val.1 p.val.2
          (abs_lt.mpr p.property.2)
      rw [← hpz,hh,abs_of_nonneg hnonneg] at hdist
      exact hdist
    exact Or.inr ⟨p.val,⟨mem_univ _,hnonneg,hlt⟩,hpz⟩
  · rintro (hz | ⟨⟨x,t⟩,⟨_,ht⟩,rfl⟩)
    · exact self_subset_thickening ha _ hz
    · apply mem_thickening_iff.mpr
      refine ⟨F.boundaryMap x,F.boundary_subset_image ⟨x,rfl⟩,?_⟩
      exact (F.toImmersedRegion.normalTube_dist _ x t).trans_lt
        (by simpa only [abs_of_nonneg ht.1] using ht.2)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardSignedDistance,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardSignedDistance_normalRay,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_outwardSignedDistance,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.abs_outwardSignedDistance,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.mem_image_iff_outwardSignedDistance_nonpos,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.mem_interior_iff_outwardSignedDistance_neg,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.notMem_image_iff_outwardSignedDistance_pos,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.infDist_image_eq_max_outwardSignedDistance,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.infDist_image_normalRay,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.thickening_image_eq_union_outward_band] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
