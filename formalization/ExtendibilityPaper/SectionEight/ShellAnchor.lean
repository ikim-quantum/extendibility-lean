import ExtendibilityPaper.SectionEight.SeamDifferential
import ExtendibilityPaper.SectionEight.SeamBallMetric
import ExtendibilityPaper.Geometry.TameGrowthQueryBallBranch

/-! Full reference balls for the one-sided collar reconstruction. The normal
height changes by at most the physical radius on the selected source sheet.
An anchor at height s in [0,r] therefore gives a ball inside (−r,2r). -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ImmersedConstraints Set Metric Topology Filter
open scoped Manifold ContDiff Topology
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N]
  [CompactSpace N] [T2Space N] {f : ImmersedRegion d M N} {n : f.UnitNormal} {R r : ℝ}

theorem normal_branch_height (hc : f.CurvatureBound n R) (hR : 0 < R)
    {v : Ambient d} {ρ : ℝ} (B : ball v ρ → N × ℝ) (hB : Continuous B)
    (right : ∀ z, f.sourceOffsetMap n (B z) = z.val) (depth : ∀ z, |(B z).2| < R)
    (z w : ball v ρ) : |(B w).2-(B z).2| ≤ dist z.val w.val := by
  apply ball_height_bound (fun x => (B x).2) _ z w
  intro x
  obtain ⟨h,dh,hh⟩ := sheet_height_local hc hR (B x).1 (B x).2 (depth x)
  refine ⟨h,innerSL ℝ (n.map (B x).1),?_,?_,?_⟩
  · change HasFDerivAt h _ (f.sourceOffsetMap n (B x)) at dh
    rwa [right] at dh
  · rw [innerSL_apply_norm,n.norm_one]
  · filter_upwards [hB.continuousAt (x := x) hh] with y hy
    exact hy.symm.trans (congrArg h (right y))

/-- The concrete macro chart with its anchor at height s has the full
required reference radius and strict clearance on both sides. -/
theorem query_in_three_shells {y : N} (g : f.LocalBoundaryGraph n y (R/8))
    (hc : f.CurvatureBound n R) {t : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R)
    (ht : t ∈ Icc 0 r) (z : ball (f.sourceOffsetMap n (y,t)) (2*(r/2))) :
    (g.queryBallSection hc (by linarith) t (r/2) z).2 ∈ Ioo (-r) (2*r) := by
  have hR : 0 < R := by linarith
  let B := g.queryBallSection hc hR t (r/2)
  have hr' : 0 < r/2 := by linarith
  have scale : 256*(r/2) ≤ R := by linarith
  have anchor : t ∈ Icc (-5*(r/2)/2) (7*(r/2)/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let c : ball (f.sourceOffsetMap n (y,t)) (2*(r/2)) := ⟨_,mem_ball_self (by linarith)⟩
  have h := normal_branch_height hc hR B (g.queryBallSection_isOpenEmbedding hc hR hr' scale anchor).continuous
    (g.queryBallSection_rightInverse hc hR hr' scale anchor)
    (fun q => (g.queryBallSection_height_bound hc hR hr' scale anchor q).trans_le (by linarith)) c z
  have hc' : B c = (y,t) := g.queryBallSection_center hc hR hr' (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  rw [hc',dist_comm] at h
  have hz : dist z.val c.val < 2*(r/2) := z.property
  obtain ⟨lo,hi⟩ := abs_le.mp h
  change -r < (B z).2 ∧ (B z).2 < 2*r
  constructor <;> linarith [ht.1,ht.2]

end ExtendibilityPaper.SectionEight
