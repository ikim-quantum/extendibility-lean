import ExtendibilityPaper.Geometry.TameGrowthAdmissibleBall

/-!
# Whole round balls on a selected inward source sheet

The quantitative inverse chart gives a branch on a physical ball whose
center lies on the inward normal axis. Its entire domain is retained.
The inward depth may be much larger than the outer completion width.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- The extended chart has its literal normal-axis value at every depth
inside the quantitative chart box. -/
theorem offsetCoordinateHomeomorph_axis (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R/32) :
    g.offsetCoordinateHomeomorph hc hR (f.projectedBoundary normal y y,t) =
      f.boundaryMap y + t • normal.map y := by
  rw [g.offsetCoordinateHomeomorph_eq hc hR]
  · simp only [offsetMap, g.basepoint]
  · exact ⟨mem_closedBall_self (by positivity), by
      simpa only [mem_Icc, neg_div] using abs_le.mp ht⟩

/-- The actual inverse-coordinate branch over an inward-centered ball. -/
def inwardBallSection (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (depth radius : ℝ) :
    ball (f.boundaryMap y - depth • normal.map y) radius → N × ℝ :=
  fun z => g.sourcePlacement ((g.offsetCoordinateHomeomorph hc hR).symm z)

/-- Every point on the selected coordinate sheet whose physical point lies
in the ball is retained by the complete branch. -/
theorem sourcePlacement_mem_range_inwardBallSection
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {depth radius : ℝ} {p : normalHyperplane (normal.map y) × ℝ}
    (hp : p ∈ closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32))
    (hball : g.offsetMap p ∈ ball (f.boundaryMap y - depth • normal.map y) radius) :
    g.sourcePlacement p ∈ Set.range (g.inwardBallSection hc hR depth radius) := by
  refine ⟨⟨g.offsetMap p,hball⟩,?_⟩
  change g.sourcePlacement ((g.offsetCoordinateHomeomorph hc hR).symm (g.offsetMap p)) = _
  rw [g.offsetCoordinateHomeomorph_symm_apply hc hR hp]

theorem inwardBallSection_range (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (depth radius : ℝ) :
    Set.range (g.inwardBallSection hc hR depth radius) =
      g.sourcePlacement '' ((g.offsetCoordinateHomeomorph hc hR) ⁻¹'
        ball (f.boundaryMap y - depth • normal.map y) radius) := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(g.offsetCoordinateHomeomorph hc hR).symm z,
      by simpa only [mem_preimage,Homeomorph.apply_symm_apply] using z.property,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    refine ⟨⟨g.offsetCoordinateHomeomorph hc hR v,hv⟩,?_⟩
    simp only [inwardBallSection,Homeomorph.symm_apply_apply]

theorem inwardBallSection_coordinate_bounds (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {depth radius : ℝ} (hdepth : |depth| ≤ R/32)
    (z : ball (f.boundaryMap y - depth • normal.map y) radius) :
    dist ((g.offsetCoordinateHomeomorph hc hR).symm z).1
        (f.projectedBoundary normal y y) < 2*radius ∧
      |((g.offsetCoordinateHomeomorph hc hR).symm z).2| < |depth|+2*radius := by
  have hcenter := g.offsetCoordinateHomeomorph_axis hc hR
    (t := -depth) (by simpa only [abs_neg] using hdepth)
  simp only [neg_smul, ← sub_eq_add_neg] at hcenter
  have hz : z.val ∈ ball
      (g.offsetCoordinateHomeomorph hc hR (f.projectedBoundary normal y y,-depth)) radius := by
    rw [hcenter]
    exact z.property
  simpa only [zero_add] using g.inverse_ball_coordinate_bounds hc hR
    (q := (f.projectedBoundary normal y y,-depth)) (s := 0) (height := |depth|)
    (by simp) (by simp) hz

theorem inwardBallSection_mem_box (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {depth radius : ℝ} (hradius : 0 ≤ radius)
    (hsize : |depth|+2*radius ≤ R/32)
    (z : ball (f.boundaryMap y - depth • normal.map y) radius) :
    (g.offsetCoordinateHomeomorph hc hR).symm z ∈
      closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32) := by
  obtain ⟨hv,ht⟩ := g.inwardBallSection_coordinate_bounds hc hR (by linarith) z
  refine ⟨?_,?_⟩
  · exact hv.le.trans (by linarith [abs_nonneg depth])
  · simpa only [mem_Icc, neg_div] using abs_le.mp (ht.le.trans hsize)

theorem inwardBallSection_rightInverse (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {depth radius : ℝ} (hradius : 0 ≤ radius)
    (hsize : |depth|+2*radius ≤ R/32)
    (z : ball (f.boundaryMap y - depth • normal.map y) radius) :
    f.sourceOffsetMap normal (g.inwardBallSection hc hR depth radius z) = z.val := by
  change g.offsetMap ((g.offsetCoordinateHomeomorph hc hR).symm z) = z.val
  rw [← g.offsetCoordinateHomeomorph_eq hc hR
    (g.inwardBallSection_mem_box hc hR hradius hsize z)]
  exact Homeomorph.apply_symm_apply _ _

theorem inwardBallSection_isOpenEmbedding (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {depth radius : ℝ} (hradius : 0 ≤ radius)
    (hsize : |depth|+2*radius ≤ R/32) :
    IsOpenEmbedding (g.inwardBallSection hc hR depth radius) := by
  have hdepth : |depth| ≤ R/32 := by linarith
  have hcenter := g.offsetCoordinateHomeomorph_axis hc hR
    (t := -depth) (by simpa only [abs_neg] using hdepth)
  simp only [neg_smul, ← sub_eq_add_neg] at hcenter
  have h := g.sourceBallSection_isOpenEmbedding hc hR
    (q := (f.projectedBoundary normal y y,-depth)) (s := 0) (rho := radius)
    (by simp) (by linarith [abs_nonneg depth])
  unfold sourceBallSection at h
  rw [hcenter] at h
  exact h

/-- The full branch has strict inward room in the original source collar,
even when the enclosing ball is much deeper than the added outer collar. -/
theorem inwardBallSection_lower (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {depth radius : ℝ} (hradius : 0 ≤ radius)
    (hsize : |depth|+2*radius ≤ R/32)
    (z : ball (f.boundaryMap y - depth • normal.map y) radius) :
    -(R/4) < (g.inwardBallSection hc hR depth radius z).2 := by
  have ht := (g.inwardBallSection_mem_box hc hR hradius hsize z).2.1
  change -(R/4) < ((g.offsetCoordinateHomeomorph hc hR).symm z).2
  linarith

/-- The explicit round-enclosure budget gives the whole inverse ball a
valid chart, with no assumption of an inverse branch. -/
theorem exists_roundEnclosure_source_branch (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hscale : (3*L+5)*r ≤ R/32) :
    ∃ branch : ball (f.boundaryMap y - ((L+1)*r) • normal.map y) ((L+2)*r) → N × ℝ,
      IsOpenEmbedding branch ∧
      (∀ z, f.sourceOffsetMap normal (branch z) = z.val) ∧
      (∀ z, -(R/4) < (branch z).2) ∧
      (∀ z : ball (f.boundaryMap y - ((L+1)*r) • normal.map y) ((L+2)*r),
        dist ((g.offsetCoordinateHomeomorph hc hR).symm z.val).1
          (f.projectedBoundary normal y y) < 2*((L+2)*r)) := by
  have hradius : 0 ≤ (L+2)*r := by positivity
  have hdepth : 0 ≤ (L+1)*r := by positivity
  have hsize : |(L+1)*r|+2*((L+2)*r) ≤ R/32 := by
    rw [abs_of_nonneg hdepth]
    nlinarith
  refine ⟨g.inwardBallSection hc hR ((L+1)*r) ((L+2)*r),
    g.inwardBallSection_isOpenEmbedding hc hR hradius hsize,
    g.inwardBallSection_rightInverse hc hR hradius hsize,
    g.inwardBallSection_lower hc hR hradius hsize,?_⟩
  intro z
  exact (g.inwardBallSection_coordinate_bounds hc hR (by linarith) z).1

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetCoordinateHomeomorph_axis,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourcePlacement_mem_range_inwardBallSection,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.inwardBallSection_range,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.inwardBallSection_coordinate_bounds,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.inwardBallSection_rightInverse,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.inwardBallSection_isOpenEmbedding,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.inwardBallSection_lower,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.exists_roundEnclosure_source_branch] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
