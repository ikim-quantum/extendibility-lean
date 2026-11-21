import ExtendibilityPaper.Geometry.TameGrowthRoundEnclosureBranch
import ExtendibilityPaper.Geometry.TameGrowthRoundEnclosureCompletion

/-!
# Actual query-ball branches centered at a source anchor

The inverse normal chart is centered at the physical image of the selected
source point. Its complete radius-two-reference-ball domain stays on that
source sheet. Explicit coordinate estimates put the whole branch inside the
width-eight working collar and retain the source anchor exactly.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph
open WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- Literal selected inverse chart on the physical ball around a source anchor. -/
def queryBallSection (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (t₀ r : ℝ) :
    ball (f.sourceOffsetMap normal (y,t₀)) (2*r) → N × ℝ :=
  fun z => g.sourcePlacement ((g.offsetCoordinateHomeomorph hc hR).symm z)

/-- The physical center is the actual normal-chart value of the source anchor. -/
theorem queryBallSection_center_chart (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) {t₀ : ℝ} (ht : |t₀| ≤ R/32) :
    g.offsetCoordinateHomeomorph hc hR (f.projectedBoundary normal y y,t₀) =
      f.sourceOffsetMap normal (y,t₀) :=
  g.offsetCoordinateHomeomorph_axis hc hR ht

/-- Both coordinate displacements from the source anchor are less than
four reference radii, by the actual inverse-Lipschitz bound. -/
theorem queryBallSection_coordinate_bounds (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) {t₀ r : ℝ} (ht : |t₀| ≤ R/32)
    (z : ball (f.sourceOffsetMap normal (y,t₀)) (2*r)) :
    dist ((g.offsetCoordinateHomeomorph hc hR).symm z).1
        (f.projectedBoundary normal y y) < 4*r ∧
      |((g.offsetCoordinateHomeomorph hc hR).symm z).2-t₀| < 4*r := by
  let e := g.offsetCoordinateHomeomorph hc hR
  let q := (f.projectedBoundary normal y y,t₀)
  have heq : e q = f.sourceOffsetMap normal (y,t₀) := g.queryBallSection_center_chart hc hR ht
  have h := (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR).dist_le_mul z (e q)
  change dist (e.symm z) (e.symm (e q)) ≤ (2 : ℝ)*dist z.val (e q) at h
  rw [e.symm_apply_apply,heq] at h
  have hd : dist (e.symm z) q < 4*r := by
    have hz : dist z.val (f.sourceOffsetMap normal (y,t₀)) < 2*r := z.property
    linarith
  rw [Prod.dist_eq,max_lt_iff] at hd
  exact ⟨hd.1,hd.2⟩

/-- The source value keeps the inverse normal coordinate literally. -/
@[simp] theorem queryBallSection_height (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (t₀ r : ℝ)
    (z : ball (f.sourceOffsetMap normal (y,t₀)) (2*r)) :
    (g.queryBallSection hc hR t₀ r z).2 = ((g.offsetCoordinateHomeomorph hc hR).symm z).2 := rfl

/-- The macro anchor strip and scale imply the required chart-depth budget. -/
theorem queryBallSection_anchor_budget {t₀ r : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R)
    (ht : t₀ ∈ Icc (-5*r/2) (7*r/2)) :
    |t₀| ≤ 7*r/2 ∧ |t₀|+4*r ≤ R/32 := by
  have habs : |t₀| ≤ 7*r/2 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
  exact ⟨habs,by linarith⟩

/-- The complete inverse ball stays in the box where the chart is the
original source normal-offset map. -/
theorem queryBallSection_mem_box (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) {t₀ r : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) (ht : t₀ ∈ Icc (-5*r/2) (7*r/2))
    (z : ball (f.sourceOffsetMap normal (y,t₀)) (2*r)) :
    (g.offsetCoordinateHomeomorph hc hR).symm z ∈
      closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32) := by
  have hbudget := queryBallSection_anchor_budget hr hscale ht
  have hcenter := g.queryBallSection_center_chart hc hR (by linarith : |t₀| ≤ R/32)
  have hz : z.val ∈ ball
      (g.offsetCoordinateHomeomorph hc hR (f.projectedBoundary normal y y,t₀)) (2*r) := by
    rw [hcenter]
    exact z.property
  exact g.inverse_ball_mem_box hc hR (q := (f.projectedBoundary normal y y,t₀))
    (s := 0) (height := |t₀|) (by simp) le_rfl (by linarith) (by linarith) hz

/-- The whole branch lies strictly in the working signed strip. -/
theorem queryBallSection_height_bound (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) {t₀ r : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) (ht : t₀ ∈ Icc (-5*r/2) (7*r/2))
    (z : ball (f.sourceOffsetMap normal (y,t₀)) (2*r)) :
    |(g.queryBallSection hc hR t₀ r z).2| < 15*r/2 := by
  have hbudget := queryBallSection_anchor_budget hr hscale ht
  have hdiff := (g.queryBallSection_coordinate_bounds hc hR (by linarith : |t₀| ≤ R/32) z).2
  rw [queryBallSection_height]
  have hd := abs_lt.mp hdiff
  have ht' := abs_le.mp hbudget.1
  apply abs_lt.mpr
  constructor <;> linarith [hd.1,hd.2,ht'.1,ht'.2]

theorem queryBallSection_mem_working_strip (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) {t₀ r : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) (ht : t₀ ∈ Icc (-5*r/2) (7*r/2))
    (z : ball (f.sourceOffsetMap normal (y,t₀)) (2*r)) :
    (g.queryBallSection hc hR t₀ r z).2 ∈ Ioo (-(8*r)) (8*r) := by
  have h := abs_lt.mp (g.queryBallSection_height_bound hc hR hr hscale ht z)
  constructor <;> linarith [h.1,h.2]

/-- Every physical point of the query ball has its actual source preimage. -/
theorem queryBallSection_rightInverse (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) {t₀ r : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) (ht : t₀ ∈ Icc (-5*r/2) (7*r/2))
    (z : ball (f.sourceOffsetMap normal (y,t₀)) (2*r)) :
    f.sourceOffsetMap normal (g.queryBallSection hc hR t₀ r z) = z.val := by
  change g.offsetMap ((g.offsetCoordinateHomeomorph hc hR).symm z) = z.val
  rw [← g.offsetCoordinateHomeomorph_eq hc hR (g.queryBallSection_mem_box hc hR hr hscale ht z)]
  exact Homeomorph.apply_symm_apply _ _

/-- The selected source branch is open embedded on the entire query ball. -/
theorem queryBallSection_isOpenEmbedding (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) {t₀ r : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) (ht : t₀ ∈ Icc (-5*r/2) (7*r/2)) :
    IsOpenEmbedding (g.queryBallSection hc hR t₀ r) := by
  have hbudget := queryBallSection_anchor_budget hr hscale ht
  have hcenter := g.queryBallSection_center_chart hc hR (by linarith : |t₀| ≤ R/32)
  have h := g.sourceBallSection_isOpenEmbedding hc hR
    (q := (f.projectedBoundary normal y y,t₀)) (s := 0) (rho := 2*r) (by simp) (by linarith)
  unfold sourceBallSection at h
  rw [hcenter] at h
  exact h

/-- The actual anchor is recovered with both its boundary point and depth. -/
theorem queryBallSection_center (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) {t₀ r : ℝ}
    (hr : 0 < r) (ht : |t₀| ≤ R/32) :
    g.queryBallSection hc hR t₀ r ⟨f.sourceOffsetMap normal (y,t₀),mem_ball_self (by positivity)⟩ =
      (y,t₀) := by
  change g.sourcePlacement ((g.offsetCoordinateHomeomorph hc hR).symm
    (f.sourceOffsetMap normal (y,t₀))) = _
  rw [← g.queryBallSection_center_chart hc hR ht,Homeomorph.symm_apply_apply]
  exact Prod.ext g.basepoint rfl

/-- Exact range description retains every selected coordinate point over
the entire ball; it never identifies different immersed source sheets. -/
theorem queryBallSection_range (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (t₀ r : ℝ) :
    Set.range (g.queryBallSection hc hR t₀ r) =
      g.sourcePlacement '' ((g.offsetCoordinateHomeomorph hc hR) ⁻¹'
        ball (f.sourceOffsetMap normal (y,t₀)) (2*r)) := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(g.offsetCoordinateHomeomorph hc hR).symm z,
      by simpa only [mem_preimage,Homeomorph.apply_symm_apply] using z.property,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    refine ⟨⟨g.offsetCoordinateHomeomorph hc hR v,hv⟩,?_⟩
    simp only [queryBallSection,Homeomorph.symm_apply_apply]

/-- Every controlled source-coordinate point physically in the ball is
contained in the complete selected branch. -/
theorem sourcePlacement_mem_range_queryBallSection
    (g : f.LocalBoundaryGraph normal y (R/8)) (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {t₀ r : ℝ} {p : normalHyperplane (normal.map y) × ℝ}
    (hp : p ∈ closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32))
    (hball : g.offsetMap p ∈ ball (f.sourceOffsetMap normal (y,t₀)) (2*r)) :
    g.sourcePlacement p ∈ Set.range (g.queryBallSection hc hR t₀ r) := by
  refine ⟨⟨g.offsetMap p,hball⟩,?_⟩
  change g.sourcePlacement ((g.offsetCoordinateHomeomorph hc hR).symm (g.offsetMap p)) = _
  rw [g.offsetCoordinateHomeomorph_symm_apply hc hR hp]

/-- The constructive query branch in the actual width-eight completion. -/
def completedQueryBallSection (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (u : f.InnerNormalCollar normal R)
    {t₀ r : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R) (ht : t₀ ∈ Icc (-5*r/2) (7*r/2)) :
    ball (f.sourceOffsetMap normal (y,t₀)) (2*r) → Completion f.boundary (8*r) :=
  completeStrictSourceBranch u (8*r) (8*r) le_rfl (g.queryBallSection hc hR t₀ r)
    (g.queryBallSection_mem_working_strip hc hR hr hscale ht)

theorem completedQueryBallSection_rightInverse (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (u : f.InnerNormalCollar normal R)
    {t₀ r : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R) (ht : t₀ ∈ Icc (-5*r/2) (7*r/2))
    (z : ball (f.sourceOffsetMap normal (y,t₀)) (2*r)) :
    extendedMap f normal (8*r) (g.completedQueryBallSection hc hR u hr hscale ht z) = z.val :=
  completeStrictSourceBranch_rightInverse u (8*r) (8*r) (by positivity) (by linarith) le_rfl
    (g.queryBallSection hc hR t₀ r) _ (g.queryBallSection_rightInverse hc hR hr hscale ht) z

theorem completedQueryBallSection_isOpenEmbedding [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (u : f.InnerNormalCollar normal R)
    {t₀ r : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R) (ht : t₀ ∈ Icc (-5*r/2) (7*r/2)) :
    IsOpenEmbedding (g.completedQueryBallSection hc hR u hr hscale ht) :=
  completeStrictSourceBranch_isOpenEmbedding u (8*r) (8*r) (by positivity) (by linarith)
    (by positivity) le_rfl (g.queryBallSection hc hR t₀ r) _
    (g.queryBallSection_isOpenEmbedding hc hR hr hscale ht)

/-- The completed branch contains the literal completed source anchor. -/
theorem completedQueryBallSection_center (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (u : f.InnerNormalCollar normal R)
    {t₀ r : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R) (ht : t₀ ∈ Icc (-5*r/2) (7*r/2))
    (hband : t₀ ∈ Icc (-(8*r)) (8*r)) :
    g.completedQueryBallSection hc hR u hr hscale ht
      ⟨f.sourceOffsetMap normal (y,t₀),mem_ball_self (by positivity)⟩ =
      outwardPlacement u (8*r) (8*r) (y,⟨t₀,hband⟩) := by
  have hbudget := queryBallSection_anchor_budget hr hscale ht
  apply outwardPlacement_eq_of_projection_eq u (8*r) (8*r) (8*r)
  exact g.queryBallSection_center hc hR hr (by linarith)

/-- The full completed range is exactly the band placement of the full
selected source range. -/
theorem completedQueryBallSection_range (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (u : f.InnerNormalCollar normal R)
    {t₀ r : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R) (ht : t₀ ∈ Icc (-5*r/2) (7*r/2)) :
    Set.range (g.completedQueryBallSection hc hR u hr hscale ht) =
      outwardPlacement u (8*r) (8*r) '' (bandProjection (8*r) (8*r) ⁻¹'
        (g.sourcePlacement '' ((g.offsetCoordinateHomeomorph hc hR) ⁻¹'
          ball (f.sourceOffsetMap normal (y,t₀)) (2*r)))) := by
  rw [← g.queryBallSection_range hc hR t₀ r]
  exact completeStrictSourceBranch_range u (8*r) (8*r) le_rfl (g.queryBallSection hc hR t₀ r) _

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.queryBallSection_coordinate_bounds,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.queryBallSection_mem_box,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.queryBallSection_height_bound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.queryBallSection_rightInverse,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.queryBallSection_isOpenEmbedding,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.completedQueryBallSection_rightInverse,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.completedQueryBallSection_isOpenEmbedding,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.completedQueryBallSection_center,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.completedQueryBallSection_range] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
