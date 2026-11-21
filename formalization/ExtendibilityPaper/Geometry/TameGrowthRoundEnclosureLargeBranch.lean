import ExtendibilityPaper.Geometry.TameGrowthRoundEnclosureAdmission

/-!
# A larger actual branch carrying the closed round completion

The same inverse chart is defined on the radius-(L+6)r ball. It contains
the closed radius-(L+3)r round completion and lies below outward height
6r. On the radius-(L+2)r inner witness its height remains strictly below
2r, by the already proved small-domain estimate for the identical inverse.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.TameGrowth

theorem causalRound_scale_large_box {D H r R : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) :
    (3*causalRoundFactor D H+13)*r ≤ R/32 := by
  have hL : 4 ≤ causalRoundFactor D H := by
    unfold causalRoundFactor
    nlinarith [sq_nonneg D,sq_nonneg H]
  have hb : 32*(3*causalRoundFactor D H+13) ≤ causalRoundCurvatureFactor D H := by
    unfold causalRoundCurvatureFactor
    nlinarith [sq_nonneg (causalRoundFactor D H)]
  have h := (mul_le_mul_of_nonneg_right hb hr.le).trans hscale
  nlinarith

theorem causalRound_scale_large_height_error {D H r R : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) :
    4*(2*((causalRoundFactor D H+6)*r))^2/R ≤ r/2 := by
  have hR := causalRound_scale_pos hr hscale
  have hL : 4 ≤ causalRoundFactor D H := by
    unfold causalRoundFactor
    nlinarith [sq_nonneg D,sq_nonneg H]
  have hb : 32*(causalRoundFactor D H+6)^2 ≤ causalRoundCurvatureFactor D H := by
    unfold causalRoundCurvatureFactor
    nlinarith [sq_nonneg (causalRoundFactor D H)]
  have h := mul_le_mul_of_nonneg_right hscale hr.le
  have h' := mul_le_mul_of_nonneg_right hb (sq_nonneg r)
  rw [div_le_iff₀ hR]
  nlinarith

section Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The larger ball extends only five reference radii above the central
tangent hyperplane. -/
theorem large_round_ball_height_lt (base normal : E) (hn : ‖normal‖ = 1)
    {D H r : ℝ} {z : E}
    (hz : z ∈ ball (causalRoundCenter base normal D H r)
      ((causalRoundFactor D H+6)*r)) :
    inner ℝ normal (z-base) < 5*r := by
  let L := causalRoundFactor D H
  let center := causalRoundCenter base normal D H r
  have hi : inner ℝ normal (z-center) < (L+6)*r := by
    have hb := real_inner_le_norm normal (z-center)
    rw [hn,one_mul] at hb
    exact hb.trans_lt (by simpa only [mem_ball,dist_eq_norm,center,L] using hz)
  have he : inner ℝ normal (z-base) = inner ℝ normal (z-center)-(L+1)*r := by
    have hv : z-base = (z-center)-((L+1)*r) • normal := by
      dsimp [center,causalRoundCenter,L]
      module
    rw [hv,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
  rw [he]
  linarith

end Euclidean
end ExtendibilityPaper.Geometry.TameGrowth

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open TameGrowth WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- Enlarging the ball retains the identical inverse formula and every
point of its original source range. -/
theorem inwardBallSection_range_mono (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (depth : ℝ)
    {radius radius' : ℝ} (h : radius ≤ radius') :
    Set.range (g.inwardBallSection hc hR depth radius) ⊆
      Set.range (g.inwardBallSection hc hR depth radius') := by
  rintro p ⟨z,rfl⟩
  exact ⟨⟨z.val,ball_subset_ball h z.property⟩,rfl⟩

/-- The same inverse source branch extends to the larger physical ball
without leaving the inward collar or the outward height-six strip. -/
theorem large_roundEnclosure_source_strip (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {D H r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R)
    (z : ball (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
      ((causalRoundFactor D H+6)*r)) :
    (g.inwardBallSection hc hR ((causalRoundFactor D H+1)*r)
      ((causalRoundFactor D H+6)*r) z).2 ∈ Ioo (-(R/4)) (6*r) := by
  let L := causalRoundFactor D H
  have hL : 0 < L := causalRoundFactor_pos D H
  have hradius : 0 ≤ (L+6)*r := by positivity
  have hdepth : 0 ≤ (L+1)*r := by positivity
  have hbox := causalRound_scale_large_box hr hscale
  have hsize : |(L+1)*r|+2*((L+6)*r) ≤ R/32 := by
    rw [abs_of_nonneg hdepth]
    change (3*L+13)*r ≤ R/32 at hbox
    nlinarith
  have hp := g.inwardBallSection_mem_box hc hR hradius hsize z
  have hv := (g.inwardBallSection_coordinate_bounds hc hR (by linarith) z).1
  have hsR : 2*((L+6)*r) < R/8 := by
    change (3*L+13)*r ≤ R/32 at hbox
    nlinarith [mul_pos hL hr]
  have hgraph := g.graphHeight_quadratic_le hc hR (by positivity) hsR hv.le
  have hgraph' := hgraph.trans (causalRound_scale_large_height_error hr hscale)
  have hright : g.offsetMap ((g.offsetCoordinateHomeomorph hc hR).symm z) = z.val :=
    g.inwardBallSection_rightInverse hc hR hradius hsize z
  have hphysical := large_round_ball_height_lt (f.boundaryMap y) (normal.map y)
    (normal.norm_one y) z.property
  rw [← hright] at hphysical
  have hheight := g.offset_height_lt_of_graphHeight_bound hc hR hp.1
    (by linarith : 0 < 5*r+r/2) hphysical hgraph'
  refine ⟨g.inwardBallSection_lower hc hR hradius hsize z,?_⟩
  change ((g.offsetCoordinateHomeomorph hc hR).symm z).2 < 6*r
  linarith

/-- A single larger branch carries the whole closed round completion.
Only its inner open witness is required to lie in the strict height-two
source witness; the full branch still fits the same width-eight completion. -/
theorem exists_large_roundEnclosure_branch [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (u : f.InnerNormalCollar normal R)
    (hR : 0 < R) {D H r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) :
    ∃ B : ball (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
        ((causalRoundFactor D H+6)*r) → Completion f.boundary (8*r),
      IsOpenEmbedding B ∧
      (∀ z, extendedMap f normal (8*r) (B z) = z.val) ∧
      Set.range B ⊆ witnessRegion f.boundary (8*r) (6*r) ∧
      (∀ z, z.val ∈ ball (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
        ((causalRoundFactor D H+2)*r) → B z ∈ witnessRegion f.boundary (8*r) (2*r)) ∧
      (closedBall (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
        ((causalRoundFactor D H+3)*r) ⊆
          ball (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
            ((causalRoundFactor D H+6)*r)) ∧
      (∀ (b₀ : ℝ) (A : Set (N × ℝ)),
        A ⊆ Set.range (g.inwardBallSection hc hR ((causalRoundFactor D H+1)*r)
          ((causalRoundFactor D H+6)*r)) →
        outwardPlacement u (8*r) b₀ '' (bandProjection (8*r) b₀ ⁻¹' A) ⊆ Set.range B) := by
  let L := causalRoundFactor D H
  let V := ball (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r) ((L+6)*r)
  let branch : V → N × ℝ := g.inwardBallSection hc hR ((L+1)*r) ((L+6)*r)
  have hL : 0 < L := causalRoundFactor_pos D H
  have hradius : 0 ≤ (L+6)*r := by positivity
  have hdepth : 0 ≤ (L+1)*r := by positivity
  have hbox := causalRound_scale_large_box hr hscale
  have hsize : |(L+1)*r|+2*((L+6)*r) ≤ R/32 := by
    rw [abs_of_nonneg hdepth]
    change (3*L+13)*r ≤ R/32 at hbox
    nlinarith
  have hstrip (z : V) : (branch z).2 ∈ Ioo (-(R/4)) (6*r) := by
    have h := g.large_roundEnclosure_source_strip hc hR hr hscale z
    exact ⟨h.1,by linarith [h.2]⟩
  have hwa : 6*r ≤ 8*r := by linarith
  let B := completeStrictSourceBranch u (8*r) (R/4) hwa branch hstrip
  refine ⟨B,
    completeStrictSourceBranch_isOpenEmbedding u (8*r) (R/4) (by positivity) (by linarith)
      (by positivity) hwa branch hstrip (g.inwardBallSection_isOpenEmbedding hc hR hradius hsize),
    completeStrictSourceBranch_rightInverse u (8*r) (R/4) (by positivity) (by linarith)
      hwa branch hstrip (g.inwardBallSection_rightInverse hc hR hradius hsize),
    completeStrictSourceBranch_range_subset_witnessRegion u (8*r) (R/4) (by positivity)
      hwa branch hstrip,?_,?_,?_⟩
  · intro z hz
    have hinner := g.roundEnclosure_source_strip hc hR hr hscale ⟨z.val,hz⟩
    have hupper : (branch z).2 < 2*r := hinner.2
    change -(2*r) < min (-(branch z).2) 0
    exact lt_min (by linarith) (by linarith)
  · exact closedBall_subset_ball (by nlinarith)
  · intro b₀ A hA
    exact completeStrictSourceBranch_contains_transfer_any_depth u (8*r) b₀ (R/4)
      hwa branch hstrip hA

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameGrowth.causalRound_scale_large_box,
      ``ExtendibilityPaper.Geometry.TameGrowth.causalRound_scale_large_height_error,
      ``ExtendibilityPaper.Geometry.TameGrowth.large_round_ball_height_lt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.inwardBallSection_range_mono,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.large_roundEnclosure_source_strip,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.exists_large_roundEnclosure_branch] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
