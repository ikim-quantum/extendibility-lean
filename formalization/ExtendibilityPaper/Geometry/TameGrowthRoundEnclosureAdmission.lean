import ExtendibilityPaper.Geometry.TameGrowthRoundEnclosureBranch
import ExtendibilityPaper.Geometry.TameGrowthRoundEnclosureHeight
import ExtendibilityPaper.Geometry.TameGrowthRoundEnclosureCompletion
import ExtendibilityPaper.Geometry.TameGrowthCausalEnclosureRound
import ExtendibilityPaper.Geometry.TameGrowthCausalEnclosureQuadratic

/-!
# The entire round enclosure is admitted in the original strict witness

The branch is constructed using the genuine local inverse. Curvature gives
a quadratic graph-height bound on its full domain, placing every point
strictly below outward height `2*r`. Its inward part lies in the original
collar, while only the original width-eight outer completion is used.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open TameGrowth WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- The source branch over the complete enlarged round ball stays in the
strict witness strip. Its bounds follow from curvature, rather than from
an assumed witness-admission property. -/
theorem roundEnclosure_source_strip (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {D H r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R)
    (z : ball (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
      ((causalRoundFactor D H+2)*r)) :
    (g.inwardBallSection hc hR ((causalRoundFactor D H+1)*r)
      ((causalRoundFactor D H+2)*r) z).2 ∈ Ioo (-(R/4)) (2*r) := by
  let L := causalRoundFactor D H
  have hL : 0 < L := causalRoundFactor_pos D H
  have hradius : 0 ≤ (L+2)*r := by positivity
  have hdepth : 0 ≤ (L+1)*r := by positivity
  have hbox := causalRound_scale_box hr hscale
  have hsize : |(L+1)*r|+2*((L+2)*r) ≤ R/32 := by
    rw [abs_of_nonneg hdepth]
    change (3*L+5)*r ≤ R/32 at hbox
    nlinarith
  have hp := g.inwardBallSection_mem_box hc hR hradius hsize z
  have hv := (g.inwardBallSection_coordinate_bounds hc hR (by linarith) z).1
  have hsR : 2*((L+2)*r) < R/8 := by
    change (3*L+5)*r ≤ R/32 at hbox
    nlinarith [mul_pos hL hr]
  have hgraph := g.graphHeight_quadratic_le hc hR (by positivity) hsR hv.le
  have herr : 4*(2*((L+2)*r))^2/R ≤ r/2 := by
    simpa only [mul_assoc] using causalRound_scale_enlarged_height_error hr hscale
  have hgraph' := hgraph.trans herr
  have hright : g.offsetMap ((g.offsetCoordinateHomeomorph hc hR).symm z) = z.val :=
    g.inwardBallSection_rightInverse hc hR hradius hsize z
  have hphysical := enlarged_round_ball_height_lt (f.boundaryMap y) (normal.map y)
    (normal.norm_one y) z.property
  rw [← hright,g.offsetMap_normalHeight_eq] at hphysical
  exact ⟨g.inwardBallSection_lower hc hR hradius hsize z,
    source_height_lt_two_mul_of_physical_height_lt hr hgraph'
      (g.normal_component_lower_bound hc hR hp.1) hphysical⟩

/-- The full enlarged round ball has an actual open embedded physical
section in the original working completion, wholly inside the strict
two-reference-radius witness. -/
theorem exists_admitted_roundEnclosure_branch [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (u : f.InnerNormalCollar normal R)
    (hR : 0 < R) {D H r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R) :
    ∃ B : ball (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
        ((causalRoundFactor D H+2)*r) → Completion f.boundary (8*r),
      IsOpenEmbedding B ∧
      (∀ z, extendedMap f normal (8*r) (B z) = z.val) ∧
      Set.range B ⊆ witnessRegion f.boundary (8*r) (2*r) ∧
      (∀ (b₀ : ℝ) (A : Set (N × ℝ)),
        A ⊆ Set.range (g.inwardBallSection hc hR ((causalRoundFactor D H+1)*r)
          ((causalRoundFactor D H+2)*r)) →
        outwardPlacement u (8*r) b₀ '' (bandProjection (8*r) b₀ ⁻¹' A) ⊆ Set.range B) := by
  let L := causalRoundFactor D H
  have hL : 0 < L := causalRoundFactor_pos D H
  have hradius : 0 ≤ (L+2)*r := by positivity
  have hdepth : 0 ≤ (L+1)*r := by positivity
  have hbox := causalRound_scale_box hr hscale
  have hsize : |(L+1)*r|+2*((L+2)*r) ≤ R/32 := by
    rw [abs_of_nonneg hdepth]
    change (3*L+5)*r ≤ R/32 at hbox
    nlinarith
  obtain ⟨B,hopen,hright,hwitness,hcontains,_⟩ :=
    exists_roundEnclosure_completion_branch_any_depth u hR hr
      (g.inwardBallSection hc hR ((L+1)*r) ((L+2)*r))
      (g.inwardBallSection_isOpenEmbedding hc hR hradius hsize)
      (g.inwardBallSection_rightInverse hc hR hradius hsize)
      (g.roundEnclosure_source_strip hc hR hr hscale)
  exact ⟨B,hopen,hright,hwitness,hcontains⟩

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.roundEnclosure_source_strip,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.exists_admitted_roundEnclosure_branch] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
