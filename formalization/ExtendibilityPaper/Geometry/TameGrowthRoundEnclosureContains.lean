import ExtendibilityPaper.Geometry.TameGrowthRoundEnclosureBranch
import ExtendibilityPaper.Geometry.TameGrowthGraphContainment

/-!
# Intrinsic source containment in an inward round branch

Short intrinsic boundary displacement selects the original source sheet.
Together with the collar-height and physical-ball bounds, it places each
original source point in the full inward-ball section.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- An actual source point lies in the selected branch when its intrinsic
boundary distance, collar height, and physical position have the required
bounds. No coordinate representation of the source point is assumed. -/
theorem mem_range_inwardBallSection_of_boundaryEDist_lt
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {depth radius : ℝ} {p : N × ℝ}
    (hsource : f.boundaryEDist y p.1 < ENNReal.ofReal (R/32))
    (hheight : p.2 ∈ Icc (-R/32) (R/32))
    (hball : f.sourceOffsetMap normal p ∈
      ball (f.boundaryMap y - depth • normal.map y) radius) :
    p ∈ Set.range (g.inwardBallSection hc hR depth radius) := by
  obtain ⟨v, hv, hvx⟩ := g.mem_image_of_boundaryEDist_lt
    (by positivity : 0 < R/32) (by linarith : R/32 < R/8) hsource
  have hp : g.sourcePlacement (v,p.2) = p := Prod.ext hvx rfl
  have hb : g.offsetMap (v,p.2) ∈
      ball (f.boundaryMap y - depth • normal.map y) radius := by
    rw [← g.sourceOffsetMap_placement, hp]
    exact hball
  rw [← hp]
  exact g.sourcePlacement_mem_range_inwardBallSection hc hR
    ⟨ball_subset_closedBall hv,hheight⟩ hb

/-- The intrinsic cylinder intersected with the physical ball is contained
in the actual source branch over that ball. -/
theorem intrinsicCylinder_inter_preimage_subset_inwardBallSection
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) (depth radius : ℝ) :
    (({x : N | f.boundaryEDist y x < ENNReal.ofReal (R/32)} ×ˢ
      Icc (-R/32) (R/32)) ∩
      (f.sourceOffsetMap normal ⁻¹'
        ball (f.boundaryMap y - depth • normal.map y) radius)) ⊆
      Set.range (g.inwardBallSection hc hR depth radius) := by
  intro p hp
  exact g.mem_range_inwardBallSection_of_boundaryEDist_lt hc hR
    hp.1.1 hp.1.2 hp.2

/-- Set-level form, applicable to a causal base on the original source
collar. The hypotheses retain its intrinsic source sheet. -/
theorem subset_range_inwardBallSection_of_source_bounds
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {depth radius : ℝ} {A : Set (N × ℝ)}
    (hsource : ∀ p ∈ A, f.boundaryEDist y p.1 < ENNReal.ofReal (R/32))
    (hheight : A ⊆ Set.univ ×ˢ Icc (-R/32) (R/32))
    (hball : f.sourceOffsetMap normal '' A ⊆
      ball (f.boundaryMap y - depth • normal.map y) radius) :
    A ⊆ Set.range (g.inwardBallSection hc hR depth radius) := by
  intro p hp
  exact g.mem_range_inwardBallSection_of_boundaryEDist_lt hc hR
    (hsource p hp) (hheight hp).2 (hball ⟨p,hp,rfl⟩)

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.mem_range_inwardBallSection_of_boundaryEDist_lt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.intrinsicCylinder_inter_preimage_subset_inwardBallSection,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.subset_range_inwardBallSection_of_source_bounds] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
