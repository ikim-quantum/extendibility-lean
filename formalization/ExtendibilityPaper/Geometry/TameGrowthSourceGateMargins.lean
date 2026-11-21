import ExtendibilityPaper.Geometry.TameGrowthSourceGate
import ExtendibilityPaper.Geometry.TameGrowthPhysicalMargins

/-!
# Two-micro margins for gates on the source collar

The physical sheet margins survive placement in the selected source graph.
Only the coordinate heights of the actual source functions occur in the
hypotheses. No agreement away from the patch is needed for these input and
output conditions.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open TameGrowth

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- The input of the actual source gate lies below the source lower height
plus exactly two microscopic radii. -/
theorem sourceGraphGate_input_subset_buffered_subgraph
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (lower upper : N → ℝ)
    (hlower : LipschitzOnWith (1/48 : ℝ≥0) (lower ∘ g.map)
      (closedBall (f.projectedBoundary normal y y) (R/32)))
    {s micro : ℝ} (hmicro : 0 < micro) (hsize : s + 2*micro ≤ R/32)
    (hheight : ∀ u ∈ closedBall (f.projectedBoundary normal y y) s,
      |lower (g.map u)| ≤ R/32 - 2*micro) :
    (g.sourceGraphGate hc hR s (lower ∘ g.map) (upper ∘ g.map) micro).input ⊆
      subgraph (fun x => lower x + 2*micro) := by
  rintro x ⟨z, hz, rfl⟩
  have hmargin := (g.physicalSheet_inverse_margin hc hR (lower ∘ g.map)
    hlower hmicro hsize hheight hz).2.2
  rw [Homeomorph.symm_apply_apply] at hmargin
  change z.2 ≤ lower (g.map z.1) + 2*micro
  simp only [Function.comp_apply] at hmargin
  linarith [(abs_lt.mp hmargin).2]

/-- The forbidden physical upper neighborhood, copied into this source
sheet, is disjoint from the source upper subgraph lowered by two micro
radii. Distinct source occurrences remain distinct throughout. -/
theorem sourceGraphGate_upper_neighborhood_disjoint
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (upper : N → ℝ)
    (hupper : LipschitzOnWith (1/48 : ℝ≥0) (upper ∘ g.map)
      (closedBall (f.projectedBoundary normal y y) (R/32)))
    {s micro : ℝ} (hmicro : 0 < micro) (hsize : s + 2*micro ≤ R/32)
    (hheight : ∀ u ∈ closedBall (f.projectedBoundary normal y y) s,
      |upper (g.map u)| ≤ R/32 - 2*micro) :
    Disjoint (subgraph (fun x => upper x - 2*micro))
      (g.sourcePlacement '' ((g.offsetCoordinateHomeomorph hc hR) ⁻¹'
        thickening micro ((g.offsetCoordinateHomeomorph hc hR) ''
          graphSheet (closedBall (f.projectedBoundary normal y y) s) (upper ∘ g.map)))) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨z, hz, rfl⟩
  have hmargin := (g.physicalSheet_inverse_margin hc hR (upper ∘ g.map)
    hupper hmicro hsize hheight hz).2.2
  rw [Homeomorph.symm_apply_apply] at hmargin
  change z.2 ≤ upper (g.map z.1) - 2*micro at hx
  simp only [Function.comp_apply] at hmargin
  linarith [(abs_lt.mp hmargin).1]

/-- Every point of the lowered upper source subgraph that belongs to the
gate support belongs to its output. This is the local output condition for
a gate transformation, without any off-patch hypothesis. -/
theorem sourceGraphGate_buffered_subgraph_inter_support_subset_output
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (lower upper : N → ℝ)
    (hupper : LipschitzOnWith (1/48 : ℝ≥0) (upper ∘ g.map)
      (closedBall (f.projectedBoundary normal y y) (R/32)))
    {s micro : ℝ} (hmicro : 0 < micro) (hsize : s + 2*micro ≤ R/32)
    (hheight : ∀ u ∈ closedBall (f.projectedBoundary normal y y) s,
      |upper (g.map u)| ≤ R/32 - 2*micro) :
    subgraph (fun x => upper x - 2*micro) ∩
        (g.sourceGraphGate hc hR s (lower ∘ g.map) (upper ∘ g.map) micro).support ⊆
      (g.sourceGraphGate hc hR s (lower ∘ g.map) (upper ∘ g.map) micro).output := by
  rintro x ⟨hx, z, hz, rfl⟩
  refine ⟨z, ⟨hz, ?_⟩, rfl⟩
  intro hforbidden
  exact Set.disjoint_left.mp
    (g.sourceGraphGate_upper_neighborhood_disjoint hc hR upper hupper hmicro hsize hheight)
    hx ⟨z, hforbidden, rfl⟩

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceGraphGate_input_subset_buffered_subgraph,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceGraphGate_upper_neighborhood_disjoint,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceGraphGate_buffered_subgraph_inter_support_subset_output] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
