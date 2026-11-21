import ExtendibilityPaper.Geometry.TameGrowthLocalSchedule

/-!
# The same growth schedule at an arbitrary signed starting height

A constant starting height changes neither the local slopes nor the gaps
between the two gate sheets. Its absolute value enters the collar budget.
This allows many bounded passes to use the same original normal charts.
-/

noncomputable section
open Set
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion
open TameGrowth

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {r : ℝ}
variable {I : Type*} [Fintype I]

/-- Signed starting heights leave the coordinate slope unchanged. -/
theorem LocalBoundaryGraph.normalized_shifted_surfaces_lipschitz
    (g : f.LocalBoundaryGraph normal y r) (q : I → N → ℝ)
    {c : ℝ} (hc : 0 < c) (hq : ∀ i x, 0 ≤ q i x)
    (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : letI : EMetricSpace N := f.boundaryEMetricSpace; ∀ i, LipschitzWith 1 (q i))
    {m n : ℕ} (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (color : I → Fin n)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (start : ℝ) (k : ℕ) {K : ℝ≥0}
    (hslope : (growth + 4*n*micro) * (8 * (m : ℝ) / c) ≤ K) :
    LipschitzOnWith K
      (fun v ↦ start + lowerSurface n growth micro (normalizedLayerWeight q color) k (g.map v))
      (Metric.ball (f.projectedBoundary normal y y) r) ∧
    LipschitzOnWith K
      (fun v ↦ start + upperSurface n growth micro (normalizedLayerWeight q color) k (g.map v))
      (Metric.ball (f.projectedBoundary normal y y) r) := by
  obtain ⟨hl,hu⟩ := g.normalized_surfaces_lipschitzOnWith_of_budget q hc hq htotal hLip
    hoverlap color hgrowth hmicro k hslope
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    simpa only [dist_add_left, Function.comp_apply] using hl.dist_le_mul v hv w hw
  · apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    simpa only [dist_add_left, Function.comp_apply] using hu.dist_le_mul v hv w hw

/-- One signed-height budget supplies both local slope conditions and
room for the two microscopic neighborhoods around the physical sheets. -/
theorem LocalBoundaryGraph.normalized_shifted_surfaces_bounds
    (g : f.LocalBoundaryGraph normal y r) (q : I → N → ℝ)
    {c : ℝ} (hc : 0 < c) (hq : ∀ i x, 0 ≤ q i x)
    (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : letI : EMetricSpace N := f.boundaryEMetricSpace; ∀ i, LipschitzWith 1 (q i))
    {m n k : ℕ} (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (color : I → Fin n)
    (hk : k ≤ n) {growth micro R start : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (hslope : (growth + 4*n*micro) * (8 * (m : ℝ) / c) ≤ 1/48)
    (hheight : |start| + growth + 4*n*micro + 4*micro ≤ R/32) :
    LipschitzOnWith (1/48 : ℝ≥0)
      (fun v ↦ start + lowerSurface n growth micro (normalizedLayerWeight q color) k (g.map v))
      (Metric.ball (f.projectedBoundary normal y y) r) ∧
    LipschitzOnWith (1/48 : ℝ≥0)
      (fun v ↦ start + upperSurface n growth micro (normalizedLayerWeight q color) k (g.map v))
      (Metric.ball (f.projectedBoundary normal y y) r) ∧
    ∀ x : N,
      |start + lowerSurface n growth micro (normalizedLayerWeight q color) k x| ≤ R/32 - 2*micro ∧
      |start + upperSurface n growth micro (normalizedLayerWeight q color) k x| ≤ R/32 - 2*micro := by
  have hslope' : (growth + 4*n*micro) * (8 * (m : ℝ) / c) ≤ ((1/48:ℝ≥0):ℝ) := by
    exact_mod_cast hslope
  obtain ⟨hl,hu⟩ := g.normalized_shifted_surfaces_lipschitz q hc hq htotal hLip hoverlap color
    hgrowth hmicro start k hslope'
  refine ⟨hl,hu,?_⟩
  intro x
  have h := normalized_surfaces_abs_le q hq color hk hgrowth hmicro x (hc.trans_le (htotal x))
  constructor
  · exact (abs_add_le _ _).trans (by linarith [h.1])
  · exact (abs_add_le _ _).trans (by linarith [h.2])

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.normalized_shifted_surfaces_bounds] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
