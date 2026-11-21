import ExtendibilityPaper.Geometry.TameGrowthGraphDistance
import ExtendibilityPaper.Geometry.TameGrowthNormalizedLayers

/-!
# Quantitative local bounds for the scheduled height sheets

The intrinsic Lipschitz estimates of normalized cumulative color weights
transfer through the actual two-Lipschitz source graph. Both buffered sheets
have coordinate slope `(growth + 4*n*micro) * 8*m/c`. Their absolute height is
at most `growth + 4*n*micro + 2*micro`, including both safety buffers.
-/

noncomputable section
open Set Finset
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry

namespace TameGrowth

variable {I X : Type*} [Fintype I]

/-- Both buffered sheets obey one explicit height budget. The bound includes
`k = n`; cumulative normalized weights remain between zero and one even at
cutoffs beyond the final color. -/
theorem normalized_surfaces_abs_le (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    {n k : ℕ} (color : I → Fin n) (hk : k ≤ n)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (x : X) (htotal : 0 < weightTotal q x) :
    |lowerSurface n growth micro (normalizedLayerWeight q color) k x| ≤
        growth + 4*n*micro + 2*micro ∧
      |upperSurface n growth micro (normalizedLayerWeight q color) k x| ≤
        growth + 4*n*micro + 2*micro := by
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hamp : 0 ≤ growth + 4*n*micro := by positivity
  have hC := normalizedLayerCumulative_bounds q hq color k x htotal
  have hD := normalizedLayerCumulative_bounds q hq color (k+1) x htotal
  have hC0 := mul_nonneg hamp hC.1
  have hC1 := mul_le_mul_of_nonneg_left hC.2 hamp
  have hD0 := mul_nonneg hamp hD.1
  have hD1 := mul_le_mul_of_nonneg_left hD.2 hamp
  have hkm := mul_le_mul_of_nonneg_right hk' hmicro
  change |(growth + 4*n*micro) * normalizedLayerCumulative q color k x - 4*k*micro - 2*micro| ≤ _ ∧
    |(growth + 4*n*micro) * normalizedLayerCumulative q color (k+1) x -
      4*(k+1:ℕ)*micro + 2*micro| ≤ _
  simp only [Nat.cast_add, Nat.cast_one]
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith

/-- An explicit scalar budget keeps both scheduled sheets in a narrow
signed-height interval. -/
theorem normalized_surfaces_abs_le_of_budget (q : I → X → ℝ)
    (hq : ∀ i x, 0 ≤ q i x) {n k : ℕ} (color : I → Fin n) (hk : k ≤ n)
    {growth micro R : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (hbudget : growth + 4*n*micro + 2*micro ≤ R / 32)
    (x : X) (htotal : 0 < weightTotal q x) :
    |lowerSurface n growth micro (normalizedLayerWeight q color) k x| ≤ R / 32 ∧
      |upperSurface n growth micro (normalizedLayerWeight q color) k x| ≤ R / 32 := by
  have h := normalized_surfaces_abs_le q hq color hk hgrowth hmicro x htotal
  exact ⟨h.1.trans hbudget,h.2.trans hbudget⟩

end TameGrowth

namespace ImmersedRegion

open TameGrowth

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {r : ℝ}
variable {I : Type*} [Fintype I]

/-- Pulling the normalized height schedule through the actual source graph
costs precisely the graph's factor-two Lipschitz bound. -/
theorem LocalBoundaryGraph.normalized_height_lipschitzOnWith
    (g : f.LocalBoundaryGraph normal y r) (q : I → N → ℝ)
    {c : ℝ} (hc : 0 < c) (hq : ∀ i x, 0 ≤ q i x)
    (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : letI : EMetricSpace N := f.boundaryEMetricSpace; ∀ i, LipschitzWith 1 (q i))
    {m n : ℕ} (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (color : I → Fin n)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (k : ℕ) :
    LipschitzOnWith ⟨(growth + 4*n*micro) * (8 * (m : ℝ) / c), by positivity⟩
      (height n growth micro (normalizedLayerWeight q color) k ∘ g.map)
      (Metric.ball (f.projectedBoundary normal y y) r) := by
  let : EMetricSpace N := f.boundaryEMetricSpace
  have h := (normalized_height_lipschitz q hc hq htotal hLip hoverlap color hgrowth hmicro k).comp_lipschitzOnWith
    g.source_lipschitzOnWith
  apply h.weaken
  change ((growth + 4*n*micro) * (4 * (m : ℝ) / c)) * (2 : ℝ) ≤
    (growth + 4*n*micro) * (8 * (m : ℝ) / c)
  ring_nf
  exact le_rfl

/-- Both lower and upper buffered sheets have the same coordinate Lipschitz
constant as the unbuffered scheduled height. -/
theorem LocalBoundaryGraph.normalized_surfaces_lipschitzOnWith
    (g : f.LocalBoundaryGraph normal y r) (q : I → N → ℝ)
    {c : ℝ} (hc : 0 < c) (hq : ∀ i x, 0 ≤ q i x)
    (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : letI : EMetricSpace N := f.boundaryEMetricSpace; ∀ i, LipschitzWith 1 (q i))
    {m n : ℕ} (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (color : I → Fin n)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (k : ℕ) :
    LipschitzOnWith ⟨(growth + 4*n*micro) * (8 * (m : ℝ) / c), by positivity⟩
      (lowerSurface n growth micro (normalizedLayerWeight q color) k ∘ g.map)
      (Metric.ball (f.projectedBoundary normal y y) r) ∧
    LipschitzOnWith ⟨(growth + 4*n*micro) * (8 * (m : ℝ) / c), by positivity⟩
      (upperSurface n growth micro (normalizedLayerWeight q color) k ∘ g.map)
      (Metric.ball (f.projectedBoundary normal y y) r) := by
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    have h := g.normalized_height_lipschitzOnWith q hc hq htotal hLip hoverlap color hgrowth hmicro k
    simpa only [Function.comp_apply, lowerSurface, dist_sub_right] using h.dist_le_mul v hv w hw
  · apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    have h := g.normalized_height_lipschitzOnWith q hc hq htotal hLip hoverlap color hgrowth hmicro (k+1)
    simpa only [Function.comp_apply, upperSurface, dist_add_right] using h.dist_le_mul v hv w hw

/-- Explicit slope and height budgets put both local scheduled sheets in
the quantitative regime of the offset-perturbation construction. -/
theorem LocalBoundaryGraph.normalized_surfaces_bounds_of_budgets
    (g : f.LocalBoundaryGraph normal y r) (q : I → N → ℝ)
    {c : ℝ} (hc : 0 < c) (hq : ∀ i x, 0 ≤ q i x)
    (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : letI : EMetricSpace N := f.boundaryEMetricSpace; ∀ i, LipschitzWith 1 (q i))
    {m n k : ℕ} (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (color : I → Fin n)
    (hk : k ≤ n) {growth micro R : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (hslope : (growth + 4*n*micro) * (8 * (m : ℝ) / c) ≤ 1 / 12)
    (hheight : growth + 4*n*micro + 2*micro ≤ R / 32) :
    LipschitzOnWith (1/12 : ℝ≥0)
      (lowerSurface n growth micro (normalizedLayerWeight q color) k ∘ g.map)
      (Metric.ball (f.projectedBoundary normal y y) r) ∧
    LipschitzOnWith (1/12 : ℝ≥0)
      (upperSurface n growth micro (normalizedLayerWeight q color) k ∘ g.map)
      (Metric.ball (f.projectedBoundary normal y y) r) ∧
    ∀ v ∈ Metric.ball (f.projectedBoundary normal y y) r,
      |lowerSurface n growth micro (normalizedLayerWeight q color) k (g.map v)| ≤ R / 32 ∧
      |upperSurface n growth micro (normalizedLayerWeight q color) k (g.map v)| ≤ R / 32 := by
  have hlip := g.normalized_surfaces_lipschitzOnWith q hc hq htotal hLip hoverlap color
    hgrowth hmicro k
  have hslope' : (⟨(growth + 4*n*micro) * (8 * (m : ℝ) / c), by positivity⟩ : ℝ≥0) ≤ 1/12 := by
    exact_mod_cast hslope
  refine ⟨hlip.1.weaken hslope',hlip.2.weaken hslope',?_⟩
  intro v _
  exact normalized_surfaces_abs_le_of_budget q hq color hk hgrowth hmicro hheight
    (g.map v) (hc.trans_le (htotal (g.map v)))

/-- The coordinate slope can be reduced to any requested nonnegative bound
by its explicit scalar budget. -/
theorem LocalBoundaryGraph.normalized_surfaces_lipschitzOnWith_of_budget
    (g : f.LocalBoundaryGraph normal y r) (q : I → N → ℝ)
    {c : ℝ} (hc : 0 < c) (hq : ∀ i x, 0 ≤ q i x)
    (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : letI : EMetricSpace N := f.boundaryEMetricSpace; ∀ i, LipschitzWith 1 (q i))
    {m n : ℕ} (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (color : I → Fin n)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (k : ℕ)
    {K : ℝ≥0} (hslope : (growth + 4*n*micro) * (8 * (m : ℝ) / c) ≤ K) :
    LipschitzOnWith K (lowerSurface n growth micro (normalizedLayerWeight q color) k ∘ g.map)
      (Metric.ball (f.projectedBoundary normal y y) r) ∧
    LipschitzOnWith K (upperSurface n growth micro (normalizedLayerWeight q color) k ∘ g.map)
      (Metric.ball (f.projectedBoundary normal y y) r) := by
  have h := g.normalized_surfaces_lipschitzOnWith q hc hq htotal hLip hoverlap color
    hgrowth hmicro k
  exact ⟨h.1.weaken hslope,h.2.weaken hslope⟩

/-- The stronger slope and height budgets control the entire two-micro-radius
slab around either sheet, in the regime required by the physical offset map. -/
theorem LocalBoundaryGraph.normalized_surfaces_slab_bounds_of_budgets
    (g : f.LocalBoundaryGraph normal y r) (q : I → N → ℝ)
    {c : ℝ} (hc : 0 < c) (hq : ∀ i x, 0 ≤ q i x)
    (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : letI : EMetricSpace N := f.boundaryEMetricSpace; ∀ i, LipschitzWith 1 (q i))
    {m n k : ℕ} (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (color : I → Fin n)
    (hk : k ≤ n) {growth micro R : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (hslope : (growth + 4*n*micro) * (8 * (m : ℝ) / c) ≤ 1 / 48)
    (hheight : growth + 4*n*micro + 4*micro ≤ R / 32) :
    LipschitzOnWith (1/48 : ℝ≥0)
      (lowerSurface n growth micro (normalizedLayerWeight q color) k ∘ g.map)
      (Metric.ball (f.projectedBoundary normal y y) r) ∧
    LipschitzOnWith (1/48 : ℝ≥0)
      (upperSurface n growth micro (normalizedLayerWeight q color) k ∘ g.map)
      (Metric.ball (f.projectedBoundary normal y y) r) ∧
    ∀ v ∈ Metric.ball (f.projectedBoundary normal y y) r, ∀ t : ℝ, |t| ≤ 2*micro →
      |lowerSurface n growth micro (normalizedLayerWeight q color) k (g.map v) + t| ≤ R / 32 ∧
      |upperSurface n growth micro (normalizedLayerWeight q color) k (g.map v) + t| ≤ R / 32 := by
  have hslope' : (growth + 4*n*micro) * (8 * (m : ℝ) / c) ≤ ((1/48 : ℝ≥0) : ℝ) := by
    exact_mod_cast hslope
  have h := g.normalized_surfaces_lipschitzOnWith_of_budget q hc hq htotal hLip hoverlap color
    hgrowth hmicro k hslope'
  refine ⟨h.1,h.2,?_⟩
  intro v _ t ht
  have hv := normalized_surfaces_abs_le q hq color hk hgrowth hmicro (g.map v)
    (hc.trans_le (htotal (g.map v)))
  constructor
  · exact (abs_add_le _ _).trans (by linarith [hv.1])
  · exact (abs_add_le _ _).trans (by linarith [hv.2])

end ImmersedRegion
end ExtendibilityPaper.Geometry
