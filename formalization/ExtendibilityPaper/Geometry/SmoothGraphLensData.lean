import ExtendibilityPaper.Geometry.NearIdentityGraphOrder
import ExtendibilityPaper.Geometry.SmoothNearIdentityQuantitative

/-! # Quantitative data for the thickened smoothed graph lens

The construction uses the actual deformed base disk and the manuscript's
1-Lipschitz graph heights. A common positive mollifier preserves their order.
On the smoothed base boundary the height gap is at most `3ρ` (hence the
manuscript's `4ρ`). The thickened lens has a vertical gap at least `2b`.
This module constructs the lens with corners, not its later rounded boundary.
-/
noncomputable section
open Set Metric MeasureTheory ContinuousLinearMap
open scoped NNReal Convolution ContDiff

namespace ExtendibilityPaper.Geometry

section Monotonicity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Positivity of the very same normalized kernel preserves pointwise order. -/
theorem normalizedConvolution_mono (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, f x ≤ g x) (x : E) :
    normalizedConvolution φ f x ≤ normalizedConvolution φ g x := by
  have hi (k : E → ℝ) (hk : Continuous k) :
      Integrable (fun t => φ.normed volume t • k (x - t)) volume := by
    simpa only [lsmul_apply] using
      (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        φ.continuous_normed hk.locallyIntegrable x).integrable
  unfold normalizedConvolution
  simp only [convolution_def, lsmul_apply]
  exact integral_mono (hi f hf) (hi g hg)
    (fun t => mul_le_mul_of_nonneg_left (hfg (x - t)) (φ.nonneg_normed t))

theorem scaledNormalizedConvolution_mono (φ : ContDiffBump (0 : E)) (ρ : ℝ)
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, f x ≤ g x) (x : E) :
    scaledNormalizedConvolution φ ρ f x ≤ scaledNormalizedConvolution φ ρ g x :=
  normalizedConvolution_mono φ
    (hf.comp (continuous_const.smul continuous_id))
    (hg.comp (continuous_const.smul continuous_id)) (fun y => hfg (ρ • y)) _

end Monotonicity

theorem dimensionMollification_mono (d : ℕ) (ρ : ℝ) {f g : Ambient d → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, f x ≤ g x) (x : Ambient d) :
    dimensionMollification d ρ f x ≤ dimensionMollification d ρ g x :=
  scaledNormalizedConvolution_mono _ ρ hf hg hfg x

def smoothedSheetBase (d : ℕ) (ρ : ℝ) (f : Ambient d → Ambient d × ℝ) :
    Ambient d → Ambient d :=
  smoothNearIdentityAtScale d ρ (diskSheetBase f)

def smoothedSheetHeight (d : ℕ) (ρ : ℝ) (f : Ambient d → Ambient d × ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : Ambient d) 1)) :
    Ambient d → ℝ := dimensionMollification d ρ (diskSheetGraphHeight f hf)

theorem smoothedSheetHeight_spec (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Ambient d → Ambient d × ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : Ambient d) 1)) :
    ContDiff ℝ ∞ (smoothedSheetHeight d ρ f hf) ∧
      LipschitzWith 1 (smoothedSheetHeight d ρ f hf) ∧
      (∀ z, dist (smoothedSheetHeight d ρ f hf z) (diskSheetGraphHeight f hf z) ≤ ρ) ∧
      LipschitzWith (mollifierSecondDerivativeConstant d / ⟨ρ, hρ.le⟩)
        (fderiv ℝ (smoothedSheetHeight d ρ f hf)) ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ (smoothedSheetHeight d ρ f hf)) z‖ ≤
        (mollifierSecondDerivativeConstant d : ℝ) / ρ) := by
  simpa only [smoothedSheetHeight, NNReal.coe_one, one_mul] using
    dimensionMollification_spec d hρ (diskSheetGraphHeight_lipschitz f hf)

variable {d : ℕ} {f g : Ambient d → Ambient d × ℝ}

theorem smoothedSheetHeight_le (ρ : ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : Ambient d) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : Ambient d) 1))
    (hfg : EqOn f g (sphere (0 : Ambient d) 1))
    (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0 : Ambient d) 1,
      diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z) (z : Ambient d) :
    smoothedSheetHeight d ρ f hf z ≤ smoothedSheetHeight d ρ g hg z :=
  dimensionMollification_mono d ρ (diskSheetGraphHeight_lipschitz f hf).continuous
    (diskSheetGraphHeight_lipschitz g hg).continuous
    (diskSheetGraphHeight_le_everywhere hf hg hfg horder) z

/-- Both smoothed heights stay close on the *actual* smoothed base boundary. -/
theorem smoothedSheetHeight_boundary_gap {ρ : ℝ} (hρ : 0 < ρ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : Ambient d) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : Ambient d) 1))
    (hfg : EqOn f g (sphere (0 : Ambient d) 1)) {x : Ambient d} (hx : ‖x‖ = 1) :
    dist (smoothedSheetHeight d ρ f hf (smoothedSheetBase d ρ f x))
      (smoothedSheetHeight d ρ g hg (smoothedSheetBase d ρ f x)) ≤ 3 * ρ := by
  let z := smoothedSheetBase d ρ f x
  let z₀ := diskSheetBaseHomeomorph f hf x
  have hz : dist z z₀ ≤ ρ / 2 :=
    smoothNearIdentityAtScale_error d hρ (diskSheetBase_lipschitz_deviation hf) x
  have hb : diskSheetGraphHeight f hf z₀ = diskSheetGraphHeight g hg z₀ :=
    diskSheetGraphHeight_eq_on_baseSphere hf hg hfg hx
  have hl : dist (diskSheetGraphHeight f hf z) (diskSheetGraphHeight f hf z₀) ≤ ρ / 2 := by
    exact ((diskSheetGraphHeight_lipschitz f hf).dist_le_mul z z₀).trans (by simpa using hz)
  have hu : dist (diskSheetGraphHeight g hg z₀) (diskSheetGraphHeight g hg z) ≤ ρ / 2 := by
    exact ((diskSheetGraphHeight_lipschitz g hg).dist_le_mul z₀ z).trans
      (by simpa only [NNReal.coe_one, one_mul, dist_comm] using hz)
  have hgap : dist (diskSheetGraphHeight f hf z) (diskSheetGraphHeight g hg z) ≤ ρ := by
    have ht := dist_triangle (diskSheetGraphHeight f hf z) (diskSheetGraphHeight f hf z₀)
      (diskSheetGraphHeight g hg z)
    rw [hb] at ht hl
    linarith
  have hleft := (smoothedSheetHeight_spec d hρ f hf).2.2.1 z
  have hright := (smoothedSheetHeight_spec d hρ g hg).2.2.1 z
  have ht₁ := dist_triangle (smoothedSheetHeight d ρ f hf z) (diskSheetGraphHeight f hf z)
    (smoothedSheetHeight d ρ g hg z)
  have ht₂ := dist_triangle (diskSheetGraphHeight f hf z) (diskSheetGraphHeight g hg z)
    (smoothedSheetHeight d ρ g hg z)
  rw [dist_comm (diskSheetGraphHeight g hg z)] at ht₂
  change dist (smoothedSheetHeight d ρ f hf z) (smoothedSheetHeight d ρ g hg z) ≤ _
  linarith

/-- The literal compact lens with corners, before any edge rounding. -/
def thickenedSmoothedGraph (ρ b : ℝ)
    (f g : Ambient d → Ambient d × ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : Ambient d) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : Ambient d) 1)) :
    Set (Ambient d × ℝ) :=
  {p | p.1 ∈ smoothedSheetBase d ρ f '' closedBall (0 : Ambient d) 1 ∧
    smoothedSheetHeight d ρ f hf p.1 - b ≤ p.2 ∧ p.2 ≤ smoothedSheetHeight d ρ g hg p.1 + b}

theorem thickenedSmoothedGraph_vertical_gap (ρ b : ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : Ambient d) 1))
    (hg : LipschitzOnWith (1 / 2) (fun x => g x - (x, 0)) (closedBall (0 : Ambient d) 1))
    (hfg : EqOn f g (sphere (0 : Ambient d) 1))
    (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0 : Ambient d) 1,
      diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z) (z : Ambient d) :
    2 * b ≤ (smoothedSheetHeight d ρ g hg z + b) - (smoothedSheetHeight d ρ f hf z - b) := by
  have := smoothedSheetHeight_le ρ hf hg hfg horder z
  linarith

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.normalizedConvolution_mono,
      ``ExtendibilityPaper.Geometry.dimensionMollification_mono,
      ``ExtendibilityPaper.Geometry.smoothedSheetHeight_spec,
      ``ExtendibilityPaper.Geometry.smoothedSheetHeight_le,
      ``ExtendibilityPaper.Geometry.smoothedSheetHeight_boundary_gap,
      ``ExtendibilityPaper.Geometry.thickenedSmoothedGraph_vertical_gap] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
