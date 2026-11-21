import ExtendibilityPaper.Geometry.SmoothDistanceRegularLevel
import ExtendibilityPaper.Geometry.SmoothLevelGraph

/-!
# Genuine smooth charts of the mollified distance level

Reach and the explicit convolution estimates prove nonvanishing derivative.
The actual smooth implicit-function theorem then supplies local charts of
the literal level set, in the frame of its actual unit normal.
-/

noncomputable section
open Set Metric Filter MeasureTheory Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}

/-- Local C∞ graph charts are constructed from the original reach
hypothesis. Neither a regular-level nor a chart assumption is added. -/
theorem smoothDistance_local_smooth_graph (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x : E} (hx : smoothDistance S ρ hρ x = w) :
    ∃ ψ : normalHyperplane (SmoothLevel.normal (smoothDistance S ρ hρ) x) → ℝ,
      ψ 0 = 0 ∧ ContDiffAt ℝ ∞ ψ 0 ∧ HasFDerivAt (𝕜 := ℝ) ψ 0 0 ∧
      ∀ᶠ p in 𝓝 (0 : normalHyperplane (SmoothLevel.normal (smoothDistance S ρ hρ) x) × ℝ),
        smoothDistance S ρ hρ
            (x+(p.1 : E)+p.2 • SmoothLevel.normal (smoothDistance S ρ hρ) x) = w ↔
          ψ p.1 = p.2 := by
  have hreg := (smoothDistance_level_regular hS R hreach hw hwR ρ hρ hρw hx).1
  have hpos : 0 < ‖fderiv ℝ (smoothDistance S ρ hρ) x‖ := lt_of_lt_of_le (by norm_num) hreg
  simpa only [hx] using SmoothLevel.exists_local_smooth_level_graph
    (contDiff_smoothDistance S ρ hρ) hpos

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.smoothDistance_local_smooth_graph do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in the actual smoothed-distance charts"
