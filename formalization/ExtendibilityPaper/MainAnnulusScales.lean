import ExtendibilityPaper.MainScaleConstants

/-! # Annulus reconstruction from the existing common scale constants

No constants are changed. The actual curvature budget already controls
reconstruction at the quarter-scale used by the intermediate annuli.
-/
noncomputable section
namespace ExtendibilityPaper.MainScales
open Geometry Geometry.TameGrowth

/-- The explicit round-enclosure formula has substantially more room than
its earlier public lower bound of 512. -/
theorem curvatureBudget_ge_9216 (d : ℕ) : 9216 ≤ curvatureBudget d := by
  have h := causalRoundFactor_one (macroRoundHorizontalFactor (colors d)) (13/2)
  unfold curvatureBudget causalRoundCurvatureFactor
  nlinarith [sq_nonneg (causalRoundFactor (macroRoundHorizontalFactor (colors d)) (13/2)-1)]

/-- The unchanged common macroscopic bound implies the annulus budget. -/
theorem constants_annulus_scale {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (h : r ≤ (constants d).macroscopic*R) : 2048*r ≤ R := by
  have hb := mul_le_mul_of_nonneg_right (curvatureBudget_ge_9216 d) hr.le
  have hcurv := curvature_bound (constants_transport_bound hr h)
  change curvatureBudget d*r ≤ R at hcurv
  nlinarith

/-- Every intermediate width uses tame scale `R/4` and meets the actual
512-reference-radius reconstruction hypothesis. -/
theorem constants_annulus_reconstruction_bound {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (h : r ≤ (constants d).macroscopic*R) : 512*r ≤ R/4 := by
  have := constants_annulus_scale hr h
  linarith

/-- The working eight-radius completion fits strictly inside that quarter-scale collar. -/
theorem constants_annulus_working_width_lt {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (h : r ≤ (constants d).macroscopic*R) : 8*r < R/4 := by
  have := constants_annulus_reconstruction_bound hr h
  linarith

/-- The common microscopic constant is precisely the already proved
geometric circuit bound; annulus assembly does not change it. -/
theorem constants_annulus_microscopic_bound {d : ℕ} {micro r : ℝ}
    (h : micro ≤ (constants d).microscopic*r) :
    micro ≤ r/(294912*(packingBound d 32 : ℝ)^2) :=
  microscopic_bound h

/-- A single application exposes all scale obligations for the actual strip circuits. -/
theorem constants_annulus_bounds {d : ℕ} {micro r R : ℝ} (hr : 0 < r)
    (hsmall : micro ≤ (constants d).microscopic*r)
    (hscale : r ≤ (constants d).macroscopic*R) :
    0 < R/4 ∧ 2048*r ≤ R ∧ 512*r ≤ R/4 ∧ 8*r < R/4 ∧
      micro ≤ r/(294912*(packingBound d 32 : ℝ)^2) := by
  have ha := constants_annulus_reconstruction_bound hr hscale
  exact ⟨by linarith,constants_annulus_scale hr hscale,ha,
    constants_annulus_working_width_lt hr hscale,
    constants_annulus_microscopic_bound hsmall⟩

end ExtendibilityPaper.MainScales

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.MainScales.curvatureBudget_ge_9216,
      ``ExtendibilityPaper.MainScales.constants_annulus_scale,
      ``ExtendibilityPaper.MainScales.constants_annulus_reconstruction_bound,
      ``ExtendibilityPaper.MainScales.constants_annulus_working_width_lt,
      ``ExtendibilityPaper.MainScales.constants_annulus_microscopic_bound,
      ``ExtendibilityPaper.MainScales.constants_annulus_bounds] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
