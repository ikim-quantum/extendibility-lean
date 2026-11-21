import ExtendibilityPaper.Geometry.SmoothDistanceRegularLevel

/-! # Transfer of an actual outward derivative to a finer distance smoothing

The kernel radius may be chosen quadratically smaller than the level width.
This retains the original target geometry and avoids assuming cancellation
in a coarse first-order convolution estimate. The raw directional estimate
is an explicit geometric input to this analytic lemma.
-/
noncomputable section
open Set Metric MeasureTheory

namespace ExtendibilityPaper.Geometry.SmoothDistanceRadialTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}

/-- The proved derivative error is evaluated on an actual ambient velocity. -/
theorem lower_bound (hS : IsCompact S) (R : ℝ) (hreach : ∀ z∈thickening R S, ∃! p : E, p∈S ∧ dist z p=infDist z S)
    {w η μ M : ℝ} (hw : 0<w) (hwR : w≤R/8) (hη : 0<η) (hηw : η≤w/64)
    (_hM : 0≤M) (hbudget : 8*η*M≤μ*w^2/2)
    {z v : E} (hz : z∈distanceLevelBand S w) (hv : ‖v‖≤M)
    (hraw : μ*w≤fderiv ℝ (fun y => infDist y S) z v) :
    μ*w/2≤fderiv ℝ (smoothDistance S η hη) z v := by
  have he := fderiv_smoothDistance_error_le_on_band hS R hreach hw hwR η hη hηw hz
  have heval := (fderiv ℝ (smoothDistance S η hη) z-
    fderiv ℝ (fun y => infDist y S) z).le_opNorm v
  have herr : |fderiv ℝ (smoothDistance S η hη) z v-
      fderiv ℝ (fun y => infDist y S) z v|≤(8*η/w)*M := by
    exact heval.trans (mul_le_mul he hv (norm_nonneg _) (by positivity))
  have hnum : (8*η/w)*M≤μ*w/2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hw).mpr
    nlinarith
  have hlo := (abs_le.mp (herr.trans hnum)).1
  linarith

/-- A concrete positive refinement of any prescribed positive kernel scale. -/
def radius (μ M w ρ : ℝ) : ℝ := min ρ (min (w/64) (μ*w^2/(16*(M+1))))

theorem radius_pos {μ M w ρ : ℝ} (hμ : 0<μ) (hM : 0≤M) (hw : 0<w) (hρ : 0<ρ) :
    0<radius μ M w ρ := by
  unfold radius
  positivity

theorem radius_le_original (μ M w ρ : ℝ) : radius μ M w ρ≤ρ := min_le_left _ _

theorem radius_le_width (μ M w ρ : ℝ) : radius μ M w ρ≤w/64 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem radius_budget {μ M w ρ : ℝ} (hμ : 0<μ) (hM : 0≤M) (hw : 0<w) (hρ : 0<ρ) :
    8*radius μ M w ρ*M≤μ*w^2/2 := by
  have hp := radius_pos hμ hM hw hρ
  have hs : radius μ M w ρ≤μ*w^2/(16*(M+1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hs' := (le_div_iff₀ (show 0<16*(M+1) by positivity)).mp hs
  nlinarith

/-- The actual selected finer smoothing inherits half the raw outward bound. -/
theorem lower_bound_at_radius (hS : IsCompact S) (R : ℝ) (hreach : ∀ z∈thickening R S, ∃! p : E, p∈S ∧ dist z p=infDist z S)
    {w ρ μ M : ℝ} (hw : 0<w) (hwR : w≤R/8) (hρ : 0<ρ) (hμ : 0<μ) (hM : 0≤M)
    {z v : E} (hz : z∈distanceLevelBand S w) (hv : ‖v‖≤M)
    (hraw : μ*w≤fderiv ℝ (fun y => infDist y S) z v) :
    μ*w/2≤fderiv ℝ (smoothDistance S (radius μ M w ρ) (radius_pos hμ hM hw hρ)) z v :=
  lower_bound hS R hreach hw hwR (radius_pos hμ hM hw hρ) (radius_le_width μ M w ρ)
    hM (radius_budget hμ hM hw hρ) hz hv hraw

end ExtendibilityPaper.Geometry.SmoothDistanceRadialTransfer

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDistanceRadialTransfer.lower_bound,
      ``ExtendibilityPaper.Geometry.SmoothDistanceRadialTransfer.radius_pos,
      ``ExtendibilityPaper.Geometry.SmoothDistanceRadialTransfer.radius_le_original,
      ``ExtendibilityPaper.Geometry.SmoothDistanceRadialTransfer.radius_le_width,
      ``ExtendibilityPaper.Geometry.SmoothDistanceRadialTransfer.radius_budget,
      ``ExtendibilityPaper.Geometry.SmoothDistanceRadialTransfer.lower_bound_at_radius] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration: {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
