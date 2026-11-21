import ExtendibilityPaper.Geometry.NormalizedConvolutionLipschitz
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# An explicit smooth one-variable cap profile

`clamp01` is the piecewise linear ramp `u ↦ max 0 (min u 1)`. Its normalized
convolution `ramp` with a bump of support radius one is smooth, monotone,
`1`-Lipschitz, identically `0` on `(-∞,-1]` and identically `1` on `[2,∞)`.
Its primitive `lift` is smooth, convex, monotone, vanishes on `(-∞,-1]`, and
grows linearly beyond `2`. The only non-explicit ingredient is the mollifier;
every constant is explicit.
-/

noncomputable section
open Set Metric MeasureTheory ContinuousLinearMap
open scoped Convolution NNReal ContDiff

namespace ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap
open ExtendibilityPaper.Geometry

/-- The piecewise linear ramp from `0` to `1`. -/
def clamp01 (u : ℝ) : ℝ := max 0 (min u 1)

theorem clamp01_lipschitz : LipschitzWith 1 clamp01 :=
  (LipschitzWith.id.min_const 1).const_max 0

theorem clamp01_mono : Monotone clamp01 := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

theorem clamp01_nonneg (u : ℝ) : 0 ≤ clamp01 u := le_max_left _ _

theorem clamp01_le_one (u : ℝ) : clamp01 u ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

theorem clamp01_of_nonpos {u : ℝ} (h : u ≤ 0) : clamp01 u = 0 := by
  rw [clamp01, max_eq_left]
  exact (min_le_left _ _).trans h

theorem clamp01_of_one_le {u : ℝ} (h : 1 ≤ u) : clamp01 u = 1 := by
  rw [clamp01, min_eq_right h, max_eq_right zero_le_one]

/-- The mollifier: inner radius `1/2`, support radius `1`. -/
def rampBump : ContDiffBump (0 : ℝ) where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The smooth ramp. -/
def ramp : ℝ → ℝ := normalizedConvolution rampBump clamp01

theorem ramp_contDiff : ContDiff ℝ ∞ ramp :=
  normalizedConvolution_contDiff _ clamp01_lipschitz.continuous.locallyIntegrable

theorem ramp_lipschitz : LipschitzWith 1 ramp :=
  normalizedConvolution_lipschitz _ clamp01_lipschitz

theorem ramp_mono : Monotone ramp := by
  intro x y hxy
  have hg : LocallyIntegrable clamp01 volume :=
    clamp01_lipschitz.continuous.locallyIntegrable
  have hx := (rampBump.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (lsmul ℝ ℝ) rampBump.continuous_normed hg x
  have hy := (rampBump.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (lsmul ℝ ℝ) rampBump.continuous_normed hg y
  have hix : Integrable (fun t => rampBump.normed volume t • clamp01 (x - t)) volume := by
    simpa only [lsmul_apply] using hx.integrable
  have hiy : Integrable (fun t => rampBump.normed volume t • clamp01 (y - t)) volume := by
    simpa only [lsmul_apply] using hy.integrable
  simp only [ramp, normalizedConvolution, convolution_def, lsmul_apply]
  apply integral_mono hix hiy
  intro t
  simp only [smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (clamp01_mono (by linarith)) (rampBump.nonneg_normed t)

private theorem ramp_eq_of_const {u c : ℝ} (h : ∀ x ∈ ball u 1, clamp01 x = c) :
    ramp u = c := by
  have hu : clamp01 u = c := h u (mem_ball_self one_pos)
  have hc : ∀ x ∈ ball u rampBump.rOut, clamp01 x = clamp01 u := by
    intro x hx
    rw [hu]
    exact h x hx
  have he := rampBump.normed_convolution_eq_right (μ := volume) (g := clamp01) (x₀ := u) hc
  rw [← hu]
  exact he

theorem ramp_zero {u : ℝ} (h : u ≤ -1) : ramp u = 0 := by
  apply ramp_eq_of_const
  intro x hx
  rw [mem_ball, Real.dist_eq] at hx
  exact clamp01_of_nonpos (by linarith [(abs_lt.mp hx).2])

theorem ramp_one {u : ℝ} (h : 2 ≤ u) : ramp u = 1 := by
  apply ramp_eq_of_const
  intro x hx
  rw [mem_ball, Real.dist_eq] at hx
  exact clamp01_of_one_le (by linarith [(abs_lt.mp hx).1])

theorem ramp_nonneg (u : ℝ) : 0 ≤ ramp u := by
  rcases le_total u (-1) with h | h
  · exact (ramp_zero h).ge
  · exact (ramp_zero le_rfl).symm.le.trans (ramp_mono h)

theorem ramp_le_one (u : ℝ) : ramp u ≤ 1 := by
  rcases le_total 2 u with h | h
  · exact (ramp_one h).le
  · exact (ramp_mono h).trans (ramp_one le_rfl).le

/-- The primitive of the smooth ramp vanishing on `(-∞,-1]`. -/
def lift (u : ℝ) : ℝ := ∫ t in (-1 : ℝ)..u, ramp t

theorem ramp_continuous : Continuous ramp := ramp_contDiff.continuous

theorem lift_hasDerivAt (u : ℝ) : HasDerivAt lift (ramp u) u :=
  intervalIntegral.integral_hasDerivAt_right (ramp_continuous.intervalIntegrable _ _)
    (ramp_continuous.stronglyMeasurableAtFilter _ _) ramp_continuous.continuousAt

theorem lift_differentiable : Differentiable ℝ lift := fun u =>
  (lift_hasDerivAt u).differentiableAt

theorem lift_deriv : deriv lift = ramp := funext fun u => (lift_hasDerivAt u).deriv

theorem lift_contDiff : ContDiff ℝ ∞ lift :=
  contDiff_infty_iff_deriv.mpr ⟨lift_differentiable, by rw [lift_deriv]; exact ramp_contDiff⟩

theorem lift_zero {u : ℝ} (h : u ≤ -1) : lift u = 0 := by
  have he : EqOn ramp (fun _ => (0 : ℝ)) (uIcc (-1 : ℝ) u) := by
    intro t ht
    rw [uIcc_of_ge h] at ht
    exact ramp_zero ht.2
  rw [lift, intervalIntegral.integral_congr he, intervalIntegral.integral_zero]

theorem lift_mono : Monotone lift :=
  monotone_of_deriv_nonneg lift_differentiable (fun u => by rw [lift_deriv]; exact ramp_nonneg u)

theorem lift_nonneg (u : ℝ) : 0 ≤ lift u := by
  rcases le_total u (-1) with h | h
  · exact (lift_zero h).ge
  · exact (lift_zero le_rfl).symm.le.trans (lift_mono h)

theorem lift_convex : ConvexOn ℝ Set.univ lift :=
  Monotone.convexOn_univ_of_deriv lift_differentiable (by rw [lift_deriv]; exact ramp_mono)

theorem lift_two_le : lift 2 ≤ 3 := by
  have hm : (∫ t in (-1 : ℝ)..2, ramp t) ≤ ∫ _ in (-1 : ℝ)..2, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num) (ramp_continuous.intervalIntegrable _ _)
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) (-1) 2)
      (fun t _ => ramp_le_one t)
  rw [intervalIntegral.integral_const] at hm
  rw [lift]
  norm_num at hm
  linarith

theorem lift_le {u : ℝ} (h : u ≤ 2) : lift u ≤ 3 := (lift_mono h).trans lift_two_le

/-- Beyond `2` the primitive is exactly affine with unit slope. -/
theorem lift_eq_of_two_le {u : ℝ} (h : 2 ≤ u) : lift u = lift 2 + (u - 2) := by
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (ramp_continuous.intervalIntegrable (μ := volume) (-1) 2)
    (ramp_continuous.intervalIntegrable (μ := volume) 2 u)
  have he : EqOn ramp (fun _ => (1 : ℝ)) (uIcc (2 : ℝ) u) := by
    intro t ht
    rw [uIcc_of_le h] at ht
    exact ramp_one ht.1
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const] at hs
  rw [lift, lift, ← hs]
  simp

theorem lift_ge {u : ℝ} (h : 2 ≤ u) : u - 2 ≤ lift u := by
  rw [lift_eq_of_two_le h]
  linarith [lift_nonneg 2]

end ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.clamp01_lipschitz,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.clamp01_mono,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.ramp_contDiff,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.ramp_lipschitz,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.ramp_mono,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.ramp_zero,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.ramp_one,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.ramp_nonneg,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.ramp_le_one,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.lift_hasDerivAt,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.lift_deriv,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.lift_contDiff,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.lift_zero,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.lift_nonneg,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.lift_mono,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.lift_convex,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.lift_le,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.lift_eq_of_two_le,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.lift_ge] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
