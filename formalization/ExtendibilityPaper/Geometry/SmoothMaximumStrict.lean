import ExtendibilityPaper.Geometry.SmoothMaximum

/-! # Strict positivity in the rounded maximum strip

The normalized kernel is strictly positive throughout its open support.
Integrating the genuine sign-flip remainder makes the smoothed absolute
value strictly larger than the absolute value in the smoothing strip.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory

namespace ExtendibilityPaper.Geometry

theorem smoothMaximumKernel_pos {t : ℝ} (ht : |t| < 1) :
    0 < smoothMaximumKernel.normed volume t := by
  apply lt_of_le_of_ne (smoothMaximumKernel.nonneg_normed t)
  symm
  apply Function.mem_support.mp
  rw [smoothMaximumKernel.support_normed_eq]
  exact mem_ball_zero_iff.mpr ht

private theorem integrable_kernel_times (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun t => smoothMaximumKernel.normed volume t * f t) :=
  (smoothMaximumKernel.continuous_normed.mul hf).integrable_of_hasCompactSupport
    smoothMaximumKernel.hasCompactSupport_normed.mul_right

private theorem kernel_moment_zero :
    (∫ t : ℝ, smoothMaximumKernel.normed volume t * t) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => smoothMaximumKernel.normed volume t * t) volume
  simp only [ContDiffBump.normed_neg, mul_neg, integral_neg] at h
  linarith

private theorem kernel_affine_integral (η x : ℝ) :
    (∫ t : ℝ, smoothMaximumKernel.normed volume t * (x-η*t)) = x := by
  have he : (fun t : ℝ => smoothMaximumKernel.normed volume t * (x-η*t)) =
      (fun t => smoothMaximumKernel.normed volume t*x -
        η*(smoothMaximumKernel.normed volume t*t)) := by funext t; ring
  rw [he, integral_sub (smoothMaximumKernel.integrable_normed.mul_const x)
    ((integrable_kernel_times (fun t => t) continuous_id).const_mul η),
    integral_mul_const, integral_const_mul, smoothMaximumKernel.integral_normed, kernel_moment_zero]
  ring

theorem lt_smoothAbs_of_nonneg {η x : ℝ} (hη : 0 < η) (hx₀ : 0 ≤ x) (hx : x < η) :
    x < smoothAbs η x := by
  let t₀ := (x/η+1)/2
  have hratio : 0 ≤ x/η := div_nonneg hx₀ hη.le
  have hratio' : x/η < 1 := (div_lt_one hη).mpr hx
  have ht : |t₀| < 1 := abs_lt.mpr ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hflip : x-η*t₀ < 0 := by
    have he : η*t₀ = (x+η)/2 := by dsimp [t₀]; field_simp
    rw [he]
    linarith
  let f : ℝ → ℝ := fun t => smoothMaximumKernel.normed volume t * (|x-η*t|-(x-η*t))
  have hcont : Continuous f := smoothMaximumKernel.continuous_normed.mul
    (((continuous_const.sub (continuous_const.mul continuous_id)).abs).sub
      (continuous_const.sub (continuous_const.mul continuous_id)))
  have hcompact : HasCompactSupport f := smoothMaximumKernel.hasCompactSupport_normed.mul_right
  have hnonneg : 0 ≤ f := fun t =>
    mul_nonneg (smoothMaximumKernel.nonneg_normed t) (sub_nonneg.mpr (le_abs_self _))
  have hpos : 0 < f t₀ := by
    dsimp [f]
    rw [abs_of_neg hflip]
    exact mul_pos (smoothMaximumKernel_pos ht) (by linarith)
  have hi : 0 < ∫ t : ℝ, f t :=
    hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcompact hnonneg hpos.ne'
  have hfi : (∫ t : ℝ, f t) = smoothAbs η x-x := by
    have he : f = fun t => smoothMaximumKernel.normed volume t*|x-η*t| -
        smoothMaximumKernel.normed volume t*(x-η*t) := by funext t; dsimp [f]; ring
    have h₁ : Integrable (fun t : ℝ => smoothMaximumKernel.normed volume t * |x-η*t|) :=
      integrable_kernel_times (fun t => |x-η*t|) (by fun_prop)
    have h₂ : Integrable (fun t : ℝ => smoothMaximumKernel.normed volume t * (x-η*t)) :=
      integrable_kernel_times (fun t => x-η*t) (by fun_prop)
    rw [he, integral_sub h₁ h₂,
      ← smoothAbs_integral hη x, kernel_affine_integral]
  rw [hfi] at hi
  linarith

/-- Strict inequality holds throughout the open smoothing strip, including
its center; equality outside was proved for the same actual convolution. -/
theorem abs_lt_smoothAbs {η x : ℝ} (hη : 0 < η) (hx : |x| < η) :
    |x| < smoothAbs η x := by
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp] at hx ⊢
    exact lt_smoothAbs_of_nonneg hη hp hx
  · rw [abs_of_nonpos hn] at hx ⊢
    rw [← smoothAbs_even hη x]
    exact lt_smoothAbs_of_nonneg hη (neg_nonneg.mpr hn) hx

theorem max_lt_smoothMaximum {η a b : ℝ} (hη : 0 < η) (hab : |a-b| < η) :
    max a b < smoothMaximum η a b := by
  have h := abs_lt_smoothAbs hη hab
  unfold smoothMaximum
  rcases le_total b a with hba | hab
  · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)] at *
    linarith
  · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)] at *
    linarith

theorem smoothMaximum_zero_pos {η w : ℝ} (hη : 0 < η) (hw : -η < w) :
    0 < smoothMaximum η 0 w := by
  by_cases hp : 0 < w
  · exact hp.trans_le ((le_max_right 0 w).trans (max_le_smoothMaximum hη 0 w))
  · have hs : |0-w| < η := by rw [zero_sub, abs_neg, abs_of_nonpos (le_of_not_gt hp)]; linarith
    exact (le_max_left 0 w).trans_lt (max_lt_smoothMaximum hη hs)

/-- The zero plateau ends at the exact closed threshold `-η`. -/
theorem smoothMaximum_zero_eq_zero_iff {η w : ℝ} (hη : 0 < η) :
    smoothMaximum η 0 w = 0 ↔ w ≤ -η := by
  constructor
  · intro he
    by_contra hn
    have hp := smoothMaximum_zero_pos hη (lt_of_not_ge hn)
    rw [he] at hp
    exact lt_irrefl 0 hp
  · intro hw
    exact smoothMaximum_eq_left hη (by linarith)

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.smoothMaximumKernel_pos,
      ``ExtendibilityPaper.Geometry.lt_smoothAbs_of_nonneg,
      ``ExtendibilityPaper.Geometry.abs_lt_smoothAbs,
      ``ExtendibilityPaper.Geometry.max_lt_smoothMaximum,
      ``ExtendibilityPaper.Geometry.smoothMaximum_zero_pos,
      ``ExtendibilityPaper.Geometry.smoothMaximum_zero_eq_zero_iff] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
