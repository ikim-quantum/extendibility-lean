import ExtendibilityPaper.Geometry.ConvolutionSecondDerivativeBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # A compactly supported smoothing of the maximum

The absolute value is convolved with the actual even normalized unit bump.
Consequently the regularization is exactly the maximum away from a strip of
width `η`, including its boundary. All derivative and order properties below
refer to this same concrete smooth function.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory ContinuousLinearMap
open scoped NNReal ContDiff

namespace ExtendibilityPaper.Geometry

/-- The fixed one-dimensional positive kernel used for rounding corners. -/
def smoothMaximumKernel : ContDiffBump (0 : ℝ) := convolutionUnitBump ℝ

/-- Smooth absolute value at physical scale `η`. -/
def smoothAbs (η : ℝ) : ℝ → ℝ :=
  scaledNormalizedConvolution smoothMaximumKernel η (fun x => |x|)

/-- An explicit smooth maximum; no choices of approximating functions occur. -/
def smoothMaximum (η a b : ℝ) : ℝ := (a + b + smoothAbs η (a - b)) / 2

private theorem abs_lipschitz : LipschitzWith 1 (fun x : ℝ => |x|) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y

theorem smoothAbs_contDiff (η : ℝ) : ContDiff ℝ ∞ (smoothAbs η) :=
  scaledNormalizedConvolution_contDiff _ η continuous_abs

theorem smoothAbs_lipschitz {η : ℝ} (hη : 0 < η) : LipschitzWith 1 (smoothAbs η) :=
  scaledNormalizedConvolution_lipschitz _ hη abs_lipschitz

theorem smoothAbs_integral {η : ℝ} (hη : 0 < η) (x : ℝ) :
    smoothAbs η x = ∫ t : ℝ, smoothMaximumKernel.normed volume t * |x - η * t| := by
  simpa only [smoothAbs, smul_eq_mul] using
    scaledNormalizedConvolution_integral smoothMaximumKernel hη (fun x : ℝ => |x|) x

private theorem integrable_kernel_mul (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun t => smoothMaximumKernel.normed volume t * f t) :=
  (smoothMaximumKernel.continuous_normed.mul hf).integrable_of_hasCompactSupport
    smoothMaximumKernel.hasCompactSupport_normed.mul_right

private theorem kernel_first_moment :
    (∫ t : ℝ, smoothMaximumKernel.normed volume t * t) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => smoothMaximumKernel.normed volume t * t) volume
  simp only [ContDiffBump.normed_neg, mul_neg, integral_neg] at h
  linarith

private theorem integral_kernel_affine (η x : ℝ) :
    (∫ t : ℝ, smoothMaximumKernel.normed volume t * (x - η * t)) = x := by
  have hfun : (fun t : ℝ => smoothMaximumKernel.normed volume t * (x - η * t)) =
      (fun t => smoothMaximumKernel.normed volume t * x -
        η * (smoothMaximumKernel.normed volume t * t)) := by funext t; ring
  rw [hfun, integral_sub (smoothMaximumKernel.integrable_normed.mul_const x)
    ((integrable_kernel_mul (fun t => t) continuous_id).const_mul η),
    integral_mul_const, integral_const_mul, smoothMaximumKernel.integral_normed,
    kernel_first_moment]
  ring

theorem smoothAbs_even {η : ℝ} (hη : 0 < η) (x : ℝ) :
    smoothAbs η (-x) = smoothAbs η x := by
  rw [smoothAbs_integral hη, smoothAbs_integral hη]
  rw [← integral_neg_eq_self (fun t : ℝ =>
    smoothMaximumKernel.normed volume t * |(-x) - η * t|)]
  apply integral_congr_ae
  filter_upwards with t
  rw [ContDiffBump.normed_neg]
  congr 1
  rw [show -x - η * -t = -(x - η*t) by ring, abs_neg]

theorem abs_le_smoothAbs {η : ℝ} (hη : 0 < η) (x : ℝ) : |x| ≤ smoothAbs η x := by
  rw [smoothAbs_integral hη]
  conv_lhs => rw [← integral_kernel_affine η x]
  simpa only [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (smoothMaximumKernel.nonneg_normed _)] using
    norm_integral_le_integral_norm
      (μ := volume) (fun t : ℝ => smoothMaximumKernel.normed volume t * (x - η * t))

theorem smoothAbs_le_abs_add {η : ℝ} (hη : 0 < η) (x : ℝ) :
    smoothAbs η x ≤ |x| + η := by
  have h := dist_scaledNormalizedConvolution_le smoothMaximumKernel hη abs_lipschitz x
  change dist (smoothAbs η x) |x| ≤ (1 : ℝ) * η * 1 at h
  rw [Real.dist_eq] at h
  have := (abs_le.mp (by simpa only [one_mul, mul_one] using h)).2
  linarith

theorem smoothAbs_eq_of_nonneg {η x : ℝ} (hη : 0 < η) (hx : η ≤ x) :
    smoothAbs η x = x := by
  rw [smoothAbs_integral hη]
  conv_rhs => rw [← integral_kernel_affine η x]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ ball (0 : ℝ) 1
  · have ht' : t < 1 := (abs_lt.mp (mem_ball_zero_iff.mp ht)).2
    rw [abs_of_nonneg (by nlinarith : 0 ≤ x - η * t)]
  · have hz : smoothMaximumKernel.normed volume t = 0 := by
      apply Function.notMem_support.mp
      simpa only [ContDiffBump.support_normed_eq, smoothMaximumKernel, convolutionUnitBump] using ht
    simp only [hz, zero_mul]

theorem smoothAbs_eq_abs {η x : ℝ} (hη : 0 < η) (hx : η ≤ |x|) :
    smoothAbs η x = |x| := by
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp] at hx ⊢
    exact smoothAbs_eq_of_nonneg hη hx
  · rw [abs_of_nonpos hn] at hx ⊢
    rw [← smoothAbs_even hη x]
    exact smoothAbs_eq_of_nonneg hη hx

theorem smoothMaximum_contDiff (η : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => smoothMaximum η p.1 p.2) :=
  ((contDiff_fst.add contDiff_snd).add
    ((smoothAbs_contDiff η).comp (contDiff_fst.sub contDiff_snd))).div_const 2

theorem smoothMaximum_symm {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    smoothMaximum η a b = smoothMaximum η b a := by
  unfold smoothMaximum
  rw [show b-a = -(a-b) by ring, smoothAbs_even hη]
  ring

theorem smoothMaximum_translate (η a b t : ℝ) :
    smoothMaximum η (a+t) (b+t) = smoothMaximum η a b + t := by
  unfold smoothMaximum
  rw [show a+t-(b+t) = a-b by ring]
  ring

theorem max_le_smoothMaximum {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    max a b ≤ smoothMaximum η a b := by
  have h := abs_le_smoothAbs hη (a-b)
  have hp := le_abs_self (a-b)
  have hn := neg_le_abs (a-b)
  unfold smoothMaximum
  exact max_le (by linarith) (by linarith)

theorem smoothMaximum_le_max_add {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    smoothMaximum η a b ≤ max a b + η/2 := by
  have h := smoothAbs_le_abs_add hη (a-b)
  unfold smoothMaximum
  rcases le_total b a with hba | hab
  · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)] at *
    linarith
  · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)] at *
    linarith

theorem smoothMaximum_eq_max {η a b : ℝ} (hη : 0 < η) (hab : η ≤ |a-b|) :
    smoothMaximum η a b = max a b := by
  unfold smoothMaximum
  rw [smoothAbs_eq_abs hη hab]
  rcases le_total b a with hba | hab
  · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring
  · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring

theorem smoothMaximum_eq_left {η a b : ℝ} (hη : 0 < η) (hab : η ≤ a-b) :
    smoothMaximum η a b = a := by
  unfold smoothMaximum
  rw [smoothAbs_eq_of_nonneg hη hab]
  ring

theorem smoothMaximum_eq_right {η a b : ℝ} (hη : 0 < η) (hab : η ≤ b-a) :
    smoothMaximum η a b = b := by
  rw [smoothMaximum_symm hη]
  exact smoothMaximum_eq_left hη hab

theorem smoothMaximum_monotone_left {η : ℝ} (hη : 0 < η) (b : ℝ) :
    Monotone (fun a => smoothMaximum η a b) := by
  intro a c hac
  have h := (smoothAbs_lipschitz hη).dist_le_mul (a-b) (c-b)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right] at h
  rw [abs_of_nonpos (sub_nonpos.mpr hac)] at h
  have he := (abs_le.mp h).2
  unfold smoothMaximum
  linarith

theorem smoothMaximum_monotone_right {η : ℝ} (hη : 0 < η) (a : ℝ) :
    Monotone (smoothMaximum η a) := by
  intro b c hbc
  simpa only [smoothMaximum_symm hη a] using smoothMaximum_monotone_left hη a hbc

/-- The exact fixed kernel coefficient in all derivative estimates. -/
def smoothMaximumDerivativeConstant : ℝ≥0 := kernelDerivativeMass smoothMaximumKernel

theorem smoothAbs_fderiv_lipschitz {η : ℝ} (hη : 0 < η) :
    LipschitzWith (smoothMaximumDerivativeConstant / ⟨η, hη.le⟩)
      (fderiv ℝ (smoothAbs η)) := by
  simpa only [smoothAbs, smoothMaximumDerivativeConstant, one_mul] using
    fderiv_scaledNormalizedConvolution_lipschitz smoothMaximumKernel hη abs_lipschitz

theorem smoothAbs_deriv_lipschitz {η : ℝ} (hη : 0 < η) :
    LipschitzWith (smoothMaximumDerivativeConstant / ⟨η, hη.le⟩)
      (deriv (smoothAbs η)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he := (fderiv ℝ (smoothAbs η) x - fderiv ℝ (smoothAbs η) y).le_opNorm (1 : ℝ)
  simp only [sub_apply, fderiv_apply_one_eq_deriv,
    norm_one, mul_one] at he
  exact he.trans (by simpa only [dist_eq_norm] using
    (smoothAbs_fderiv_lipschitz hη).dist_le_mul x y)

theorem abs_smoothAbs_deriv_le_one {η : ℝ} (hη : 0 < η) (x : ℝ) :
    |deriv (smoothAbs η) x| ≤ 1 :=
  norm_deriv_le_of_lipschitz (smoothAbs_lipschitz hη)

/-- The two actual derivative weights, rather than independent data. -/
def smoothMaximumLeftWeight (η a b : ℝ) : ℝ := (1 + deriv (smoothAbs η) (a-b))/2
def smoothMaximumRightWeight (η a b : ℝ) : ℝ := (1 - deriv (smoothAbs η) (a-b))/2

theorem smoothMaximum_weights {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    0 ≤ smoothMaximumLeftWeight η a b ∧ smoothMaximumLeftWeight η a b ≤ 1 ∧
      0 ≤ smoothMaximumRightWeight η a b ∧ smoothMaximumRightWeight η a b ≤ 1 ∧
      smoothMaximumLeftWeight η a b + smoothMaximumRightWeight η a b = 1 := by
  have h := abs_le.mp (abs_smoothAbs_deriv_le_one hη (a-b))
  unfold smoothMaximumLeftWeight smoothMaximumRightWeight
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · ring

theorem smoothMaximum_hasDerivAt_left (η a b : ℝ) :
    HasDerivAt (fun x => smoothMaximum η x b) (smoothMaximumLeftWeight η a b) a := by
  have hs := ((smoothAbs_contDiff η).differentiable (by simp) (a-b)).hasDerivAt
  simpa [smoothMaximum, smoothMaximumLeftWeight, Function.comp_def] using
    (((hasDerivAt_id a).add_const b).add
      (hs.comp a ((hasDerivAt_id a).sub_const b))).div_const 2

theorem smoothMaximum_hasDerivAt_right (η a b : ℝ) :
    HasDerivAt (smoothMaximum η a) (smoothMaximumRightWeight η a b) b := by
  change HasDerivAt (fun x => (a+x+smoothAbs η (a-x))/2)
    (smoothMaximumRightWeight η a b) b
  have hs := ((smoothAbs_contDiff η).differentiable (by simp) (a-b)).hasDerivAt
  simpa [smoothMaximum, smoothMaximumRightWeight, Function.comp_def, sub_eq_add_neg] using
    (((hasDerivAt_id b).const_add a).add
      (hs.comp b ((hasDerivAt_id b).const_sub a))).div_const 2

/-- The full derivative is the convex combination of the two coordinate
projections, with the weights just proved nonnegative and summing to one. -/
theorem smoothMaximum_hasFDerivAt (η : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => smoothMaximum η z.1 z.2)
      (smoothMaximumLeftWeight η p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        smoothMaximumRightWeight η p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hs := ((smoothAbs_contDiff η).differentiable (by simp) (p.1-p.2)).hasFDerivAt
  have h := ((hasFDerivAt_fst (p := p)).add (hasFDerivAt_snd (p := p))).add
    (hs.comp p ((hasFDerivAt_fst (p := p)).sub (hasFDerivAt_snd (p := p))))
  have hfun : (fun z : ℝ × ℝ => smoothMaximum η z.1 z.2) =
      (1/2 : ℝ) • (Prod.fst + Prod.snd + smoothAbs η ∘ (Prod.fst - Prod.snd)) := by
    funext z
    change (z.1+z.2+smoothAbs η (z.1-z.2))/2 = (1/2)*(z.1+z.2+smoothAbs η (z.1-z.2))
    ring
  have hderiv : smoothMaximumLeftWeight η p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      smoothMaximumRightWeight η p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ =
      (1/2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ +
        (fderiv ℝ (smoothAbs η) (p.1-p.2)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    apply ContinuousLinearMap.ext
    intro z
    change ((1+deriv (smoothAbs η) (p.1-p.2))/2)*z.1 +
      ((1-deriv (smoothAbs η) (p.1-p.2))/2)*z.2 =
      (1/2)*(z.1+z.2+fderiv ℝ (smoothAbs η) (p.1-p.2) (z.1-z.2))
    rw [fderiv_eq_deriv_mul]
    ring
  rw [hfun, hderiv]
  exact h.const_smul (1/2 : ℝ)

theorem smoothMaximum_fderiv_apply (η : ℝ) (p z : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => smoothMaximum η q.1 q.2) p z =
      smoothMaximumLeftWeight η p.1 p.2 * z.1 +
        smoothMaximumRightWeight η p.1 p.2 * z.2 := by
  rw [(smoothMaximum_hasFDerivAt η p).fderiv]
  rfl

/-- Uniform Lipschitz control of the full derivative, in the ordinary
maximum norm on the pair of inputs. The constant is fixed before `η`. -/
theorem smoothMaximum_fderiv_lipschitz {η : ℝ} (hη : 0 < η) :
    LipschitzWith (2 * smoothMaximumDerivativeConstant / ⟨η, hη.le⟩)
      (fderiv ℝ (fun p : ℝ × ℝ => smoothMaximum η p.1 p.2)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  let D := fderiv ℝ (fun p : ℝ × ℝ => smoothMaximum η p.1 p.2)
  let d := deriv (smoothAbs η)
  have hnorm : ‖D p - D q‖ ≤ |d (p.1-p.2) - d (q.1-q.2)| := by
    apply opNorm_le_bound _ (abs_nonneg _)
    intro z
    have he : (D p - D q) z =
        (d (p.1-p.2) - d (q.1-q.2)) * (z.1-z.2) / 2 := by
      simp only [D, sub_apply, smoothMaximum_fderiv_apply,
        smoothMaximumLeftWeight, smoothMaximumRightWeight, d]
      ring
    rw [he, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hz : |z.1-z.2| ≤ 2*‖z‖ := by
      have h := norm_sub_le z.1 z.2
      have h₁ := norm_fst_le z
      have h₂ := norm_snd_le z
      simpa only [Real.norm_eq_abs] using (h.trans (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hz (abs_nonneg (d (p.1-p.2) - d (q.1-q.2)))
    linarith
  have hdiff : |(p.1-p.2) - (q.1-q.2)| ≤ 2 * dist p q := by
    have h := norm_sub_le (p.1-q.1) (p.2-q.2)
    have h₁ := norm_fst_le (p-q)
    have h₂ := norm_snd_le (p-q)
    rw [dist_eq_norm]
    rw [show p.1-p.2-(q.1-q.2) = (p.1-q.1)-(p.2-q.2) by ring]
    change ‖(p.1-q.1)-(p.2-q.2)‖ ≤ _
    change ‖p.1-q.1‖ ≤ ‖p-q‖ at h₁
    change ‖p.2-q.2‖ ≤ ‖p-q‖ at h₂
    linarith
  have hd := (smoothAbs_deriv_lipschitz hη).dist_le_mul (p.1-p.2) (q.1-q.2)
  simp only [Real.dist_eq, NNReal.coe_div] at hd
  have hm := mul_le_mul_of_nonneg_left hdiff
    (div_nonneg smoothMaximumDerivativeConstant.coe_nonneg hη.le)
  change dist (D p) (D q) ≤ _
  rw [dist_eq_norm]
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat]
  change |d (p.1-p.2)-d (q.1-q.2)| ≤
    (smoothMaximumDerivativeConstant : ℝ)/η * |(p.1-p.2)-(q.1-q.2)| at hd
  calc
    ‖D p-D q‖ ≤ |d (p.1-p.2)-d (q.1-q.2)| := hnorm
    _ ≤ (smoothMaximumDerivativeConstant : ℝ)/η * |(p.1-p.2)-(q.1-q.2)| := hd
    _ ≤ (smoothMaximumDerivativeConstant : ℝ)/η * (2*dist p q) := hm
    _ = 2*(smoothMaximumDerivativeConstant : ℝ)/η * dist p q := by ring

theorem smoothMaximum_second_fderiv_bound {η : ℝ} (hη : 0 < η) (p : ℝ × ℝ) :
    ‖fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => smoothMaximum η q.1 q.2)) p‖ ≤
      2*(smoothMaximumDerivativeConstant : ℝ)/η :=
  norm_fderiv_le_of_lipschitz ℝ (smoothMaximum_fderiv_lipschitz hη)

/-- Derivatives also agree at the boundary of the untouched region. -/
theorem smoothAbs_deriv_eq_one {η x : ℝ} (hη : 0 < η) (hx : η ≤ x) :
    deriv (smoothAbs η) x = 1 := by
  have hmin : IsLocalMin (fun y => smoothAbs η y-y) x := by
    apply Filter.Eventually.of_forall
    intro y
    change smoothAbs η x-x ≤ smoothAbs η y-y
    rw [smoothAbs_eq_of_nonneg hη hx, sub_self]
    exact sub_nonneg.mpr ((le_abs_self y).trans (abs_le_smoothAbs hη y))
  have hd := (((smoothAbs_contDiff η).differentiable (by simp) x).hasDerivAt.sub
    (hasDerivAt_id x)).deriv
  change deriv (fun y => smoothAbs η y-y) x = deriv (smoothAbs η) x-1 at hd
  rw [hmin.deriv_eq_zero] at hd
  linarith

theorem smoothAbs_deriv_eq_neg_one {η x : ℝ} (hη : 0 < η) (hx : η ≤ -x) :
    deriv (smoothAbs η) x = -1 := by
  have he : smoothAbs η x = -x := by
    rw [← smoothAbs_even hη x]
    exact smoothAbs_eq_of_nonneg hη hx
  have hmin : IsLocalMin (fun y => smoothAbs η y+y) x := by
    apply Filter.Eventually.of_forall
    intro y
    change smoothAbs η x+x ≤ smoothAbs η y+y
    rw [he, neg_add_cancel]
    have := (neg_le_abs y).trans (abs_le_smoothAbs hη y)
    linarith
  have hd := (((smoothAbs_contDiff η).differentiable (by simp) x).hasDerivAt.add
    (hasDerivAt_id x)).deriv
  change deriv (fun y => smoothAbs η y+y) x = deriv (smoothAbs η) x+1 at hd
  rw [hmin.deriv_eq_zero] at hd
  linarith

theorem smoothMaximum_weights_of_left {η a b : ℝ} (hη : 0 < η) (hab : η ≤ a-b) :
    smoothMaximumLeftWeight η a b = 1 ∧ smoothMaximumRightWeight η a b = 0 := by
  simp [smoothMaximumLeftWeight, smoothMaximumRightWeight, smoothAbs_deriv_eq_one hη hab]

theorem smoothMaximum_weights_of_right {η a b : ℝ} (hη : 0 < η) (hab : η ≤ b-a) :
    smoothMaximumLeftWeight η a b = 0 ∧ smoothMaximumRightWeight η a b = 1 := by
  have hd := smoothAbs_deriv_eq_neg_one hη (by linarith : η ≤ -(a-b))
  simp [smoothMaximumLeftWeight, smoothMaximumRightWeight, hd]

theorem smoothMaximum_hasFDerivAt_of_left {η : ℝ} (hη : 0 < η) (p : ℝ × ℝ)
    (hp : η ≤ p.1-p.2) :
    HasFDerivAt (fun z : ℝ × ℝ => smoothMaximum η z.1 z.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  have hw := smoothMaximum_weights_of_left hη hp
  simpa only [hw.1, hw.2, one_smul, zero_smul, add_zero] using smoothMaximum_hasFDerivAt η p

theorem smoothMaximum_hasFDerivAt_of_right {η : ℝ} (hη : 0 < η) (p : ℝ × ℝ)
    (hp : η ≤ p.2-p.1) :
    HasFDerivAt (fun z : ℝ × ℝ => smoothMaximum η z.1 z.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hw := smoothMaximum_weights_of_right hη hp
  simpa only [hw.1, hw.2, one_smul, zero_smul, zero_add] using smoothMaximum_hasFDerivAt η p

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.smoothAbs_contDiff,
      ``ExtendibilityPaper.Geometry.smoothAbs_lipschitz,
      ``ExtendibilityPaper.Geometry.smoothAbs_even,
      ``ExtendibilityPaper.Geometry.abs_le_smoothAbs,
      ``ExtendibilityPaper.Geometry.smoothAbs_le_abs_add,
      ``ExtendibilityPaper.Geometry.smoothAbs_eq_abs,
      ``ExtendibilityPaper.Geometry.smoothMaximum_contDiff,
      ``ExtendibilityPaper.Geometry.smoothMaximum_symm,
      ``ExtendibilityPaper.Geometry.smoothMaximum_translate,
      ``ExtendibilityPaper.Geometry.max_le_smoothMaximum,
      ``ExtendibilityPaper.Geometry.smoothMaximum_le_max_add,
      ``ExtendibilityPaper.Geometry.smoothMaximum_eq_max,
      ``ExtendibilityPaper.Geometry.smoothMaximum_eq_left,
      ``ExtendibilityPaper.Geometry.smoothMaximum_eq_right,
      ``ExtendibilityPaper.Geometry.smoothMaximum_monotone_left,
      ``ExtendibilityPaper.Geometry.smoothMaximum_monotone_right,
      ``ExtendibilityPaper.Geometry.smoothAbs_deriv_lipschitz,
      ``ExtendibilityPaper.Geometry.smoothMaximum_weights,
      ``ExtendibilityPaper.Geometry.smoothMaximum_hasDerivAt_left,
      ``ExtendibilityPaper.Geometry.smoothMaximum_hasDerivAt_right,
      ``ExtendibilityPaper.Geometry.smoothMaximum_hasFDerivAt,
      ``ExtendibilityPaper.Geometry.smoothMaximum_fderiv_apply,
      ``ExtendibilityPaper.Geometry.smoothMaximum_fderiv_lipschitz,
      ``ExtendibilityPaper.Geometry.smoothMaximum_second_fderiv_bound,
      ``ExtendibilityPaper.Geometry.smoothMaximum_weights_of_left,
      ``ExtendibilityPaper.Geometry.smoothMaximum_weights_of_right,
      ``ExtendibilityPaper.Geometry.smoothMaximum_hasFDerivAt_of_left,
      ``ExtendibilityPaper.Geometry.smoothMaximum_hasFDerivAt_of_right] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
