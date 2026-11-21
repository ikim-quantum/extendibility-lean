import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth maximum and minimum with explicit constants

`smoothMax ε u v` is `C∞`, equals `max u v` whenever `|u-v| ≥ ε`, and lies
between `max u v` and `max u v + ε` in the transition strip. Its two partial
derivatives are `smoothMaxWeight ε u v` and `1 - smoothMaxWeight ε u v`; the
weight lies in `[0,1]` and is Lipschitz with constant `4/ε` in each argument.
`smoothMin` is obtained by reflection. The constant four comes from the
elementary bound `e²/2 < 4` for the standard smooth transition.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology

namespace ExtendibilityPaper.SectionNine.StandardMerging

/-! ### The standard transition has slope at most `15/2` -/

private def glueSlope (x : ℝ) : ℝ := x⁻¹ ^ 2 * expNegInvGlue x

private theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (glueSlope x) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  simpa [glueSlope] using h

private theorem glueSlope_nonneg (x : ℝ) : 0 ≤ glueSlope x :=
  mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg x)

private theorem glueSlope_le_one (x : ℝ) : glueSlope x ≤ 1 := by
  rcases le_or_gt x 0 with hx | hx
  · simp [glueSlope, expNegInvGlue.zero_of_nonpos hx]
  · have hy : 0 < x⁻¹ := inv_pos.mpr hx
    have hglue : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.mpr hx]
    have hhalf := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x⁻¹ / 2 by positivity)
    have hsq : x⁻¹ ^ 2 ≤ Real.exp x⁻¹ := by
      have hsplit : Real.exp x⁻¹ = Real.exp (x⁻¹ / 2) * Real.exp (x⁻¹ / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hlow : x⁻¹ ≤ Real.exp (x⁻¹ / 2) := by nlinarith [sq_nonneg (x⁻¹ - 2)]
      nlinarith
    rw [glueSlope, hglue, Real.exp_neg]
    rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hsq

private theorem exp_neg_two_le_denom (x : ℝ) :
    Real.exp (-2) ≤ expNegInvGlue x + expNegInvGlue (1 - x) := by
  have hhalf : expNegInvGlue (1/2) = Real.exp (-2) := by
    simp [expNegInvGlue]
  rcases le_total (1/2) x with hx | hx
  · have := expNegInvGlue.monotone hx
    linarith [expNegInvGlue.nonneg (1 - x)]
  · have := expNegInvGlue.monotone (show (1:ℝ)/2 ≤ 1 - x by linarith)
    linarith [expNegInvGlue.nonneg x]

private def transitionSlope (x : ℝ) : ℝ :=
  (glueSlope x * expNegInvGlue (1 - x) + expNegInvGlue x * glueSlope (1 - x)) /
    (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2

private theorem hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt Real.smoothTransition (transitionSlope x) x := by
  have hnum := hasDerivAt_expNegInvGlue x
  have hrefl : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y)) (-glueSlope (1 - x)) x := by
    have h := (hasDerivAt_expNegInvGlue (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
    simpa [Function.comp_def] using h
  have h := hnum.div (hnum.add hrefl) (Real.smoothTransition.pos_denom x).ne'
  have heq : transitionSlope x =
      (glueSlope x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
        expNegInvGlue x * (glueSlope x + -glueSlope (1 - x))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 := by
    rw [transitionSlope]; congr 1; ring
  rw [heq]
  exact h

private theorem transitionSlope_bounds (x : ℝ) :
    0 ≤ transitionSlope x ∧ transitionSlope x ≤ 15/2 := by
  have hpos := Real.smoothTransition.pos_denom x
  have hlow := exp_neg_two_le_denom x
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg (glueSlope_nonneg _) (expNegInvGlue.nonneg _))
      (mul_nonneg (expNegInvGlue.nonneg _) (glueSlope_nonneg _))) (sq_nonneg _)
  · have hnum : glueSlope x * expNegInvGlue (1 - x) + expNegInvGlue x * glueSlope (1 - x) ≤
        expNegInvGlue x + expNegInvGlue (1 - x) := by
      nlinarith [mul_le_mul_of_nonneg_right (glueSlope_le_one x) (expNegInvGlue.nonneg (1 - x)),
        mul_le_mul_of_nonneg_left (glueSlope_le_one (1 - x)) (expNegInvGlue.nonneg x)]
    have hexp : (2:ℝ)/15 ≤ Real.exp (-2) := by
      have he := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hlt : Real.exp 2 ≤ 15/2 := by rw [h2]; nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 2)]
      linarith
    rw [transitionSlope, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr (hlow.trans' hexp))]

/-! ### The step and its primitive -/

/-- A smooth monotone step, zero on `(-∞,-1]` and one on `[1,∞)`. -/
def softStep (t : ℝ) : ℝ := Real.smoothTransition ((t + 1) / 2)

theorem softStep_nonneg (t : ℝ) : 0 ≤ softStep t := Real.smoothTransition.nonneg _

theorem softStep_le_one (t : ℝ) : softStep t ≤ 1 := Real.smoothTransition.le_one _

theorem softStep_of_le {t : ℝ} (ht : t ≤ -1) : softStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem softStep_of_ge {t : ℝ} (ht : 1 ≤ t) : softStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step is symmetric about the value one half. -/
theorem softStep_add_neg (t : ℝ) : softStep t + softStep (-t) = 1 := by
  have hpos := Real.smoothTransition.pos_denom ((t + 1) / 2)
  have harg : (-t + 1) / 2 = 1 - (t + 1) / 2 := by ring
  rw [softStep, softStep, harg, Real.smoothTransition, Real.smoothTransition]
  have hsub : 1 - (1 - (t + 1) / 2) = (t + 1) / 2 := by ring
  rw [hsub, add_comm (expNegInvGlue (1 - (t + 1) / 2)), ← add_div, div_self hpos.ne']

theorem contDiff_softStep : ContDiff ℝ ∞ softStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

theorem continuous_softStep : Continuous softStep := contDiff_softStep.continuous

theorem monotone_softStep : Monotone softStep := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

/-- The explicit Lipschitz constant of the step. -/
theorem abs_softStep_sub_le (t t' : ℝ) : |softStep t - softStep t'| ≤ 4 * |t - t'| := by
  have hlip : ∀ x y : ℝ, ‖Real.smoothTransition y - Real.smoothTransition x‖ ≤ 15/2 * ‖y - x‖ := by
    intro x y
    apply Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun z _ => (hasDerivAt_smoothTransition z).differentiableAt) _ convex_univ trivial trivial
    intro z _
    rw [(hasDerivAt_smoothTransition z).deriv, Real.norm_of_nonneg (transitionSlope_bounds z).1]
    exact (transitionSlope_bounds z).2
  have h := hlip ((t' + 1) / 2) ((t + 1) / 2)
  have harg : (t + 1) / 2 - (t' + 1) / 2 = (t - t') / 2 := by ring
  rw [harg, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  change |Real.smoothTransition ((t + 1) / 2) - Real.smoothTransition ((t' + 1) / 2)| ≤ _
  linarith [abs_nonneg (t - t')]

/-- The primitive of the step: a smooth version of the positive part. -/
def softPlus (t : ℝ) : ℝ := ∫ s in (-1:ℝ)..t, softStep s

theorem hasDerivAt_softPlus (t : ℝ) : HasDerivAt softPlus (softStep t) t :=
  (continuous_softStep.integral_hasStrictDerivAt (-1) t).hasDerivAt

theorem differentiable_softPlus : Differentiable ℝ softPlus := fun t =>
  (hasDerivAt_softPlus t).differentiableAt

theorem deriv_softPlus : deriv softPlus = softStep :=
  funext fun t => (hasDerivAt_softPlus t).deriv

theorem contDiff_softPlus : ContDiff ℝ ∞ softPlus :=
  contDiff_infty_iff_deriv.mpr ⟨differentiable_softPlus, deriv_softPlus ▸ contDiff_softStep⟩

theorem softPlus_of_le {t : ℝ} (ht : t ≤ -1) : softPlus t = 0 := by
  have hzero : EqOn softStep (fun _ => (0:ℝ)) (uIcc (-1) t) := by
    intro r hr
    rw [uIcc_of_ge ht] at hr
    exact softStep_of_le hr.2
  rw [softPlus, intervalIntegral.integral_congr hzero, intervalIntegral.integral_const, smul_zero]

private theorem softPlus_one : softPlus 1 = 1 := by
  have hint : IntervalIntegrable softStep volume (-1) 1 := continuous_softStep.intervalIntegrable _ _
  have hneg : IntervalIntegrable (fun r => softStep (-r)) volume (-1) 1 :=
    (continuous_softStep.comp continuous_neg).intervalIntegrable _ _
  have hflip : (∫ r in (-1:ℝ)..1, softStep (-r)) = ∫ r in (-1:ℝ)..1, softStep r := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hsum : (∫ r in (-1:ℝ)..1, softStep r) + ∫ r in (-1:ℝ)..1, softStep (-r) = 2 := by
    rw [← intervalIntegral.integral_add hint hneg]
    simp only [softStep_add_neg, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hflip] at hsum
  change (∫ r in (-1:ℝ)..1, softStep r) = 1
  linarith

theorem softPlus_of_ge {t : ℝ} (ht : 1 ≤ t) : softPlus t = t := by
  have hone : EqOn softStep (fun _ => (1:ℝ)) (uIcc 1 t) := by
    intro r hr
    rw [uIcc_of_le ht] at hr
    exact softStep_of_ge hr.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_softStep.intervalIntegrable (μ := volume) (-1) 1)
    (continuous_softStep.intervalIntegrable (μ := volume) 1 t)
  have hleft : (∫ r in (-1:ℝ)..1, softStep r) = 1 := softPlus_one
  rw [hleft, intervalIntegral.integral_congr hone, intervalIntegral.integral_const, smul_eq_mul,
    mul_one] at hsplit
  change (∫ r in (-1:ℝ)..t, softStep r) = t
  linarith

theorem monotone_softPlus : Monotone softPlus :=
  monotone_of_deriv_nonneg differentiable_softPlus fun t => by
    rw [deriv_softPlus]; exact softStep_nonneg t

theorem softPlus_nonneg (t : ℝ) : 0 ≤ softPlus t := by
  rcases le_total t (-1) with ht | ht
  · rw [softPlus_of_le ht]
  · exact (softPlus_of_le le_rfl).symm.le.trans (monotone_softPlus ht)

theorem le_softPlus (t : ℝ) : t ≤ softPlus t := by
  rcases le_total 1 t with ht | ht
  · rw [softPlus_of_ge ht]
  · have hanti : Antitone (fun r => softPlus r - r) := by
      apply antitone_of_deriv_nonpos (differentiable_softPlus.sub differentiable_id)
      intro r
      rw [((hasDerivAt_softPlus r).sub (hasDerivAt_id r)).deriv]
      linarith [softStep_le_one r]
    have h := hanti ht
    simp only [softPlus_of_ge le_rfl, sub_self] at h
    linarith

theorem softPlus_le_one {t : ℝ} (ht : t ≤ 1) : softPlus t ≤ 1 :=
  (monotone_softPlus ht).trans (softPlus_of_ge le_rfl).le

/-! ### The smooth maximum -/

/-- The regularized maximum at transition width `ε`. -/
def smoothMax (ε u v : ℝ) : ℝ := v + ε * softPlus ((u - v) / ε)

/-- The derivative weight of the first argument. The second has the
complementary weight. -/
def smoothMaxWeight (ε u v : ℝ) : ℝ := softStep ((u - v) / ε)

theorem smoothMaxWeight_nonneg (ε u v : ℝ) : 0 ≤ smoothMaxWeight ε u v := softStep_nonneg _

theorem smoothMaxWeight_le_one (ε u v : ℝ) : smoothMaxWeight ε u v ≤ 1 := softStep_le_one _

theorem smoothMax_of_le {ε u v : ℝ} (hε : 0 < ε) (h : v + ε ≤ u) : smoothMax ε u v = u := by
  rw [smoothMax, softPlus_of_ge ((one_le_div hε).mpr (by linarith))]
  field_simp
  ring

theorem smoothMax_of_ge {ε u v : ℝ} (hε : 0 < ε) (h : u + ε ≤ v) : smoothMax ε u v = v := by
  rw [smoothMax, softPlus_of_le ((div_le_iff₀ hε).mpr (by linarith)), mul_zero, add_zero]

theorem smoothMaxWeight_of_le {ε u v : ℝ} (hε : 0 < ε) (h : v + ε ≤ u) :
    smoothMaxWeight ε u v = 1 :=
  softStep_of_ge ((one_le_div hε).mpr (by linarith))

theorem smoothMaxWeight_of_ge {ε u v : ℝ} (hε : 0 < ε) (h : u + ε ≤ v) :
    smoothMaxWeight ε u v = 0 :=
  softStep_of_le ((div_le_iff₀ hε).mpr (by linarith))

theorem le_smoothMax_right {ε : ℝ} (hε : 0 < ε) (u v : ℝ) : v ≤ smoothMax ε u v := by
  rw [smoothMax]
  nlinarith [mul_nonneg hε.le (softPlus_nonneg ((u - v) / ε))]

theorem le_smoothMax_left {ε : ℝ} (hε : 0 < ε) (u v : ℝ) : u ≤ smoothMax ε u v := by
  rw [smoothMax]
  have h := mul_le_mul_of_nonneg_left (le_softPlus ((u - v) / ε)) hε.le
  rw [mul_div_cancel₀ _ hε.ne'] at h
  linarith

/-- In the transition strip the regularization exceeds the second branch by
at most the width. -/
theorem smoothMax_le_add {ε u v : ℝ} (hε : 0 < ε) (h : u ≤ v + ε) : smoothMax ε u v ≤ v + ε := by
  rw [smoothMax]
  have h1 := softPlus_le_one ((div_le_one hε).mpr (show u - v ≤ ε by linarith))
  nlinarith

theorem contDiff_smoothMax (ε : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => smoothMax ε p.1 p.2) :=
  contDiff_snd.add (contDiff_const.mul
    (contDiff_softPlus.comp ((contDiff_fst.sub contDiff_snd).div_const ε)))

/-- The differential of the regularized maximum of two functions is the
convex combination of their differentials with the weights above. -/
theorem hasFDerivAt_smoothMax_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (hε : ε ≠ 0) {u v : E → ℝ} {u' v' : E →L[ℝ] ℝ} {x : E}
    (hu : HasFDerivAt u u' x) (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun z => smoothMax ε (u z) (v z))
      (smoothMaxWeight ε (u x) (v x) • u' + (1 - smoothMaxWeight ε (u x) (v x)) • v') x := by
  have harg : HasFDerivAt (fun z => (u z - v z) / ε) (ε⁻¹ • (u' - v')) x := by
    simpa only [div_eq_inv_mul, Pi.sub_apply] using (hu.sub hv).const_mul ε⁻¹
  have hplus := ((hasDerivAt_softPlus ((u x - v x) / ε)).comp_hasFDerivAt x harg).const_mul ε
  have hsum := hv.add hplus
  have heq : smoothMaxWeight ε (u x) (v x) • u' + (1 - smoothMaxWeight ε (u x) (v x)) • v' =
      v' + ε • softStep ((u x - v x) / ε) • ε⁻¹ • (u' - v') := by
    ext z
    simp only [smoothMaxWeight, add_apply, smul_apply, sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [heq]
  exact hsum

/-- The weight is Lipschitz with constant `4/ε` in each argument. -/
theorem abs_smoothMaxWeight_sub_le {ε : ℝ} (hε : 0 < ε) (u v u' v' : ℝ) :
    |smoothMaxWeight ε u v - smoothMaxWeight ε u' v'| ≤ 4 / ε * (|u - u'| + |v - v'|) := by
  have h := abs_softStep_sub_le ((u - v) / ε) ((u' - v') / ε)
  have harg : (u - v) / ε - (u' - v') / ε = ((u - u') - (v - v')) / ε := by ring
  rw [harg, abs_div, abs_of_pos hε] at h
  have htri : |(u - u') - (v - v')| ≤ |u - u'| + |v - v'| := abs_sub _ _
  calc
    _ ≤ 4 * (|(u - u') - (v - v')| / ε) := h
    _ ≤ 4 * ((|u - u'| + |v - v'|) / ε) := by gcongr
    _ = _ := by ring

/-- The differential of a regularized maximum is Lipschitz between two points
with constant of order `1/ε`. The hypotheses only involve the two points. -/
theorem norm_smoothMax_fderiv_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) {u v : E → ℝ} {x z : E} {ux uz vx vz : E →L[ℝ] ℝ} {Mu Mv L : ℝ}
    (hux : HasFDerivAt u ux x) (hvx : HasFDerivAt v vx x)
    (huz : HasFDerivAt u uz z) (hvz : HasFDerivAt v vz z)
    (hu : |u z - u x| ≤ Mu * ‖z - x‖) (hv : |v z - v x| ≤ Mv * ‖z - x‖)
    (hMu : ‖uz‖ ≤ Mu) (hMv : ‖vz‖ ≤ Mv)
    (hLu : ‖uz - ux‖ ≤ L * ‖z - x‖) (hLv : ‖vz - vx‖ ≤ L * ‖z - x‖) :
    ‖fderiv ℝ (fun y => smoothMax ε (u y) (v y)) z -
        fderiv ℝ (fun y => smoothMax ε (u y) (v y)) x‖ ≤
      (4 / ε * (Mu + Mv) ^ 2 + L) * ‖z - x‖ := by
  rw [(hasFDerivAt_smoothMax_comp hε.ne' huz hvz).fderiv,
    (hasFDerivAt_smoothMax_comp hε.ne' hux hvx).fderiv]
  set a := smoothMaxWeight ε (u z) (v z)
  set b := smoothMaxWeight ε (u x) (v x)
  have hb0 : 0 ≤ b := smoothMaxWeight_nonneg _ _ _
  have hb1 : b ≤ 1 := smoothMaxWeight_le_one _ _ _
  have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans hMu
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans hMv
  have hd : 0 ≤ ‖z - x‖ := norm_nonneg _
  have hsplit : a • uz + (1 - a) • vz - (b • ux + (1 - b) • vx) =
      (a - b) • (uz - vz) + (b • (uz - ux) + (1 - b) • (vz - vx)) := by
    module
  have hweight : |a - b| ≤ 4 / ε * ((Mu + Mv) * ‖z - x‖) := by
    refine (abs_smoothMaxWeight_sub_le hε _ _ _ _).trans ?_
    have : |u z - u x| + |v z - v x| ≤ (Mu + Mv) * ‖z - x‖ := by linarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hdiff : ‖uz - vz‖ ≤ Mu + Mv := (norm_sub_le _ _).trans (add_le_add hMu hMv)
  have hfirst : ‖(a - b) • (uz - vz)‖ ≤ 4 / ε * ((Mu + Mv) * ‖z - x‖) * (Mu + Mv) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hweight hdiff (norm_nonneg _) (by positivity)
  have hsecond : ‖b • (uz - ux) + (1 - b) • (vz - vx)‖ ≤ L * ‖z - x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg (sub_nonneg.mpr hb1)]
    nlinarith [mul_le_mul_of_nonneg_left hLu hb0,
      mul_le_mul_of_nonneg_left hLv (sub_nonneg.mpr hb1)]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ 4 / ε * ((Mu + Mv) * ‖z - x‖) * (Mu + Mv) + L * ‖z - x‖ := add_le_add hfirst hsecond
    _ = _ := by ring

/-! ### The smooth minimum -/

/-- The regularized minimum, obtained from the maximum by reflection. -/
def smoothMin (ε u v : ℝ) : ℝ := -smoothMax ε (-u) (-v)

theorem smoothMin_of_le {ε u v : ℝ} (hε : 0 < ε) (h : u + ε ≤ v) : smoothMin ε u v = u := by
  rw [smoothMin, smoothMax_of_le hε (by linarith), neg_neg]

theorem smoothMin_of_ge {ε u v : ℝ} (hε : 0 < ε) (h : v + ε ≤ u) : smoothMin ε u v = v := by
  rw [smoothMin, smoothMax_of_ge hε (by linarith), neg_neg]

theorem smoothMin_le_left {ε : ℝ} (hε : 0 < ε) (u v : ℝ) : smoothMin ε u v ≤ u := by
  have := le_smoothMax_left hε (-u) (-v)
  rw [smoothMin]; linarith

theorem smoothMin_le_right {ε : ℝ} (hε : 0 < ε) (u v : ℝ) : smoothMin ε u v ≤ v := by
  have := le_smoothMax_right hε (-u) (-v)
  rw [smoothMin]; linarith

theorem contDiff_smoothMin (ε : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => smoothMin ε p.1 p.2) :=
  ((contDiff_smoothMax ε).comp (contDiff_fst.neg.prodMk contDiff_snd.neg)).neg

/-- The differential of the regularized minimum uses the reflected weights,
which are again nonnegative with sum one. -/
theorem hasFDerivAt_smoothMin_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (hε : ε ≠ 0) {u v : E → ℝ} {u' v' : E →L[ℝ] ℝ} {x : E}
    (hu : HasFDerivAt u u' x) (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun z => smoothMin ε (u z) (v z))
      (smoothMaxWeight ε (-u x) (-v x) • u' + (1 - smoothMaxWeight ε (-u x) (-v x)) • v') x := by
  have h := (hasFDerivAt_smoothMax_comp hε hu.neg hv.neg).neg
  have heq : smoothMaxWeight ε (-u x) (-v x) • u' + (1 - smoothMaxWeight ε (-u x) (-v x)) • v' =
      -(smoothMaxWeight ε (-u x) (-v x) • -u' + (1 - smoothMaxWeight ε (-u x) (-v x)) • -v') := by
    simp only [smul_neg, neg_add, neg_neg]
  rw [heq]
  exact h

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.abs_softStep_sub_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.contDiff_smoothMax,
      ``ExtendibilityPaper.SectionNine.StandardMerging.smoothMax_of_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.smoothMax_of_ge,
      ``ExtendibilityPaper.SectionNine.StandardMerging.smoothMax_le_add,
      ``ExtendibilityPaper.SectionNine.StandardMerging.hasFDerivAt_smoothMax_comp,
      ``ExtendibilityPaper.SectionNine.StandardMerging.abs_smoothMaxWeight_sub_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.norm_smoothMax_fderiv_sub_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.hasFDerivAt_smoothMin_comp] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
