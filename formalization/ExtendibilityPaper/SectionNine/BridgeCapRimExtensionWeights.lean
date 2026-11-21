import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Reflection weights for the one-sided smooth extension. The weights `a k`
have every moment against the dilation factors `-(8^k)` equal to one, and
decay faster than any power of `8^k`. -/
noncomputable section
open Filter Topology
namespace ExtendibilityPaper.SectionNine.BridgeSpine.RimExtension

/-- Taylor coefficients of the entire function `∏ j, (1 - z / 8^j)`. -/
private def zeroCoeff : ℕ → ℝ
  | 0 => 1
  | k+1 => -8 * zeroCoeff k / (8^(k+1) - 1)

private theorem zeroCoeff_zero : zeroCoeff 0 = 1 := rfl

private theorem denom_pos (k : ℕ) : (0:ℝ) < 8^(k+1) - 1 := by
  have : (1:ℝ) < 8^(k+1) := one_lt_pow₀ (by norm_num) (by omega)
  linarith

private theorem zeroCoeff_succ (k : ℕ) :
    zeroCoeff (k+1) * 8^(k+1) = zeroCoeff (k+1) - 8 * zeroCoeff k := by
  have h := denom_pos k
  rw [zeroCoeff]
  field_simp
  ring

private theorem abs_zeroCoeff_succ (k : ℕ) :
    |zeroCoeff (k+1)| = 8 * |zeroCoeff k| / (8^(k+1) - 1) := by
  rw [zeroCoeff, abs_div, abs_mul, abs_of_pos (denom_pos k)]
  norm_num

private theorem zeroCoeff_summable (z : ℝ) : Summable fun k => zeroCoeff k * z^k := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  have big : ∀ᶠ k : ℕ in atTop, 16 * |z| + 1 ≤ (8:ℝ)^(k+1) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 8)).comp
      (tendsto_add_atTop_nat 1)).eventually_ge_atTop _
  filter_upwards [big] with k hk
  have hd := denom_pos k
  have hz : |z|^(k+1) = |z|^k * |z| := pow_succ _ _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_zeroCoeff_succ,
    hz, div_mul_eq_mul_div, div_le_iff₀ hd]
  nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (zeroCoeff k)) (pow_nonneg (abs_nonneg z) k))
    (by linarith : (0:ℝ) ≤ 8^(k+1) - 1 - 16 * |z|)]

/-- The functional equation `h (8 z) = (1 - 8 z) h z`. -/
private theorem zeroSeries_scale (z : ℝ) :
    ∑' k, zeroCoeff k * (8*z)^k = (1 - 8*z) * ∑' k, zeroCoeff k * z^k := by
  have s := zeroCoeff_summable z
  have s8 := zeroCoeff_summable (8*z)
  have shift : Summable fun k => zeroCoeff (k+1) * z^(k+1) := (summable_nat_add_iff 1).mpr s
  have A : ∑' k, zeroCoeff k * z^k = 1 + ∑' k, zeroCoeff (k+1) * z^(k+1) := by
    rw [s.tsum_eq_zero_add, zeroCoeff_zero, pow_zero, mul_one]
  have B : ∑' k, zeroCoeff k * (8*z)^k = 1 + ∑' k, zeroCoeff (k+1) * (8*z)^(k+1) := by
    rw [s8.tsum_eq_zero_add, zeroCoeff_zero, pow_zero, mul_one]
  have e (k : ℕ) : zeroCoeff (k+1) * (8*z)^(k+1) =
      zeroCoeff (k+1) * z^(k+1) - 8*z * (zeroCoeff k * z^k) := by
    rw [mul_pow, ← mul_assoc, zeroCoeff_succ]
    ring
  have C : ∑' k, zeroCoeff (k+1) * (8*z)^(k+1) =
      ∑' k, zeroCoeff (k+1) * z^(k+1) - 8*z * ∑' k, zeroCoeff k * z^k := by
    simp only [e]
    rw [shift.tsum_sub (s.mul_left _), tsum_mul_left]
  rw [B, C]
  linear_combination -A

private theorem zeroSeries_node (n : ℕ) : ∑' k, zeroCoeff k * ((8:ℝ)^n)^k = 0 := by
  induction n with
  | zero =>
    have h := zeroSeries_scale (1/8)
    norm_num at h
    simpa using h
  | succ n ih =>
    have h := zeroSeries_scale ((8:ℝ)^n)
    rw [ih, mul_zero] at h
    rw [pow_succ, mul_comm]
    exact h

private def weight (k : ℕ) : ℝ := zeroCoeff k / (8^k + 1)

private theorem weight_summable (z : ℝ) : Summable fun k => weight k * z^k := by
  refine Summable.of_norm_bounded (zeroCoeff_summable z).abs (fun k => ?_)
  have hp : (1:ℝ) ≤ 8^k + 1 := by have := pow_pos (by norm_num : (0:ℝ) < 8) k; linarith
  rw [weight, div_mul_eq_mul_div, norm_div, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 8^k+1),
    Real.norm_eq_abs]
  exact div_le_self (abs_nonneg _) hp

private def moment (n : ℕ) : ℝ := ∑' k, weight k * ((8:ℝ)^n)^k

private theorem moment_succ (n : ℕ) : moment (n+1) = -moment n := by
  have key : moment (n+1) + moment n = 0 := by
    rw [moment, moment, ← (weight_summable _).tsum_add (weight_summable _), ← zeroSeries_node n]
    congr 1
    funext k
    have hp : (0:ℝ) < 8^k + 1 := by positivity
    rw [weight, pow_succ, mul_pow]
    field_simp
  linarith

private theorem moment_eq (n : ℕ) : moment n = (-1)^n * moment 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [moment_succ, ih, pow_succ]; ring

private theorem abs_zeroCoeff_tail (k : ℕ) : |zeroCoeff (k+1)| ≤ 8/7 * (1/2)^k := by
  induction k with
  | zero => rw [abs_zeroCoeff_succ]; norm_num [zeroCoeff]
  | succ k ih =>
    rw [abs_zeroCoeff_succ, div_le_iff₀ (denom_pos _)]
    have big : (64:ℝ) ≤ 8^(k+1+1) := by
      calc (64:ℝ) = 8^2 := by norm_num
        _ ≤ 8^(k+1+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have pos : (0:ℝ) < (1/2)^k := by positivity
    rw [pow_succ]
    nlinarith [mul_nonneg pos.le (by linarith : (0:ℝ) ≤ 8^(k+1+1) - 64)]

private theorem moment_zero_pos : 0 < moment 0 := by
  have s := weight_summable 1
  have tail : ‖∑' k, weight (k+1) * (1:ℝ)^(k+1)‖ ≤ 8/63 * 2 := by
    refine tsum_of_norm_bounded (hasSum_geometric_two.mul_left (8/63)) (fun k => ?_)
    have hp : (9:ℝ) ≤ 8^(k+1) + 1 := by
      have : (8:ℝ)^1 ≤ 8^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [one_pow, mul_one, weight, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0:ℝ) < 8^(k+1)+1),
      div_le_iff₀ (by linarith)]
    have h := abs_zeroCoeff_tail k
    have pos : (0:ℝ) < (1/2)^k := by positivity
    nlinarith [mul_nonneg pos.le (by linarith : (0:ℝ) ≤ 8^(k+1) + 1 - 9)]
  have split : moment 0 = 1/2 + ∑' k, weight (k+1) * (1:ℝ)^(k+1) := by
    rw [moment, pow_zero, s.tsum_eq_zero_add]
    norm_num [weight, zeroCoeff]
  have := (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans tail)).1
  rw [split]
  linarith

/-- Weights whose reflected moments are all equal to one. -/
theorem exists_reflection_weights : ∃ a : ℕ → ℝ,
    (∀ n : ℕ, Summable fun k => |a k| * ((8:ℝ)^k)^n) ∧
      ∀ n : ℕ, HasSum (fun k => a k * (-(8:ℝ)^k)^n) 1 := by
  have pos := moment_zero_pos
  refine ⟨fun k => weight k / moment 0,fun n => ?_,fun n => ?_⟩
  · have h := ((weight_summable ((8:ℝ)^n)).div_const (moment 0)).abs
    refine h.congr (fun k => ?_)
    have p8 : |((8:ℝ)^n)^k| = ((8:ℝ)^k)^n := by
      rw [abs_of_pos (by positivity), ← pow_mul, ← pow_mul, mul_comm]
    rw [abs_div, abs_mul, p8, abs_div]
    ring
  · have h := ((weight_summable ((8:ℝ)^n)).hasSum.mul_left ((-1)^n / moment 0))
    have e : (-1)^n / moment 0 * ∑' k, weight k * ((8:ℝ)^n)^k = 1 := by
      change (-1)^n / moment 0 * moment n = 1
      rw [moment_eq n]
      have sq : ((-1:ℝ)^n) * (-1)^n = 1 := by rw [← mul_pow]; norm_num
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq pos.ne']
      linear_combination moment 0 * sq
    rw [e] at h
    have conv : (fun k => weight k / moment 0 * (-(8:ℝ)^k)^n) =
        fun k => (-1)^n / moment 0 * (weight k * ((8:ℝ)^n)^k) := by
      funext k
      rw [neg_pow, ← pow_mul, ← pow_mul, mul_comm n k]
      ring
    change HasSum (fun k => weight k / moment 0 * (-(8:ℝ)^k)^n) 1
    rw [conv]
    exact h

end ExtendibilityPaper.SectionNine.BridgeSpine.RimExtension
