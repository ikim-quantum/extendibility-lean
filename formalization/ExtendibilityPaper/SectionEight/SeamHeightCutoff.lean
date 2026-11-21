import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! A differentiable signed height for the enlarged overlap in Theorem 8.6.
It is the original normal coordinate between the two cuts, stays constant
outside twice that width, and never increases physical speed. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Real Set MeasureTheory

def seamWeight (r t : ℝ) := 1-smoothTransition ((|t|-r)/r)
def saturatedHeight (r t : ℝ) := ∫ u in 0..t, seamWeight r u

theorem seamWeight_continuous (r : ℝ) : Continuous (seamWeight r) := by
  unfold seamWeight
  fun_prop

theorem saturatedHeight_derivative (r t : ℝ) :
    HasDerivAt (saturatedHeight r) (seamWeight r t) t := by
  have h := seamWeight_continuous r
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem seamWeight_bounds (r t : ℝ) : 0 ≤ seamWeight r t ∧ seamWeight r t ≤ 1 :=
  ⟨sub_nonneg.mpr (smoothTransition.le_one _),sub_le_self _ (smoothTransition.nonneg _)⟩

theorem saturatedHeight_monotone (r : ℝ) : Monotone (saturatedHeight r) := by
  apply monotone_of_deriv_nonneg (fun t => (saturatedHeight_derivative r t).differentiableAt)
  intro t
  rw [(saturatedHeight_derivative r t).deriv]
  exact (seamWeight_bounds r t).1

theorem saturatedHeight_middle {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ r) : saturatedHeight r t = t := by
  have he : EqOn (seamWeight r) (fun _ => 1) (uIcc 0 t) := by
    intro u hu
    have hb : u ∈ Icc (-r) r := ⟨(le_min (by linarith) (abs_le.mp ht).1).trans hu.1,
      hu.2.trans (max_le (by linarith) (abs_le.mp ht).2)⟩
    unfold seamWeight
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (abs_le.mpr hb)) hr.le),sub_zero]
  unfold saturatedHeight
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const]
  simp

theorem saturatedHeight_plateau {r a b : ℝ} (hr : 0 < r)
    (hab : (2*r ≤ a ∧ 2*r ≤ b) ∨ (a ≤ -(2*r) ∧ b ≤ -(2*r))) :
    saturatedHeight r a = saturatedHeight r b := by
  have he : EqOn (seamWeight r) (fun _ => 0) (uIcc a b) := by
    intro u hu
    have hfar : 2*r ≤ |u| := by
      rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact ((le_min ha hb).trans hu.1).trans (le_abs_self _)
      · linarith [hu.2.trans (max_le ha hb), neg_abs_le u]
    unfold seamWeight
    rw [smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith)),sub_self]
  have h := seamWeight_continuous r
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (h.intervalIntegrable 0 a) (h.intervalIntegrable a b)
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_zero,add_zero] at hsum
  exact hsum
end ExtendibilityPaper.SectionEight
