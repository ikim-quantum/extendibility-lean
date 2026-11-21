import ExtendibilityPaper.Geometry.OneSidedPositivePart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# A universal smoothing scale for the compatible holes

The profile derivative bound is proved for the actual chosen cutoff. These
constants are selected before any disk, shape, level, or microscopic data.
The resulting budgets control both nested-distance derivative comparisons
and the correction term in the actual chain rule.
-/

noncomputable section

open scoped ContDiff

namespace ExtendibilityPaper.Geometry.CompatibleSmoothingScale

def derivativeBound : ℝ := Classical.choose OneSidedPositivePart.exists_global_derivative_bounds

theorem derivativeBound_pos : 0<derivativeBound :=
  (Classical.choose_spec OneSidedPositivePart.exists_global_derivative_bounds).1

theorem derivative_cutoff_le {δ : ℝ} (hδ : 0<δ) (t : ℝ) :
    |deriv (OneSidedPositivePart.cutoff δ) t|≤derivativeBound :=
  ((Classical.choose_spec OneSidedPositivePart.exists_global_derivative_bounds).2 δ hδ t).1

theorem second_derivative_cutoff_le {δ : ℝ} (hδ : 0<δ) (t : ℝ) :
    |deriv (deriv (OneSidedPositivePart.cutoff δ)) t|≤derivativeBound/δ :=
  ((Classical.choose_spec OneSidedPositivePart.exists_global_derivative_bounds).2 δ hδ t).2

theorem lipschitz_derivative_cutoff {δ : ℝ} (hδ : 0<δ) :
    LipschitzWith ⟨derivativeBound/δ,div_nonneg derivativeBound_pos.le hδ.le⟩
      (deriv (OneSidedPositivePart.cutoff δ)) := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · apply ContDiff.differentiable (n := ∞) _ (by simp)
    simpa using (OneSidedPositivePart.contDiff_cutoff δ).iterate_deriv 1
  · intro t
    change ‖deriv (deriv (OneSidedPositivePart.cutoff δ)) t‖≤derivativeBound/δ
    simpa only [Real.norm_eq_abs] using second_derivative_cutoff_le hδ t

def gradientTolerance : ℝ := 1/(32*(derivativeBound+1))

theorem gradientTolerance_pos : 0<gradientTolerance := by
  unfold gradientTolerance
  positivity [derivativeBound_pos]

def ratio : ℝ := min (1/4096) (min (gradientTolerance^2/128) (1/(256*(derivativeBound+1))))

theorem ratio_pos : 0<ratio := by
  have hK := derivativeBound_pos
  have hε := gradientTolerance_pos
  unfold ratio
  positivity

theorem ratio_le : ratio≤1/4096 := min_le_left _ _

theorem nested_derivative_budget : 12*ratio≤gradientTolerance^2/8 := by
  have hb := (min_le_right (1/4096) (min (gradientTolerance^2/128)
    (1/(256*(derivativeBound+1))))).trans (min_le_left _ _)
  change ratio≤gradientTolerance^2/128 at hb
  nlinarith [sq_nonneg gradientTolerance]

theorem correction_derivative_budget :
    derivativeBound*(2*gradientTolerance+32*ratio)≤1/4 := by
  have hK := derivativeBound_pos
  have hε := gradientTolerance_pos
  have hratio := ratio_pos
  have he : 2*(derivativeBound+1)*gradientTolerance=1/16 := by
    unfold gradientTolerance
    field_simp
    ring
  have hb : ratio≤1/(256*(derivativeBound+1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hb' : ratio*(256*(derivativeBound+1))≤1 :=
    (le_div_iff₀ (by positivity)).mp hb
  nlinarith

def radius (w : ℝ) : ℝ := ratio*w

theorem radius_pos {w : ℝ} (hw : 0<w) : 0<radius w := mul_pos ratio_pos hw

theorem radius_le {w : ℝ} (hw : 0≤w) : radius w≤w/4096 := by
  have h := mul_le_mul_of_nonneg_right ratio_le hw
  simpa [radius,div_eq_mul_inv,mul_comm] using h

/-- Both quantitative conditions for the actual transition estimate hold
at every positive level, for one universal choice of relative radius. -/
theorem budgets {w : ℝ} (hw : 0<w) :
    radius w≤w/64 ∧
      12*radius w≤gradientTolerance^2*w/8 ∧
      derivativeBound*(2*gradientTolerance+32*radius w/w)≤1/4 := by
  refine ⟨?_,?_,?_⟩
  · have hh := radius_le hw.le
    linarith
  · have hh := mul_le_mul_of_nonneg_right nested_derivative_budget hw.le
    dsimp only [radius]
    nlinarith
  · convert correction_derivative_budget using 1
    unfold radius
    field_simp

end ExtendibilityPaper.Geometry.CompatibleSmoothingScale

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.derivativeBound_pos,
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.derivative_cutoff_le,
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.second_derivative_cutoff_le,
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.lipschitz_derivative_cutoff,
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.gradientTolerance_pos,
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.ratio_pos,
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.ratio_le,
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.nested_derivative_budget,
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.correction_derivative_budget,
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.radius_pos,
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.radius_le,
      ``ExtendibilityPaper.Geometry.CompatibleSmoothingScale.budgets] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
