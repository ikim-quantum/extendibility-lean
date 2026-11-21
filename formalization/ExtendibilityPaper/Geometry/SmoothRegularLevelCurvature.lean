import ExtendibilityPaper.Geometry.SmoothRegularLevelReach

/-!
# Curvature from a pointwise gradient lower bound

A global Lipschitz derivative controls the derivative of the actual normalized
gradient at each regular point. The lower bound is needed only at that point;
continuity supplies a neighborhood on which half that bound holds.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff NNReal

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An actual operator-norm curvature bound, requiring no neighborhood
gradient hypothesis or supplied normal-field estimate. -/
theorem norm_fderiv_normal_le_of_lipschitz_fderiv {f : E → ℝ}
    {M : ℝ≥0} {m : ℝ} (hD : LipschitzWith M (fderiv ℝ f))
    (hm : 0 < m) {x : E} (hx : m ≤ ‖fderiv ℝ f x‖) :
    ‖fderiv ℝ (normal f) x‖ ≤ 4*(M : ℝ)/m := by
  have hU : IsOpen {y : E | m/2 < ‖fderiv ℝ f y‖} :=
    isOpen_lt continuous_const hD.continuous.norm
  have hmem : x ∈ {y : E | m/2 < ‖fderiv ℝ f y‖} := by
    change m/2 < ‖fderiv ℝ f x‖
    linarith
  have h := norm_fderiv_normal_le (by positivity : 0 < m/2)
    (fun y (hy : y ∈ {y : E | m/2 < ‖fderiv ℝ f y‖}) => hy.le)
    (hD.lipschitzOnWith (s := {y : E | m/2 < ‖fderiv ℝ f y‖})) hU hmem
  convert h using 1
  ring

/-- At every radius below the explicit normal-strip scale, the actual
normal derivative satisfies the curvature inequality for a collar. -/
theorem regularLevel_curvature_bound {f : E → ℝ} {M : ℝ≥0} {m a r : ℝ}
    (hD : LipschitzWith M (fderiv ℝ f)) (hm : 0 < m) (hM : 0 < (M : ℝ))
    (hr : 0 ≤ r) (hrM : r ≤ m/(4*(M : ℝ)))
    (hgrad : ∀ x, f x = a → m ≤ ‖fderiv ℝ f x‖)
    {x : E} (hx : f x = a) : r * ‖fderiv ℝ (normal f) x‖ ≤ 1 := by
  calc
    _ ≤ r * (4*(M : ℝ)/m) := mul_le_mul_of_nonneg_left
      (norm_fderiv_normal_le_of_lipschitz_fderiv hD hm (hgrad x hx)) hr
    _ ≤ (m/(4*(M : ℝ))) * (4*(M : ℝ)/m) :=
      mul_le_mul_of_nonneg_right hrM (by positivity)
    _ = 1 := by field_simp

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevel.norm_fderiv_normal_le_of_lipschitz_fderiv,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regularLevel_curvature_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
