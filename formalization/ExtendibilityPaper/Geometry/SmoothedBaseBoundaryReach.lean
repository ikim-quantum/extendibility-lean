import ExtendibilityPaper.Geometry.SmoothGraphLensData
import ExtendibilityPaper.Geometry.NearIdentitySphereNearest

/-! The base boundary in the manuscript's smooth replacement has genuine
reach proportional to the smoothing radius, with its positive coefficient
chosen solely from the dimension before the raw sheets or smoothing scale. -/
noncomputable section
open Set Metric
open scoped NNReal ContDiff

namespace ExtendibilityPaper.Geometry

def smoothedBaseReachCoefficient (d : ℕ) : ℝ :=
  1 / (8 * ((mollifierSecondDerivativeConstant d : ℝ) + 1))

theorem smoothedBaseReachCoefficient_pos (d : ℕ) : 0 < smoothedBaseReachCoefficient d := by
  unfold smoothedBaseReachCoefficient
  positivity

private theorem smoothedBaseReachCoefficient_bound (d : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    smoothedBaseReachCoefficient d * ρ ≤
      1 / (8 * ((mollifierSecondDerivativeConstant d : ℝ) / (2 * ρ) + 1)) := by
  let C : ℝ := mollifierSecondDerivativeConstant d
  have hC : 0 ≤ C := (mollifierSecondDerivativeConstant d).coe_nonneg
  have hC₁ : 0 < C + 1 := by positivity
  have hden : 0 < 8 * (C / (2 * ρ) + 1) := by positivity
  change (1 / (8 * (C + 1))) * ρ ≤ 1 / (8 * (C / (2 * ρ) + 1))
  rw [one_div_mul_eq_div]
  apply (div_le_div_iff₀ (by positivity : 0 < 8 * (C + 1)) hden).mpr
  have hcancel : ρ * (8 * (C / (2 * ρ) + 1)) = 4 * C + 8 * ρ := by
    field_simp
    ring
  rw [hcancel]
  nlinarith

/-- Actual unique nearest points on the concrete smoothed base boundary.
No reach, derivative, or normality certificate is part of the input. -/
theorem smoothedSheetBase_unique_nearest (d : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (f : Ambient d → Ambient d × ℝ)
    (hf : LipschitzOnWith (1 / 2) (fun x => f x - (x, 0)) (closedBall (0 : Ambient d) 1)) :
    ∀ z ∈ thickening (smoothedBaseReachCoefficient d * ρ)
      (smoothedSheetBase d ρ f '' sphere (0 : Ambient d) 1),
      ∃! y, y ∈ smoothedSheetBase d ρ f '' sphere (0 : Ambient d) 1 ∧
        dist z y = infDist z (smoothedSheetBase d ρ f '' sphere (0 : Ambient d) 1) := by
  have h := nearIdentity_sphere_unique_nearest
    ((smoothNearIdentityAtScale_contDiff d hρ (diskSheetBase_lipschitz_deviation hf)).differentiable (by simp))
    (smoothNearIdentityAtScale_lipschitz_deviation d hρ (diskSheetBase_lipschitz_deviation hf))
    (smoothNearIdentityAtScale_fderiv_lipschitz d hρ (diskSheetBase_lipschitz_deviation hf))
  intro z hz
  apply h z
  apply thickening_mono _ _ hz
  exact smoothedBaseReachCoefficient_bound d hρ hρ₁

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.smoothedBaseReachCoefficient_pos,
      ``ExtendibilityPaper.Geometry.smoothedSheetBase_unique_nearest] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
