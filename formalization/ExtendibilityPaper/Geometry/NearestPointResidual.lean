import ExtendibilityPaper.Geometry.NearestPointLipschitz

/-!
# Nonexpansive residuals from proximal inequalities

When the sum of the two proximal coefficients is at most one half, the
residual displacement has Lipschitz constant one. This is a direct
inner-product calculation with explicit proximal hypotheses; the geometric
reach theorem supplying these hypotheses is separate.
-/

noncomputable section
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A coefficient sum at most one half makes the residual displacement
nonexpansive. -/
theorem residual_norm_le_of_proximal_coefficients {x y p q : E} {α β : ℝ}
    (hcoeff : α+β ≤ 1/2)
    (hp : ⟪x-p,q-p⟫_ℝ ≤ α * ‖p-q‖ ^ 2)
    (hq : ⟪y-q,p-q⟫_ℝ ≤ β * ‖p-q‖ ^ 2) :
    ‖(x-p)-(y-q)‖ ≤ ‖x-y‖ := by
  have hinner := inner_sub_lower_bound_of_proximal hp hq
  have hhalf : (1/2 : ℝ) * ‖p-q‖ ^ 2 ≤ ⟪x-y,p-q⟫_ℝ := by
    have hmult := mul_nonneg (by linarith : 0 ≤ 1/2-α-β) (sq_nonneg ‖p-q‖)
    nlinarith
  have hvector : (x-p)-(y-q) = (x-y)-(p-q) := by abel
  rw [hvector]
  have hsq := norm_sub_sq_real (x-y) (p-q)
  nlinarith [norm_nonneg ((x-y)-(p-q)),norm_nonneg (x-y)]

/-- For the usual radius coefficients, only the sum of the two
displacement bounds needs to be at most `R`. -/
theorem residual_norm_le_of_proximal_inequalities {x y p q : E} {R dₓ dᵧ : ℝ}
    (hR : 0 < R) (hsum : dₓ+dᵧ ≤ R)
    (hp : ⟪x-p,q-p⟫_ℝ ≤ (dₓ/(2*R)) * ‖p-q‖ ^ 2)
    (hq : ⟪y-q,p-q⟫_ℝ ≤ (dᵧ/(2*R)) * ‖p-q‖ ^ 2) :
    ‖(x-p)-(y-q)‖ ≤ ‖x-y‖ := by
  apply residual_norm_le_of_proximal_coefficients ?_ hp hq
  rw [← add_div]
  apply (div_le_iff₀ (by positivity : 0 < 2*R)).mpr
  linarith

/-- The half-radius specialization using the actual displacement norms. -/
theorem residual_norm_le_of_half_radius {x y p q : E} {R : ℝ}
    (hR : 0 < R) (hx : ‖x-p‖ ≤ R/2) (hy : ‖y-q‖ ≤ R/2)
    (hp : ⟪x-p,q-p⟫_ℝ ≤ (‖x-p‖/(2*R)) * ‖p-q‖ ^ 2)
    (hq : ⟪y-q,p-q⟫_ℝ ≤ (‖y-q‖/(2*R)) * ‖p-q‖ ^ 2) :
    ‖(x-p)-(y-q)‖ ≤ ‖x-y‖ :=
  residual_norm_le_of_proximal_inequalities hR (by linarith) hp hq

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.residual_norm_le_of_proximal_coefficients,
      ``ExtendibilityPaper.Geometry.NearestPoint.residual_norm_le_of_proximal_inequalities,
      ``ExtendibilityPaper.Geometry.NearestPoint.residual_norm_le_of_half_radius] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
