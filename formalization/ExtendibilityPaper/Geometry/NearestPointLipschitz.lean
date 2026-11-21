import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Projection estimates from proximal inequalities

This file contains the quantitative inner-product argument only. The two
proximal inequalities are explicit hypotheses; no implication from reach
to these inequalities is assumed here. Once they hold, neither continuity
nor differentiability of the projection is needed for the estimate.
-/

noncomputable section
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adding the two proximal inequalities gives a coercive inner-product
bound for the difference of the projected points. -/
theorem inner_sub_lower_bound_of_proximal {x y p q : E} {α β : ℝ}
    (hp : ⟪x-p,q-p⟫_ℝ ≤ α * ‖p-q‖ ^ 2)
    (hq : ⟪y-q,p-q⟫_ℝ ≤ β * ‖p-q‖ ^ 2) :
    (1-α-β) * ‖p-q‖ ^ 2 ≤ ⟪x-y,p-q⟫_ℝ := by
  have hdecomp : x-y = (p-q)+(x-p)-(y-q) := by abel
  have hneg : ⟪x-p,q-p⟫_ℝ = -⟪x-p,p-q⟫_ℝ := by
    rw [← neg_sub p q,inner_neg_right]
  rw [hdecomp,inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq]
  rw [hneg] at hp
  nlinarith

/-- The coefficient form of the projection Lipschitz estimate. -/
theorem dist_le_of_proximal_coefficients {x y p q : E} {α β : ℝ}
    (hcoeff : α+β < 1)
    (hp : ⟪x-p,q-p⟫_ℝ ≤ α * ‖p-q‖ ^ 2)
    (hq : ⟪y-q,p-q⟫_ℝ ≤ β * ‖p-q‖ ^ 2) :
    dist p q ≤ (1 / (1-α-β)) * dist x y := by
  have hk : 0 < 1-α-β := by linarith
  rw [dist_eq_norm,dist_eq_norm,one_div_mul_eq_div]
  by_cases heq : p=q
  · subst q
    simp only [sub_self,norm_zero]
    positivity
  have hd : 0 < ‖p-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hinner := inner_sub_lower_bound_of_proximal hp hq
  have hcs := real_inner_le_norm (x-y) (p-q)
  apply (le_div_iff₀ hk).mpr
  nlinarith

/-- If each displacement is at most `r < R`, the proximal coefficients
`dₓ/(2R)` and `dᵧ/(2R)` give the familiar constant `R/(R-r)`. The
displacements may be supplied either as distances or as any upper bounds. -/
theorem dist_le_of_proximal_inequalities {x y p q : E} {R r dₓ dᵧ : ℝ}
    (hR : 0 < R) (hrR : r < R) (hdx : dₓ ≤ r) (hdy : dᵧ ≤ r)
    (hp : ⟪x-p,q-p⟫_ℝ ≤ (dₓ/(2*R)) * ‖p-q‖ ^ 2)
    (hq : ⟪y-q,p-q⟫_ℝ ≤ (dᵧ/(2*R)) * ‖p-q‖ ^ 2) :
    dist p q ≤ (R/(R-r)) * dist x y := by
  have hden : 0 < 2*R := by positivity
  have hp' : ⟪x-p,q-p⟫_ℝ ≤ (r/(2*R)) * ‖p-q‖ ^ 2 :=
    hp.trans (mul_le_mul_of_nonneg_right
      ((div_le_div_iff_of_pos_right hden).mpr hdx) (sq_nonneg _))
  have hq' : ⟪y-q,p-q⟫_ℝ ≤ (r/(2*R)) * ‖p-q‖ ^ 2 :=
    hq.trans (mul_le_mul_of_nonneg_right
      ((div_le_div_iff_of_pos_right hden).mpr hdy) (sq_nonneg _))
  have hcoeff : r/(2*R)+r/(2*R) < 1 := by
    rw [← add_div]
    apply (div_lt_iff₀ hden).mpr
    linarith
  have hconstant : 1/(1-r/(2*R)-r/(2*R)) = R/(R-r) := by
    have hsub : 1-r/(2*R)-r/(2*R) = (R-r)/R := by
      field_simp
      ring
    rw [hsub,one_div,inv_div]
  simpa only [hconstant] using dist_le_of_proximal_coefficients hcoeff hp' hq'

/-- Version using the actual norms of the two normal displacements. -/
theorem dist_le_of_proximal_norm_inequalities {x y p q : E} {R r : ℝ}
    (hR : 0 < R) (hrR : r < R) (hx : ‖x-p‖ ≤ r) (hy : ‖y-q‖ ≤ r)
    (hp : ⟪x-p,q-p⟫_ℝ ≤ (‖x-p‖/(2*R)) * ‖p-q‖ ^ 2)
    (hq : ⟪y-q,p-q⟫_ℝ ≤ (‖y-q‖/(2*R)) * ‖p-q‖ ^ 2) :
    dist p q ≤ (R/(R-r)) * dist x y :=
  dist_le_of_proximal_inequalities hR hrR hx hy hp hq

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.inner_sub_lower_bound_of_proximal,
      ``ExtendibilityPaper.Geometry.NearestPoint.dist_le_of_proximal_coefficients,
      ``ExtendibilityPaper.Geometry.NearestPoint.dist_le_of_proximal_inequalities,
      ``ExtendibilityPaper.Geometry.NearestPoint.dist_le_of_proximal_norm_inequalities] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
