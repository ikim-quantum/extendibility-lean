import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

/-! # Quantitative transversality at the rounded graph-lens edges

A convex blend of a horizontal side derivative and a unit-slope graph-cap
derivative cannot vanish. Both signs of the vertical component are covered.
The proof tests the actual linear functional on horizontal and vertical
vectors in the Euclidean product, retaining dimension-independent constants.
-/
noncomputable section
open scoped NNReal
namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Horizontal side plus signed graph-cap derivative, with the literal
convex weights supplied by a smooth maximum. -/
def sideCapDerivative (a : ℝ) (A W : E →L[ℝ] ℝ) (ε : ℝ) :
    WithLp 2 (E × ℝ) →L[ℝ] ℝ :=
  ((a • A + (1-a) • W).coprod (((1-a)*ε) • ContinuousLinearMap.id ℝ ℝ)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap

@[simp] theorem sideCapDerivative_apply (a : ℝ) (A W : E →L[ℝ] ℝ) (ε : ℝ)
    (p : WithLp 2 (E × ℝ)) :
    sideCapDerivative a A W ε p = a * A p.fst + (1-a) * W p.fst + (1-a)*ε*p.snd := rfl

theorem sideCapDerivative_vertical_bound {a ε : ℝ} (A W : E →L[ℝ] ℝ)
    (ha : a ≤ 1) (hε : |ε| = 1) : 1-a ≤ ‖sideCapDerivative a A W ε‖ := by
  have h := (sideCapDerivative a A W ε).le_opNorm (WithLp.toLp 2 ((0:E),(1:ℝ)))
  simpa only [sideCapDerivative_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    map_zero, mul_zero, zero_add, mul_one, WithLp.norm_toLp_snd, norm_one,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha), hε] using h

theorem sideCapDerivative_horizontal_bound {a : ℝ} (A W : E →L[ℝ] ℝ) (ε : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hW : ‖W‖ ≤ 1) :
    a * ‖A‖ ≤ ‖sideCapDerivative a A W ε‖ + (1-a) := by
  have hbound : ‖a • A‖ ≤ ‖sideCapDerivative a A W ε‖ + (1-a) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hd := (sideCapDerivative a A W ε).le_opNorm (WithLp.toLp 2 (v,(0:ℝ)))
    simp only [sideCapDerivative_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      mul_zero, add_zero, WithLp.norm_toLp_fst] at hd
    have hw := (W.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hW (norm_nonneg v))
    simp only [one_mul] at hw
    have ht := norm_sub_le (a*A v+(1-a)*W v) ((1-a)*W v)
    rw [add_sub_cancel_right] at ht
    have hterm : ‖(1-a)*W v‖ ≤ (1-a)*‖v‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha₁)]
      exact mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ha₁)
    change ‖a * A v‖ ≤ _
    nlinarith
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha₀] using hbound

/-- Uniform lower bound independent of the relative blending weight. -/
theorem sideCapDerivative_norm_lower {a ε κ : ℝ} (A W : E →L[ℝ] ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hκ : 0 ≤ κ)
    (hA : κ ≤ ‖A‖) (hW : ‖W‖ ≤ 1) (hε : |ε| = 1) :
    κ / (κ+2) ≤ ‖sideCapDerivative a A W ε‖ := by
  have hv := sideCapDerivative_vertical_bound A W ha₁ hε
  have hh := sideCapDerivative_horizontal_bound A W ε ha₀ ha₁ hW
  have ha := mul_le_mul_of_nonneg_left hA ha₀
  have hk := mul_le_mul_of_nonneg_left hv hκ
  apply (div_le_iff₀ (by positivity : 0 < κ+2)).mpr
  nlinarith

/-- The constants used by the actual side constraint give a fixed 1/5
gradient lower bound across both upper and lower rounded edge zones. -/
theorem sideCapDerivative_norm_ge_fifth {a ε : ℝ} (A W : E →L[ℝ] ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hA : (1/2:ℝ) ≤ ‖A‖) (hW : ‖W‖ ≤ 1) (hε : |ε| = 1) :
    (1/5:ℝ) ≤ ‖sideCapDerivative a A W ε‖ := by
  have h := sideCapDerivative_norm_lower A W ha₀ ha₁ (by norm_num : (0:ℝ) ≤ 1/2) hA hW hε
  norm_num at h ⊢
  exact h

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.sideCapDerivative_vertical_bound,
      ``ExtendibilityPaper.Geometry.sideCapDerivative_horizontal_bound,
      ``ExtendibilityPaper.Geometry.sideCapDerivative_norm_lower,
      ``ExtendibilityPaper.Geometry.sideCapDerivative_norm_ge_fifth] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
