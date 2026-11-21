import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHoleAgreement
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global derivative bounds for the compatible correction

The estimates apply to the actual derivative formula. Global first and
second cutoff bounds and Lipschitz derivatives of the three mollifications
give a global Lipschitz bound on each corrected derivative.
-/

noncomputable section
open scoped ContDiff NNReal

namespace ExtendibilityPaper.Geometry

section ProductBound
variable {X V : Type*} [PseudoMetricSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem lipschitz_smul_of_uniform_bounds {a : X → ℝ} {u : X → V}
    {A B La Lu : ℝ≥0} (ha : LipschitzWith La a) (hu : LipschitzWith Lu u)
    (hA : ∀ x, |a x|≤A) (hB : ∀ x, ‖u x‖≤B) :
    LipschitzWith (A*Lu+B*La) (fun x => a x • u x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  have he : a x • u x-a y • u y=a x • (u x-u y)+(a x-a y) • u y := by module
  rw [he]
  have hdu : ‖u x-u y‖≤(Lu:ℝ)*dist x y := by simpa only [dist_eq_norm] using hu.dist_le_mul x y
  have hda : |a x-a y|≤(La:ℝ)*dist x y := by simpa only [Real.dist_eq] using ha.dist_le_mul x y
  calc
    _ ≤ ‖a x • (u x-u y)‖+‖(a x-a y) • u y‖ := norm_add_le _ _
    _ = |a x| * ‖u x-u y‖+|a x-a y| * ‖u y‖ := by simp only [norm_smul,Real.norm_eq_abs]
    _ ≤ (A:ℝ)*((Lu:ℝ)*dist x y)+((La:ℝ)*dist x y)*(B:ℝ) := by
      exact add_le_add (mul_le_mul (hA x) hdu (norm_nonneg _) A.coe_nonneg)
        (mul_le_mul hda (hB y) (norm_nonneg _) (by positivity))
    _ = ((A*Lu+B*La:ℝ≥0):ℝ)*dist x y := by push_cast; ring

end ProductBound

namespace CompatiblePatchFunctions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (φ : ℝ → ℝ) (g l r : E → ℝ)

theorem lipschitz_fderiv_left (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
    (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    {L K₁ K₂ : ℝ≥0} (hlip : LipschitzWith 1 l) (hrip : LipschitzWith 1 r)
    (hgD : LipschitzWith L (fderiv ℝ g))
    (hlD : LipschitzWith L (fderiv ℝ l)) (hrD : LipschitzWith L (fderiv ℝ r))
    (hφD : ∀ t, |deriv φ t|≤K₁) (hφDD : LipschitzWith K₂ (deriv φ)) :
    LipschitzWith (L+2*K₁*L+4*K₂) (fderiv ℝ (left φ g l r)) := by
  have hnorm (x : E) : ‖fderiv ℝ r x-fderiv ℝ l x‖≤(2:ℝ≥0) := by
    have hrn := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hrip
    have hln := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip
    calc
      _ ≤ ‖fderiv ℝ r x‖+‖fderiv ℝ l x‖ := norm_sub_le _ _
      _ ≤ 2 := by norm_num at hrn hln ⊢; linarith
  have hmul := lipschitz_smul_of_uniform_bounds
    (A := K₁) (B := 2) (hφDD.comp (hrip.sub hlip)) (hrD.sub hlD)
    (fun x => hφD (r x-l x)) hnorm
  have he : fderiv ℝ (left φ g l r) =
      fun x => fderiv ℝ g x-deriv φ (r x-l x) • (fderiv ℝ r x-fderiv ℝ l x) :=
    funext (fderiv_left φ g l r hφ hg hl hr)
  rw [he]
  convert hgD.sub hmul using 1 <;> first | rfl | ring

theorem lipschitz_fderiv_right (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
    (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    {L K₁ K₂ : ℝ≥0} (hlip : LipschitzWith 1 l) (hrip : LipschitzWith 1 r)
    (hgD : LipschitzWith L (fderiv ℝ g))
    (hlD : LipschitzWith L (fderiv ℝ l)) (hrD : LipschitzWith L (fderiv ℝ r))
    (hφD : ∀ t, |deriv φ t|≤K₁) (hφDD : LipschitzWith K₂ (deriv φ)) :
    LipschitzWith (L+2*K₁*L+4*K₂) (fderiv ℝ (right φ g l r)) :=
  lipschitz_fderiv_left φ g r l hφ hg hr hl hrip hlip hgD hrD hlD hφD hφDD

end CompatiblePatchFunctions
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.lipschitz_smul_of_uniform_bounds,
      ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.lipschitz_fderiv_left,
      ``ExtendibilityPaper.Geometry.CompatiblePatchFunctions.lipschitz_fderiv_right] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
