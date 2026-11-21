import ExtendibilityPaper.Geometry.RawRecipeSmoothScaleReduction
import ExtendibilityPaper.MainLargeSmoothScales

/-!
# Dimension-only thresholds for larger microscopic recipes

Dimension one uses the direct interval threshold. In higher dimensions the
threshold is the actual raw-recipe smoothing threshold with the already chosen
large-smooth thickness and reach multipliers. This module contains only constants
and arithmetic implications; it assumes no recovery construction.
-/

noncomputable section
namespace ExtendibilityPaper.MainLargerMicroScales
open Geometry

/-- The dimension-only thickness threshold, with the direct one-dimensional
branch kept separate from the smooth replacement construction. -/
def C (d : ℕ) : ℝ :=
  if d=1 then 1 else
    rawRecipeSmoothThreshold (d-1) (MainLargeSmoothScales.thicknessMultiplier d)
      (MainLargeSmoothScales.reachMultiplier d)

theorem C_one : C 1=1 := by simp [C]

theorem C_eq_rawRecipeSmoothThreshold {d : ℕ} (hd : d≠1) :
    C d=rawRecipeSmoothThreshold (d-1) (MainLargeSmoothScales.thicknessMultiplier d)
      (MainLargeSmoothScales.reachMultiplier d) := by
  simp [C,hd]

theorem C_pos (d : ℕ) : 0<C d := by
  by_cases hd : d=1
  · simp [hd,C_one]
  · rw [C_eq_rawRecipeSmoothThreshold hd]
    exact rawRecipeSmoothThreshold_pos (d-1) (MainLargeSmoothScales.thicknessMultiplier_pos d)

/-- In positive horizontal dimension, the threshold uses exactly the raw
recipe's horizontal dimension, with physical dimension `d+1`. -/
theorem C_succ {d : ℕ} (hd : d≠0) :
    C (d+1)=rawRecipeSmoothThreshold d (MainLargeSmoothScales.thicknessMultiplier (d+1))
      (MainLargeSmoothScales.reachMultiplier (d+1)) := by
  rw [C_eq_rawRecipeSmoothThreshold (by omega)]
  simp

theorem C_succ_succ (d : ℕ) :
    C (d+2)=rawRecipeSmoothThreshold (d+1) (MainLargeSmoothScales.thicknessMultiplier (d+2))
      (MainLargeSmoothScales.reachMultiplier (d+2)) := by
  simpa only [Nat.add_assoc] using C_succ (d:=d+1) (by omega)

theorem ratio_pos (d : ℕ) {α : ℝ} (hα : 0<α) : 0<C d/α :=
  div_pos (C_pos d) hα

/-- The familiar ratio condition implies the literal target-recipe thickness
bound. No signs on the remaining scales are needed for this implication. -/
theorem thickness_bound_of_ratio {d : ℕ} {α r a R : ℝ}
    (hα : 0<α) (hR : (C d/α)*r≤R) (ha : α*R≤a) : C d*r≤a := by
  have hh := mul_le_mul_of_nonneg_left hR hα.le
  have he : α*((C d/α)*r)=C d*r := by field_simp
  rw [he] at hh
  exact hh.trans ha

theorem thickness_pos {d : ℕ} {r a : ℝ} (hr : 0<r)
    (hthick : C d*r≤a) : 0<a :=
  (mul_pos (C_pos d) hr).trans_le hthick

/-- The microscopic constant is the unchanged common main constant; this
elementary estimate also covers the direct dimension-one proof. -/
theorem common_microscopic_le_quarter (d : ℕ) :
    (MainScales.constants d).microscopic≤1/4 := by
  have hm : (1:ℝ)≤MainScales.colors d := by
    exact_mod_cast MainScales.colors_pos d
  change 1/(294912*(MainScales.colors d : ℝ)^2)≤1/4
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  nlinarith [sq_nonneg ((MainScales.colors d : ℝ)-1)]

theorem microscopic_bound {d : ℕ} {micro r : ℝ} (hr : 0≤r)
    (hsmall : micro≤(MainScales.constants d).microscopic*r) : micro≤r/4 := by
  have hh := mul_le_mul_of_nonneg_right (common_microscopic_le_quarter d) hr
  have hh' := hsmall.trans hh
  linarith

open Lean Elab Command in
run_cmd do
  for decl in #[``C, ``C_one, ``C_eq_rawRecipeSmoothThreshold, ``C_pos,
      ``C_succ, ``C_succ_succ, ``ratio_pos, ``thickness_bound_of_ratio,
      ``thickness_pos, ``common_microscopic_le_quarter, ``microscopic_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.MainLargerMicroScales
