import ExtendibilityPaper.Geometry.RawRecipeSmoothReplacement
import ExtendibilityPaper.Geometry.MicroRecipeThickness

/-! Smooth replacement of every thickness admitted by the concrete raw
recipe class. Capping the intermediate thickness at the normalization scale
loses at most a factor of three. The final comparison is to the unchanged
original configuration, not to the intermediate thinner recipe. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry
open MicroRecipe

/-- A dimension-only constant valid for the entire standard recipe window. -/
def rawRecipeReplacementConstant (d : ℕ) : ℝ := smoothedReplacementConstant d/3

theorem rawRecipeReplacementConstant_pos (d : ℕ) : 0<rawRecipeReplacementConstant d :=
  div_pos (smoothedReplacementConstant_pos d) (by norm_num)

namespace MicroRecipe.StandardNearIdentityRecipe
variable {d : ℕ} {a R : ℝ}
variable (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) a R)

theorem cappedReplacement_budget :
    rawRecipeReplacementConstant d*a≤smoothedReplacementConstant d*p.cappedThickness := by
  have h := mul_le_mul_of_nonneg_left p.third_le_cappedThickness
    (smoothedReplacementConstant_pos d).le
  dsimp [rawRecipeReplacementConstant]
  nlinarith

/-- No additional thinness assumption beyond membership in the original
recipe class. The positive replacement window is proportional to its original
thickness, and every resulting configuration is stronger than that original. -/
theorem exists_smoothReplacement_all_thicknesses :
    ∃F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (2*rawRecipeReplacementConstant d*a) ∧
      HasReach (F.equator (Fin.last d)) (2*rawRecipeReplacementConstant d*a) ∧
      ∀b, 0<b → b≤rawRecipeReplacementConstant d*a →
        Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
        Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) b).C) ∧
        Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) b).support) := by
  obtain ⟨F,htame,hreach,hconfig⟩ :=
    p.cappedRecipe.exists_smoothReplacement p.cappedRecipe_thickness_le_scale
  have hsmall : 0<2*rawRecipeReplacementConstant d*a := by
    have hc := rawRecipeReplacementConstant_pos d
    have ha := p.thickness_pos
    positivity
  have hradius : 2*rawRecipeReplacementConstant d*a≤
      2*smoothedReplacementConstant d*p.cappedThickness := by
    linarith [p.cappedReplacement_budget]
  refine ⟨F,htame.mono hsmall hradius,hreach.mono hradius,?_⟩
  intro b hb hba
  obtain ⟨hs,hC,hS⟩ := hconfig b hb (hba.trans p.cappedReplacement_budget)
  exact ⟨hs.trans p.cappedRecipe_configuration_stronger,hC,hS⟩
end MicroRecipe.StandardNearIdentityRecipe

/-- The constant is chosen before every physical scale and original recipe;
the smooth disk is chosen before the entire later thickness interval. -/
theorem exists_uniform_fullWindow_rawRecipe_replacement (d : ℕ) :
    ∃c : ℝ, 0<c ∧ ∀ (a R : ℝ)
      (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) a R),
      ∃F : SmoothDiskEmbedding (d+1),
        F.IsTameBoundary (2*c*a) ∧ HasReach (F.equator (Fin.last d)) (2*c*a) ∧
        ∀b, 0<b → b≤c*a →
          Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
          Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) b).C) ∧
          Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) b).support) :=
  ⟨rawRecipeReplacementConstant d,rawRecipeReplacementConstant_pos d,
    fun _ _ p => p.exists_smoothReplacement_all_thicknesses⟩
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.rawRecipeReplacementConstant_pos,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.cappedReplacement_budget,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smoothReplacement_all_thicknesses,
      ``ExtendibilityPaper.Geometry.exists_uniform_fullWindow_rawRecipe_replacement] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
