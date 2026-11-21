import ExtendibilityPaper.Geometry.RawRecipeCappedReplacement

/-! # A uniform geometric scale reduction for actual raw recipes

The threshold is chosen before the target recipe and all radii. The output
is a constructed smooth disk and literal original-recipe domination, not a
supplied large-smooth recovery or geometric certificate. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry
open MicroRecipe

/-- An explicit threshold for prescribed lower-thickness and tameness factors. -/
def rawRecipeSmoothThreshold (d : ℕ) (A S : ℝ) : ℝ :=
  max 1 S*A/rawRecipeReplacementConstant d

theorem rawRecipeSmoothThreshold_pos (d : ℕ) {A S : ℝ} (hA : 0<A) :
    0<rawRecipeSmoothThreshold d A S := by
  unfold rawRecipeSmoothThreshold
  exact div_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hA)
    (rawRecipeReplacementConstant_pos d)

namespace MicroRecipe.StandardNearIdentityRecipe
variable {d : ℕ} {a R r A S : ℝ}

/-- The same constructed disk meets both quantitative scale requirements.
The replacement thickness is exactly A*r and still refers to p.configuration. -/
theorem exists_smooth_scale_reduction
    (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) a R)
    (hA : 0<A) (hS : 0<S) (hr : 0<r)
    (hlarge : rawRecipeSmoothThreshold d A S*r≤a) :
    ∃ F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (S*(A*r)) ∧ HasReach (F.equator (Fin.last d)) (S*(A*r)) ∧
      Configuration.Stronger (F.configuration (Fin.last d) (A*r)) p.configuration ∧
      Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) (A*r)).C) ∧
      Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) (A*r)).support) := by
  have hc := rawRecipeReplacementConstant_pos d
  have hscale : max 1 S*(A*r)≤rawRecipeReplacementConstant d*a := by
    have hh := mul_le_mul_of_nonneg_left hlarge hc.le
    dsimp [rawRecipeSmoothThreshold] at hh
    have he : rawRecipeReplacementConstant d*((max 1 S*A/rawRecipeReplacementConstant d)*r)=
        max 1 S*(A*r) := by field_simp
    rw [he] at hh
    exact hh
  have hb : 0<A*r := mul_pos hA hr
  have hba : A*r≤rawRecipeReplacementConstant d*a := by
    have hh : A*r≤max 1 S*(A*r) := by
      simpa using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) S) hb.le
    exact hh.trans hscale
  have hSa : S*(A*r)≤2*rawRecipeReplacementConstant d*a := by
    have hh := (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) S) hb.le).trans hscale
    nlinarith [mul_pos hc p.thickness_pos]
  obtain ⟨F,htame,hreach,hrecipe⟩ := p.exists_smoothReplacement_all_thicknesses
  obtain ⟨hstrong,hcore,hsupport⟩ := hrecipe (A*r) hb hba
  refine ⟨F,htame.mono (mul_pos hS hb) hSa,?_,hstrong,hcore,hsupport⟩
  exact fun x hx => hreach x (thickening_mono hSa _ hx)

end MicroRecipe.StandardNearIdentityRecipe

/-- Geometry-only threshold with the quantifiers needed for subsequent
recovery reduction. No spin system, state, or assumed recovery appears. -/
theorem exists_uniform_rawRecipe_smooth_scale_reduction (d : ℕ)
    (A S : ℝ) (hA : 0<A) (hS : 0<S) :
    ∃ C : ℝ, 0<C ∧ ∀ (r : ℝ), 0<r → ∀ (a R : ℝ)
      (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) a R),
      C*r≤a →
      ∃ (F : SmoothDiskEmbedding (d+1)) (b : ℝ),
        0<b ∧ b=A*r ∧ A*r≤b ∧ F.IsTameBoundary (S*b) ∧
        HasReach (F.equator (Fin.last d)) (S*b) ∧
        Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
        Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) b).C) ∧
        Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) b).support) := by
  refine ⟨rawRecipeSmoothThreshold d A S,rawRecipeSmoothThreshold_pos d hA,?_⟩
  intro r hr a R p hlarge
  obtain ⟨F,hF⟩ := p.exists_smooth_scale_reduction hA hS hr hlarge
  exact ⟨F,A*r,mul_pos hA hr,rfl,le_rfl,hF⟩

/-- The same threshold implies the familiar C/α target-radius criterion. -/
theorem rawRecipeSmoothThreshold_le_of_ratio {d : ℕ} {A S α r a R : ℝ}
    (hα : 0<α) (hR : (rawRecipeSmoothThreshold d A S/α)*r≤R) (ha : α*R≤a) :
    rawRecipeSmoothThreshold d A S*r≤a := by
  have hh := mul_le_mul_of_nonneg_left hR hα.le
  have he : α*((rawRecipeSmoothThreshold d A S/α)*r)=rawRecipeSmoothThreshold d A S*r := by
    field_simp
  rw [he] at hh
  exact hh.trans ha

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.rawRecipeSmoothThreshold_pos,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smooth_scale_reduction,
      ``ExtendibilityPaper.Geometry.exists_uniform_rawRecipe_smooth_scale_reduction,
      ``ExtendibilityPaper.Geometry.rawRecipeSmoothThreshold_le_of_ratio] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
