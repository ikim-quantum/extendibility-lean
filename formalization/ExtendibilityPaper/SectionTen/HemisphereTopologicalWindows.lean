import ExtendibilityPaper.SectionTen.HemisphereUniformWindow
import ExtendibilityPaper.SectionTen.HemisphereSmallWindow

/-! One smooth replacement supplies the LTQO windows for every admissible
small thickness, with one macroscopic threshold for every configuration. -/
noncomputable section
namespace ExtendibilityPaper.SectionTen
open Geometry Geometry.MicroRecipe Set Metric

theorem hemisphere_topological_windows {n : ℕ} [NeZero n] {R r₀ : ℝ}
    (p : HalfLipschitzPair n R) (hr₀ : 0<r₀) (hrR : r₀≤R/2) :
    let b := rawRecipeReplacementConstant n*r₀
    ∃ F : SmoothDiskEmbedding (n+1), ∀ a : ℝ, 0<a → 2*a≤b →
      let T := (F.configuration (Fin.last n) a).discardedSide
      (F.configuration (Fin.last n) a).Stronger (p.configuration r₀) ∧
      thickening a T ⊆ (p.configuration r₀).discardedSide ∧
      Nonempty (T ≃ₜ ball (0 : Ambient (n+1)) 1) ∧
      (∀ t : ℝ, 0<t → t+a<2*b → Nonempty (thickening t T ≃ₜ ball (0 : Ambient (n+1)) 1)) ∧
      ∀ L : ℝ, 2*R ≤ L → (p.configuration r₀).support ⊆ thickening L T ∧
        ∃ e : Ambient (n+1) ≃ₜ Ambient (n+1), e '' ball 0 1 = thickening L T := by
  obtain ⟨F,hF,hΓ,hconfig⟩ := p.exists_smoothReplacement_all_thicknesses hr₀ hrR
  let b := rawRecipeReplacementConstant n*r₀
  have hb : 0<b := mul_pos (rawRecipeReplacementConstant_pos n) hr₀
  refine ⟨F,?_⟩
  intro a ha hsmall T
  have h1 := (hconfig a ha (by linarith : a≤b)).1
  have h2 := (hconfig (2*a) (by linarith) hsmall).1.discarded_subset
  have he : T=thickening a (F.upperPatch (Fin.last n)) := F.configuration_discardedSide _ _
  have hsubset : thickening a T ⊆ (p.configuration r₀).discardedSide := by
    rw [he,thickening_thickening ha ha,←two_mul,←F.configuration_discardedSide]
    exact h2
  refine ⟨h1,hsubset,?_,?_,?_⟩
  · rw [he]
    exact open_upper_neighborhood_ball F _ hF hΓ ha (by rw [mul_assoc]; change a<2*b; linarith)
  · intro t ht hta
    rw [he,thickening_thickening ht ha]
    exact open_upper_neighborhood_ball F _ hF hΓ (add_pos ht ha) (by rwa [mul_assoc])
  · intro L hL
    apply uniform_large_window p hr₀ hrR _ h1.discarded_subset L hL
    rw [F.configuration_discardedSide]
    exact (F.upperPatch_nonempty _).mono (self_subset_thickening ha _)

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionTen.hemisphere_topological_windows do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
