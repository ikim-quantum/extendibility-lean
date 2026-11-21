import ExtendibilityPaper.Geometry.RecipeNormalizedConfiguration
import ExtendibilityPaper.Geometry.NormalizedReplacementComparison
import ExtendibilityPaper.Geometry.SmoothDiskSimilarityTopology

/-! # A smooth replacement for the actual physical raw recipe

The orthogonal frame and its orientation are derived from the raw recipe.
The normalized disk is then restored to physical space, and all four order
inclusions refer to the original, unchanged physical configuration. The disk
is chosen once, before any later thickness. The literal core is a closed
ball and the full support is an open ball; mixed-boundary BC/CD topology and
the manuscript's linking-degree frontend are separate questions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe
open SmoothedRoundedLens NormalizedSmoothReplacement
variable {d : ℕ} {a R : ℝ}
variable (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) a R)

/-- An actual replacement for the original physical configuration, with
no supplied frame, normalized sheets, graph order, or geometric certificate. -/
theorem exists_smoothReplacement (haScale : a≤p.scale) :
    ∃ F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (2*smoothedReplacementConstant d*a) ∧
      HasReach (F.equator (Fin.last d)) (2*smoothedReplacementConstant d*a) ∧
      ∀ b, 0<b → b≤smoothedReplacementConstant d*a →
        Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
        Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) b).C) ∧
        Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) b).support) := by
  obtain ⟨J,hJ,hf,hg,hfg,horder⟩ := p.exists_orderedIsometricRoundedLensData
  let f := p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower
  let g := p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper
  have ht : 0<a/p.scale := div_pos p.thickness_pos p.scale_pos
  have ht1 : a/p.scale≤1 := (div_le_one p.scale_pos).mpr haScale
  let F₀ := replacementDiskEmbedding d (a/p.scale) ht ht1 f g hf hg hfg horder
  let L := coordinateRotation J
  let F := F₀.similarity 0 p.scale p.scale_pos L
  have htame₀ := replacementDiskEmbedding_isTameBoundary d (a/p.scale) ht ht1 f g hf hg hfg horder
  have hreach₀ := replacementDiskEmbedding_equator_hasReach d (a/p.scale) ht ht1 f g hf hg hfg horder
  have hscale : p.scale*(2*smoothedReplacementConstant d*(a/p.scale))=
      2*smoothedReplacementConstant d*a := by field_simp [p.scale_pos.ne']
  refine ⟨F,?_,?_,?_⟩
  · have h := SmoothDiskEmbedding.IsTameBoundary.similarity F₀ 0 p.scale p.scale_pos L htame₀
    rw [hscale] at h
    exact h
  · have h := F₀.similarity_equator_hasReach 0 p.scale p.scale_pos L (Fin.last d) hreach₀
    rw [hscale] at h
    exact h
  · intro b hb hba
    have hb' : 0<b/p.scale := div_pos hb p.scale_pos
    have hba' : b/p.scale≤smoothedReplacementConstant d*(a/p.scale) := by
      calc
        b/p.scale ≤ (smoothedReplacementConstant d*a)/p.scale :=
          div_le_div_of_nonneg_right hba p.scale_pos.le
        _ = _ := by ring
    have hstrong := configuration_stronger d (a/p.scale) ht ht1 f g hf hg hfg horder hb' hba'
    obtain ⟨hcore,hsupport⟩ := configuration_ball_topology d (a/p.scale) ht ht1 f g hf hg hfg horder hb' hba'
    have hbscale : p.scale*(b/p.scale)=b := mul_div_cancel₀ b p.scale_pos.ne'
    refine ⟨?_,?_,?_⟩
    · constructor
      · have h := image_mono (f := p.coordinateSimilarity J) hstrong.input_subset
        rw [p.coordinateConfiguration_input J hf hg] at h
        have he := F₀.similarity_configuration_input 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
        rw [hbscale] at he
        rw [he]
        exact h
      · have h := image_mono (f := p.coordinateSimilarity J) hstrong.discarded_subset
        rw [p.coordinateConfiguration_discardedSide J hf hg] at h
        have he := F₀.similarity_configuration_discardedSide 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
        rw [hbscale] at he
        rw [he]
        exact h
      · have h := image_mono (f := p.coordinateSimilarity J) hstrong.interior_subset
        rw [p.coordinateConfiguration_C J hf hg horder] at h
        have he := F₀.similarity_configuration_C 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
        rw [hbscale] at he
        rw [he]
        exact h
      · have h := image_mono (f := p.coordinateSimilarity J) hstrong.support_subset
        rw [p.coordinateConfiguration_support J hf hg horder] at h
        have he := F₀.similarity_configuration_support 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
        rw [hbscale] at he
        rw [he]
        exact h
    · obtain ⟨eC⟩ := hcore
      refine ⟨(eC.trans
        (F₀.similarity_coreHomeomorph 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale))).trans
          (Homeomorph.setCongr ?_)⟩
      change (F.configuration (Fin.last d) (p.scale*(b/p.scale))).C = _
      rw [hbscale]
    · obtain ⟨eS⟩ := hsupport
      refine ⟨(eS.trans
        (F₀.similarity_supportHomeomorph 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale))).trans
          (Homeomorph.setCongr ?_)⟩
      change (F.configuration (Fin.last d) (p.scale*(b/p.scale))).support = _
      rw [hbscale]

end ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe

namespace ExtendibilityPaper.Geometry
open MicroRecipe SmoothedRoundedLens
/-- One dimension-only constant for all actual physical raw recipes.
The explicit small-thickness condition is r₀≤r₁/6. -/
theorem exists_uniform_rawRecipe_smoothReplacement (d : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ (r₀ r₁ : ℝ)
      (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) r₀ r₁),
      r₀≤r₁/6 → ∃ F : SmoothDiskEmbedding (d+1),
        F.IsTameBoundary (2*c*r₀) ∧ HasReach (F.equator (Fin.last d)) (2*c*r₀) ∧
        ∀ b, 0<b → b≤c*r₀ →
          Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
          Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) b).C) ∧
          Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) b).support) :=
  ⟨smoothedReplacementConstant d,smoothedReplacementConstant_pos d,
    fun _ _ p h => p.exists_smoothReplacement h⟩
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smoothReplacement,
      ``ExtendibilityPaper.Geometry.exists_uniform_rawRecipe_smoothReplacement] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
