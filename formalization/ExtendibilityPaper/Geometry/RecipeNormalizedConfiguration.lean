import ExtendibilityPaper.Geometry.RecipeRawGraphLens
import ExtendibilityPaper.Geometry.RecipeRoundedLensIsometric
import ExtendibilityPaper.Geometry.NormalizedRawRecipe
import ExtendibilityPaper.Geometry.SmoothDiskSimilarityRecipe

/-! # Exact restoration of the normalized raw configuration

The actual physical similarity restores the original interior, both marked
sheets, and every one of the four configuration regions. The normalized
thickness is exactly the original thickness divided by the physical scale;
there is no clipping, replacement of the interior, or relabeling of sheets.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal
namespace ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe
open NormalizedSmoothReplacement SmoothedRoundedLens
variable {n : ℕ} {a R : ℝ}
variable (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) a R)
variable (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1))

/-- Restore the physical scale and the retained Euclidean coordinate frame. -/
def coordinateSimilarity := ambientSimilarity (0 : Ambient (n+1)) p.scale p.scale_pos
  (coordinateRotation J)

@[simp] theorem coordinateSimilarity_apply (x : Ambient (n+1)) :
    p.coordinateSimilarity J x = p.scale • coordinateRotation J x := by
  simp [coordinateSimilarity]

/-- The normalization homeomorphism is undone pointwise, throughout the lens. -/
theorem coordinateSimilarity_normalizedChart (z : Ambient n × ℝ) :
    p.coordinateSimilarity J (ambientEquiv n (p.normalizedChart (maxFrameOfIsometry J) z)) =
      p.chart z := by
  simp [coordinateSimilarity_apply,coordinateRotation,normalizedChart_apply,
    maxFrameOfIsometry_symm_apply,smul_smul,p.scale_pos.ne']

theorem coordinateLowerPatch_similarity :
    p.coordinateSimilarity J '' rawLowerPatch n
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower)
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper) = p.lowerSheet := by
  have hfun : (p.coordinateSimilarity J : Ambient (n+1) → Ambient (n+1)) =
      fun x => p.scale • coordinateRotation J x := funext (p.coordinateSimilarity_apply J)
  rw [hfun]
  exact p.coordinateLowerPatch_physical J

theorem coordinateUpperPatch_similarity :
    p.coordinateSimilarity J '' rawUpperPatch n
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower)
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper) = p.upperSheet := by
  have hfun : (p.coordinateSimilarity J : Ambient (n+1) → Ambient (n+1)) =
      fun x => p.scale • coordinateRotation J x := funext (p.coordinateSimilarity_apply J)
  rw [hfun]
  exact p.coordinateUpperPatch_physical J

theorem coordinateLowerThickening_physical :
    p.coordinateSimilarity J '' thickening (a/p.scale) (rawLowerPatch n
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower)
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper)) =
      thickening a p.lowerSheet := by
  change ambientSimilarity 0 p.scale p.scale_pos (coordinateRotation J) '' _ = _
  rw [← ambientSimilarity_thickening, mul_div_cancel₀ a p.scale_pos.ne']
  rw [show ambientSimilarity 0 p.scale p.scale_pos (coordinateRotation J) '' _ = p.lowerSheet
    from p.coordinateLowerPatch_similarity J]

theorem coordinateUpperThickening_physical :
    p.coordinateSimilarity J '' thickening (a/p.scale) (rawUpperPatch n
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower)
      (p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper)) =
      thickening a p.upperSheet := by
  change ambientSimilarity 0 p.scale p.scale_pos (coordinateRotation J) '' _ = _
  rw [← ambientSimilarity_thickening, mul_div_cancel₀ a p.scale_pos.ne']
  rw [show ambientSimilarity 0 p.scale p.scale_pos (coordinateRotation J) '' _ = p.upperSheet
    from p.coordinateUpperPatch_similarity J]

variable (hf : LipschitzOnWith (1/2)
  (fun x => p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower x-(x,0))
  (closedBall (0 : Ambient n) 1))
variable (hg : LipschitzOnWith (1/2)
  (fun x => p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper x-(x,0))
  (closedBall (0 : Ambient n) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph _ hf '' ball (0 : Ambient n) 1,
  diskSheetGraphHeight _ hf z < diskSheetGraphHeight _ hg z)

include horder in
/-- The bounded raw graph interior restores the actual original lens interior. -/
theorem coordinateInterior_physical :
    p.coordinateSimilarity J '' (ambientEquiv n '' rawGraphInterior hf hg) = p.interior := by
  rw [← p.normalizedChart_interior (maxFrameOfIsometry J) hf hg horder,image_image,image_image]
  change (fun z => p.coordinateSimilarity J
      (ambientEquiv n (p.normalizedChart (maxFrameOfIsometry J) z))) '' p.lens.interior = _
  have he := funext (p.coordinateSimilarity_normalizedChart J)
  rw [he]
  rfl

/-- The normalized thickness remains exactly `a / p.scale`. -/
abbrev normalizedConfiguration : Configuration (Ambient (n+1)) :=
  rawConfiguration n (a/p.scale)
    (p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower)
    (p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper) hf hg

theorem coordinateConfiguration_B :
    p.coordinateSimilarity J '' (p.normalizedConfiguration J hf hg).B = p.configuration.B := by
  have hi : Function.Injective (p.coordinateSimilarity J) := (p.coordinateSimilarity J).injective
  change p.coordinateSimilarity J '' (_ \ _) = thickening a p.lowerSheet \ thickening a p.upperSheet
  rw [image_sdiff hi,
    p.coordinateLowerThickening_physical J,p.coordinateUpperThickening_physical J]

include horder in
theorem coordinateConfiguration_C :
    p.coordinateSimilarity J '' (p.normalizedConfiguration J hf hg).C = p.configuration.C := by
  have hi : Function.Injective (p.coordinateSimilarity J) := (p.coordinateSimilarity J).injective
  change p.coordinateSimilarity J '' (_ \ (_ ∪ _)) =
    p.interior \ (thickening a p.lowerSheet ∪ thickening a p.upperSheet)
  rw [image_sdiff hi,image_union,
    p.coordinateInterior_physical J hf hg horder,
    p.coordinateLowerThickening_physical J,p.coordinateUpperThickening_physical J]

theorem coordinateConfiguration_D :
    p.coordinateSimilarity J '' (p.normalizedConfiguration J hf hg).D = p.configuration.D := by
  have hi : Function.Injective (p.coordinateSimilarity J) := (p.coordinateSimilarity J).injective
  change p.coordinateSimilarity J '' (_ \ _) = thickening a p.upperSheet \ thickening a p.lowerSheet
  rw [image_sdiff hi,
    p.coordinateUpperThickening_physical J,p.coordinateLowerThickening_physical J]

theorem coordinateConfiguration_E :
    p.coordinateSimilarity J '' (p.normalizedConfiguration J hf hg).E = p.configuration.E := by
  have hi : Function.Injective (p.coordinateSimilarity J) := (p.coordinateSimilarity J).injective
  change p.coordinateSimilarity J '' (_ ∩ _) = thickening a p.lowerSheet ∩ thickening a p.upperSheet
  rw [image_inter hi,
    p.coordinateLowerThickening_physical J,p.coordinateUpperThickening_physical J]

theorem coordinateConfiguration_input :
    p.coordinateSimilarity J '' (p.normalizedConfiguration J hf hg).input = p.configuration.input := by
  simp only [Configuration.input,image_union,p.coordinateConfiguration_B J hf hg,
    p.coordinateConfiguration_E J hf hg]

include horder in
theorem coordinateConfiguration_output :
    p.coordinateSimilarity J '' (p.normalizedConfiguration J hf hg).output = p.configuration.output := by
  simp only [Configuration.output,image_union,p.coordinateConfiguration_B J hf hg,
    p.coordinateConfiguration_C J hf hg horder]

theorem coordinateConfiguration_discardedSide :
    p.coordinateSimilarity J '' (p.normalizedConfiguration J hf hg).discardedSide =
      p.configuration.discardedSide := by
  simp only [Configuration.discardedSide,image_union,p.coordinateConfiguration_D J hf hg,
    p.coordinateConfiguration_E J hf hg]

include horder in
theorem coordinateConfiguration_support :
    p.coordinateSimilarity J '' (p.normalizedConfiguration J hf hg).support = p.configuration.support := by
  simp only [Configuration.support,image_union,p.coordinateConfiguration_B J hf hg,
    p.coordinateConfiguration_C J hf hg horder,p.coordinateConfiguration_D J hf hg,
    p.coordinateConfiguration_E J hf hg]

end ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateSimilarity_apply,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateSimilarity_normalizedChart,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateLowerPatch_similarity,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateUpperPatch_similarity,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateLowerThickening_physical,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateUpperThickening_physical,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateInterior_physical,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateConfiguration_B,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateConfiguration_C,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateConfiguration_D,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateConfiguration_E,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateConfiguration_input,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateConfiguration_output,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateConfiguration_discardedSide,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateConfiguration_support] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
