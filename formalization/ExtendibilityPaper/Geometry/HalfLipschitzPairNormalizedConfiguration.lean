import ExtendibilityPaper.Geometry.HalfLipschitzPairNormalization
import ExtendibilityPaper.Geometry.NormalizedRawRecipe
import ExtendibilityPaper.Geometry.SmoothDiskSimilarityRecipe
import ExtendibilityPaper.Geometry.BoundedComplementHomeomorph

/-! # Exact normalization of arbitrary half-Lipschitz hemisphere pairs

The original physical boundary and its bounded complementary components
determine the interior. The actual similarity restores both marked sheets,
this intrinsic interior, and every configuration region. No global chart of
the original pair or integer-degree identification is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal
namespace ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair
open NormalizedSmoothReplacement SmoothedRoundedLens
variable {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R) (a : ℝ)
variable (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1))

/-- The actual physical scale and the retained Euclidean coordinate frame. -/
def coordinateSimilarity := ambientSimilarity (0 : Ambient (n+1)) p.scale p.scale_pos
  (coordinateRotation J)

@[simp] theorem coordinateSimilarity_apply (x : Ambient (n+1)) :
    p.coordinateSimilarity J x = p.scale • coordinateRotation J x := by
  simp [coordinateSimilarity]

/-- The physical coordinate change restores each original sheet point. -/
theorem coordinateSimilarity_coordinateSheet (h : Ambient n → Ambient (n+1)) (x : Ambient n) :
    p.coordinateSimilarity J
      (ambientEquiv n (WithLp.toLp 2 (p.coordinateSheet (maxFrameOfIsometry J) h x))) = h x := by
  rw [coordinateSimilarity_apply]
  change p.scale • J ((ambientEquiv n).symm
    (ambientEquiv n (WithLp.toLp 2 (p.coordinateSheet (maxFrameOfIsometry J) h x)))) = h x
  rw [(ambientEquiv n).symm_apply_apply]
  exact p.coordinateSheet_physical (maxFrameOfIsometry J) h x

theorem coordinateLowerPatch_similarity :
    p.coordinateSimilarity J '' rawLowerPatch n
      (p.coordinateSheet (maxFrameOfIsometry J) p.lower)
      (p.coordinateSheet (maxFrameOfIsometry J) p.upper) = p.lowerSheet := by
  rw [rawLowerPatch_eq_sheet,image_image,image_image,image_image]
  change (fun x => p.coordinateSimilarity J
    (ambientEquiv n (WithLp.toLp 2 (p.coordinateSheet (maxFrameOfIsometry J) p.lower x)))) ''
      closedBall 0 1 = p.lower '' closedBall 0 1
  congr 1
  funext x
  exact p.coordinateSimilarity_coordinateSheet J p.lower x

theorem coordinateUpperPatch_similarity :
    p.coordinateSimilarity J '' rawUpperPatch n
      (p.coordinateSheet (maxFrameOfIsometry J) p.lower)
      (p.coordinateSheet (maxFrameOfIsometry J) p.upper) = p.upperSheet := by
  rw [rawUpperPatch_eq_sheet _ _ _ (p.coordinateSheets_rim _),image_image,image_image,image_image]
  change (fun x => p.coordinateSimilarity J
    (ambientEquiv n (WithLp.toLp 2 (p.coordinateSheet (maxFrameOfIsometry J) p.upper x)))) ''
      closedBall 0 1 = p.upper '' closedBall 0 1
  congr 1
  funext x
  exact p.coordinateSimilarity_coordinateSheet J p.upper x

theorem coordinateLowerThickening_physical :
    p.coordinateSimilarity J '' thickening (a/p.scale) (rawLowerPatch n
      (p.coordinateSheet (maxFrameOfIsometry J) p.lower)
      (p.coordinateSheet (maxFrameOfIsometry J) p.upper)) = thickening a p.lowerSheet := by
  change ambientSimilarity 0 p.scale p.scale_pos (coordinateRotation J) '' _ = _
  rw [←ambientSimilarity_thickening,mul_div_cancel₀ a p.scale_pos.ne']
  rw [show ambientSimilarity 0 p.scale p.scale_pos (coordinateRotation J) '' _ = p.lowerSheet
    from p.coordinateLowerPatch_similarity J]

theorem coordinateUpperThickening_physical :
    p.coordinateSimilarity J '' thickening (a/p.scale) (rawUpperPatch n
      (p.coordinateSheet (maxFrameOfIsometry J) p.lower)
      (p.coordinateSheet (maxFrameOfIsometry J) p.upper)) = thickening a p.upperSheet := by
  change ambientSimilarity 0 p.scale p.scale_pos (coordinateRotation J) '' _ = _
  rw [←ambientSimilarity_thickening,mul_div_cancel₀ a p.scale_pos.ne']
  rw [show ambientSimilarity 0 p.scale p.scale_pos (coordinateRotation J) '' _ = p.upperSheet
    from p.coordinateUpperPatch_similarity J]

variable (hf : LipschitzOnWith (1/2)
  (fun x => p.coordinateSheet (maxFrameOfIsometry J) p.lower x-(x,0))
  (closedBall (0 : Ambient n) 1))
variable (hg : LipschitzOnWith (1/2)
  (fun x => p.coordinateSheet (maxFrameOfIsometry J) p.upper x-(x,0))
  (closedBall (0 : Ambient n) 1))
variable (horder : ∀z∈diskSheetBaseHomeomorph _ hf '' ball (0 : Ambient n) 1,
  diskSheetGraphHeight _ hf z < diskSheetGraphHeight _ hg z)

include horder in
/-- The raw interior restores exactly the intrinsic bounded-component
interior of the original physical pair, without a chosen filling. -/
theorem coordinateInterior_physical :
    p.coordinateSimilarity J '' (ambientEquiv n '' rawGraphInterior hf hg) = p.interior := by
  let e := (ambientEquiv n).toHomeomorph.trans (p.coordinateSimilarity J).toHomeomorph
  have hb : e '' (WithLp.toLp 2 ''
      (p.coordinateSheet (maxFrameOfIsometry J) p.lower '' closedBall (0:Ambient n) 1 ∪
       p.coordinateSheet (maxFrameOfIsometry J) p.upper '' closedBall (0:Ambient n) 1)) = p.boundary := by
    change ((p.coordinateSimilarity J) ∘ (ambientEquiv n)) '' _ = _
    rw [Set.image_comp]
    rw [←rawPatches_union n _ _ (p.coordinateSheets_rim _),image_union,
      p.coordinateLowerPatch_similarity J,p.coordinateUpperPatch_similarity J]
    rfl
  rw [image_image]
  change e '' rawGraphInterior hf hg = boundedComplementLocus p.boundary
  rw [rawGraphInterior_eq_bounded_component_locus hf hg (p.coordinateSheets_rim _) horder]
  exact (image_boundedComplementLocus e _).trans (congrArg boundedComplementLocus hb)

/-- The normalized thickness is exactly the original thickness divided by scale. -/
abbrev normalizedConfiguration : Configuration (Ambient (n+1)) :=
  rawConfiguration n (a/p.scale)
    (p.coordinateSheet (maxFrameOfIsometry J) p.lower)
    (p.coordinateSheet (maxFrameOfIsometry J) p.upper) hf hg

theorem coordinateConfiguration_B :
    p.coordinateSimilarity J '' (p.normalizedConfiguration a J hf hg).B = (p.configuration a).B := by
  have hi : Function.Injective (p.coordinateSimilarity J) := (p.coordinateSimilarity J).injective
  change p.coordinateSimilarity J '' (_ \ _) = thickening a p.lowerSheet \ thickening a p.upperSheet
  rw [image_sdiff hi,p.coordinateLowerThickening_physical a J,p.coordinateUpperThickening_physical a J]

include horder in
theorem coordinateConfiguration_C :
    p.coordinateSimilarity J '' (p.normalizedConfiguration a J hf hg).C = (p.configuration a).C := by
  have hi : Function.Injective (p.coordinateSimilarity J) := (p.coordinateSimilarity J).injective
  change p.coordinateSimilarity J '' (_ \ (_ ∪ _)) =
    p.interior \ (thickening a p.lowerSheet ∪ thickening a p.upperSheet)
  rw [image_sdiff hi,image_union,p.coordinateInterior_physical J hf hg horder,
    p.coordinateLowerThickening_physical a J,p.coordinateUpperThickening_physical a J]

theorem coordinateConfiguration_D :
    p.coordinateSimilarity J '' (p.normalizedConfiguration a J hf hg).D = (p.configuration a).D := by
  have hi : Function.Injective (p.coordinateSimilarity J) := (p.coordinateSimilarity J).injective
  change p.coordinateSimilarity J '' (_ \ _) = thickening a p.upperSheet \ thickening a p.lowerSheet
  rw [image_sdiff hi,p.coordinateUpperThickening_physical a J,p.coordinateLowerThickening_physical a J]

theorem coordinateConfiguration_E :
    p.coordinateSimilarity J '' (p.normalizedConfiguration a J hf hg).E = (p.configuration a).E := by
  have hi : Function.Injective (p.coordinateSimilarity J) := (p.coordinateSimilarity J).injective
  change p.coordinateSimilarity J '' (_ ∩ _) = thickening a p.lowerSheet ∩ thickening a p.upperSheet
  rw [image_inter hi,p.coordinateLowerThickening_physical a J,p.coordinateUpperThickening_physical a J]

theorem coordinateConfiguration_input :
    p.coordinateSimilarity J '' (p.normalizedConfiguration a J hf hg).input = (p.configuration a).input := by
  simp only [Configuration.input,image_union,p.coordinateConfiguration_B a J hf hg,
    p.coordinateConfiguration_E a J hf hg]

include horder in
theorem coordinateConfiguration_output :
    p.coordinateSimilarity J '' (p.normalizedConfiguration a J hf hg).output = (p.configuration a).output := by
  simp only [Configuration.output,image_union,p.coordinateConfiguration_B a J hf hg,
    p.coordinateConfiguration_C a J hf hg horder]

theorem coordinateConfiguration_discardedSide :
    p.coordinateSimilarity J '' (p.normalizedConfiguration a J hf hg).discardedSide =
      (p.configuration a).discardedSide := by
  simp only [Configuration.discardedSide,image_union,p.coordinateConfiguration_D a J hf hg,
    p.coordinateConfiguration_E a J hf hg]

include horder in
theorem coordinateConfiguration_support :
    p.coordinateSimilarity J '' (p.normalizedConfiguration a J hf hg).support = (p.configuration a).support := by
  simp only [Configuration.support,image_union,p.coordinateConfiguration_B a J hf hg,
    p.coordinateConfiguration_C a J hf hg horder,p.coordinateConfiguration_D a J hf hg,
    p.coordinateConfiguration_E a J hf hg]

end ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateSimilarity,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateSimilarity_apply,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateSimilarity_coordinateSheet,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateLowerPatch_similarity,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateUpperPatch_similarity,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateLowerThickening_physical,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateUpperThickening_physical,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateInterior_physical,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.normalizedConfiguration,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateConfiguration_B,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateConfiguration_C,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateConfiguration_D,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateConfiguration_E,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateConfiguration_input,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateConfiguration_output,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateConfiguration_discardedSide,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateConfiguration_support] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
