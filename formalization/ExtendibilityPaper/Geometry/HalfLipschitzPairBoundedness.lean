import ExtendibilityPaper.Geometry.HalfLipschitzPairNormalizedConfiguration
import ExtendibilityPaper.Geometry.HalfLipschitzPairEmbedding

/-! # Every actual hemisphere-pair configuration has bounded support

The enclosed interior is transported from the bounded raw graph lens.
This includes physical dimension one, with arbitrary endpoint separation.
No bound in terms of the nominal radius is needed to construct its finite
spin-system reference.
-/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair
open SmoothedRoundedLens
variable {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R)

theorem interior_isBounded : Bornology.IsBounded p.interior := by
  obtain ⟨J,_hJ,hf,hg,hfg,horder⟩ := p.exists_orderedIsometricRoundedLensData
  rw [←p.coordinateInterior_physical J hf hg horder]
  have hsub : rawGraphInterior hf hg ⊆ rawGraphLens hf hg := by
    rw [←rawGraphInterior_closure hf hg hfg horder]
    exact subset_closure
  exact (((rawGraphLens_isCompact hf hg hfg horder).image (ambientEquiv n).continuous).image
    (p.coordinateSimilarity J).continuous).isBounded.subset (image_mono (image_mono hsub))

/-- Every thickness has a genuine finite full-configuration reference,
including values outside the original microscopic thickness window. -/
theorem configuration_isBounded (a : ℝ) :
    Bornology.IsBounded (p.configuration a).support := by
  rw [configuration,Configuration.fromRegions_support]
  exact (p.interior_isBounded.union p.isCompact_lowerSheet.isBounded.thickening).union
    p.isCompact_upperSheet.isBounded.thickening

end ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair

namespace ExtendibilityPaper.Geometry.MicroRecipe

/-- Every test in the full paired-hemisphere family has bounded support. -/
theorem halfLipschitzConfigurations_support_isBounded {n : ℕ} {a R : ℝ}
    {q : Configuration (Ambient (n+1))} (hq : q∈halfLipschitzConfigurations n a R) :
    Bornology.IsBounded q.support := by
  obtain ⟨p,rfl⟩ := hq
  exact p.configuration_isBounded a

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.interior_isBounded,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.configuration_isBounded,
      ``ExtendibilityPaper.Geometry.MicroRecipe.halfLipschitzConfigurations_support_isBounded] do
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
