import ExtendibilityPaper.Quantum.SmoothedDiskCopyGeometry
import ExtendibilityPaper.Quantum.MicroRecipeWindow

/-!
# The smoothed-copy configuration is the original ambient configuration

Full geometric support containment identifies all four finite regions.
The copy construction therefore retains the original ambient BCDE target,
and its finite or global reference tests require no supplied equality premise.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.SmoothedDiskCopyGeometry
open Geometry Geometry.MicroRecipe
universe u
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (F : SmoothDiskEmbedding d) (i : Fin d) (X₀ : Set (Ambient d))
variable [CompactSpace X₀] {a : ℝ}
variable (hfull : (F.configuration i a).support ⊆ X₀)
local notation "hX" => (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace X₀))

/-- Equality of the entire four-region configuration, not just its support. -/
theorem configuration_eq_ambient :
    configuration H F i X₀ (a:=a) =
      (F.configuration i a).ambientConfiguration H ((hX).isBounded.subset hfull) :=
  (F.configuration i a).toFinite_regionSites_eq_ambientConfiguration H (hX).isBounded hfull

end ExtendibilityPaper.SmoothedDiskCopyGeometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SmoothedDiskCopyGeometry.configuration_eq_ambient] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
