import ExtendibilityPaper.Geometry.NormalizedRawPatches
import ExtendibilityPaper.Geometry.RawGraphLensTopology

/-! The literal normalized raw four-region configuration. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry.NormalizedSmoothReplacement
open MicroRecipe SmoothedRoundedLens

def rawConfiguration (d : ℕ) (t : ℝ) (f g : Ambient d → Ambient d × ℝ)
    (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
    (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1)) :
    Configuration (Ambient (d+1)) :=
  Configuration.fromRegions (ambientEquiv d '' rawGraphInterior hf hg)
    (thickening t (rawLowerPatch d f g)) (thickening t (rawUpperPatch d f g))

theorem rawConfiguration_support (d : ℕ) (t : ℝ) (f g : Ambient d → Ambient d × ℝ)
    (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
    (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1)) :
    (rawConfiguration d t f g hf hg).support =
      (ambientEquiv d '' rawGraphInterior hf hg) ∪ thickening t (rawLowerPatch d f g) ∪
        thickening t (rawUpperPatch d f g) := Configuration.fromRegions_support _ _ _
end ExtendibilityPaper.Geometry.NormalizedSmoothReplacement

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.rawConfiguration,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.rawConfiguration_support] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
