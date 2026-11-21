import ExtendibilityPaper.Geometry.NormalizedSmoothReplacement
import ExtendibilityPaper.Geometry.SmoothDiskInnerNeighborhood
import ExtendibilityPaper.Geometry.SmoothDiskOpenNeighborhood

/-! Two literal offset-region ball conclusions for the constructed smooth
replacement. C is a closed ball and BCDE is an open ball with the original
neighborhood convention. No claim about the mixed-boundary BC/CD regions is
made here. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry.NormalizedSmoothReplacement
open MicroRecipe SmoothedRoundedLens
variable (d : ℕ) (t : ℝ) (ht : 0<t) (ht1 : t≤1)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)
local notation "F" => replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder

/-- The two exact ball types forced by the manuscript's open thickenings,
for every thickness in the same fixed dimension-only replacement window. -/
theorem configuration_ball_topology {a : ℝ} (ha : 0<a)
    (hat : a≤smoothedReplacementConstant d*t) :
    Nonempty (RoundBall.Source (d+1) ≃ₜ ((F).configuration (Fin.last d) a).C) ∧
    Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ ((F).configuration (Fin.last d) a).support) := by
  obtain ⟨hR,normal,hcurv,hTube⟩ :=
    replacementDiskEmbedding_isTameBoundary d t ht ht1 f g hf hg hfg horder
  have haR : a<2*smoothedReplacementConstant d*t := by
    have hp := mul_pos (smoothedReplacementConstant_pos d) ht
    linarith
  exact ⟨⟨(F).configurationCBallHomeomorph normal hR hTube (Fin.last d) ha haR⟩,
    ⟨(F).configurationSupportBallHomeomorph normal hR hTube (Fin.last d) ha haR⟩⟩

end ExtendibilityPaper.Geometry.NormalizedSmoothReplacement

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_ball_topology
  unless (← getEnv).contains decl do
    throwError "Missing audited declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
