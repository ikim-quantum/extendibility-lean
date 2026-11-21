import ExtendibilityPaper.Geometry.HasReachIsometry
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDisk
import ExtendibilityPaper.Geometry.SmoothedReplacementConstants

/-! # Actual marked reach and normalized tameness of the smooth replacement disk

The equator is the literal isometric image proved for the actual disk
embedding. Its reach is transported without a nonemptiness premise. One
normalized disk has both boundary tameness and equator reach at the same
explicit dimension-only scale, with factor-two slack.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothedRoundedLens

section General
variable (d : ℕ) (ρ : ℝ) (hρ : 0<ρ)
variable (f g : Ambient d → Ambient d×ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (η b : ℝ) (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)
variable (hη : 0<η) (hηsmall : η≤1/8) (hb : 4*η≤b)

/-- Reach of the actual disk equator, including the empty equator when d=0. -/
theorem diskEmbedding_equator_hasReach (hρ1 : ρ≤1) :
    HasReach ((diskEmbedding d ρ hρ f g hf hg η b hfg horder hη hηsmall hb).equator (Fin.last d))
      (ρ/(36*(mollifierSecondDerivativeConstant d:ℝ)+32)) := by
  rw [diskEmbedding_equator]
  exact (show HasReach (smoothedEquator d ρ f g hf hg)
      (ρ/(36*(mollifierSecondDerivativeConstant d:ℝ)+32)) from
    smoothedEquator_unique_nearest d hρ hρ1 f g hf hg).isometryEquiv (ambientEquiv d).toIsometryEquiv
end General

section Normalized
variable (d : ℕ) (t : ℝ) (ht : 0<t) (ht1 : t≤1)
variable (f g : Ambient d → Ambient d×ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)

/-- The single actual normalized replacement disk; no fresh geometric choices. -/
def replacementDiskEmbedding : SmoothDiskEmbedding (d+1) :=
  diskEmbedding d (t/32) (by positivity) f g hf hg (t/32) (t/4) hfg horder
    (by positivity) (by linarith) (by linarith)

local notation "F" => replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder
local notation "R" => 2*smoothedReplacementConstant d*t

theorem replacementDiskEmbedding_isTameBoundary : (F).IsTameBoundary R := by
  apply (diskEmbedding_isTameBoundary d (t/32) (by positivity) f g hf hg
    (t/32) (t/4) hfg horder (by positivity) (by linarith) (by linarith)).mono
      (by positivity [smoothedReplacementConstant_pos d])
  exact smoothedReplacement_collar_radius d ht ht1

theorem replacementDiskEmbedding_equator_hasReach : HasReach ((F).equator (Fin.last d)) R := by
  change HasReach ((diskEmbedding d (t/32) (by positivity) f g hf hg
    (t/32) (t/4) hfg horder (by positivity) (by linarith) (by linarith)).equator (Fin.last d)) R
  rw [diskEmbedding_equator]
  exact (smoothedReplacement_equator_hasReach ht ht1 hf hg).isometryEquiv (ambientEquiv d).toIsometryEquiv

/-- Both geometric conditions hold for the same actual normalized disk and
same fixed constant, before any quantum configuration is formed. -/
theorem replacementDiskEmbedding_tame_and_reach :
    (F).IsTameBoundary R ∧ HasReach ((F).equator (Fin.last d)) R :=
  ⟨replacementDiskEmbedding_isTameBoundary d t ht ht1 f g hf hg hfg horder,
    replacementDiskEmbedding_equator_hasReach d t ht ht1 f g hf hg hfg horder⟩

end Normalized
end ExtendibilityPaper.Geometry.SmoothedRoundedLens

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothedRoundedLens.diskEmbedding_equator_hasReach,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.replacementDiskEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.replacementDiskEmbedding_isTameBoundary,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.replacementDiskEmbedding_equator_hasReach,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.replacementDiskEmbedding_tame_and_reach] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
