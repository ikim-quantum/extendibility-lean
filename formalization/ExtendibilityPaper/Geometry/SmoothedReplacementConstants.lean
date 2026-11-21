import ExtendibilityPaper.Geometry.SmoothedRoundedLensShape
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-! # One explicit normalized smooth-replacement constant

For 0<t≤1 we fix ρ=η=t/32 and b=t/4. The constant below is chosen
before geometric or quantum data and leaves a factor-two tameness margin.
This module does not assert the still-separate configuration comparison.
-/
noncomputable section
open Set Metric
open scoped NNReal
namespace ExtendibilityPaper.Geometry

/-- A dimension-only constant with slack for both surface and equator scales. -/
def smoothedReplacementConstant (d : ℕ) : ℝ :=
  min (1/8) (min (smoothedRoundedLensReachCoefficient d/128)
    ((1/(36*(mollifierSecondDerivativeConstant d:ℝ)+32))/64))

theorem smoothedReplacementConstant_pos (d : ℕ) : 0<smoothedReplacementConstant d := by
  have hc := smoothedRoundedLensReachCoefficient_pos d
  unfold smoothedReplacementConstant
  positivity

theorem smoothedReplacementConstant_le_eighth (d : ℕ) : smoothedReplacementConstant d≤1/8 :=
  min_le_left _ _

theorem smoothedReplacementConstant_surface (d : ℕ) :
    128*smoothedReplacementConstant d≤smoothedRoundedLensReachCoefficient d := by
  have hh : smoothedReplacementConstant d≤smoothedRoundedLensReachCoefficient d/128 :=
    (min_le_right _ _).trans (min_le_left _ _)
  linarith

theorem smoothedReplacementConstant_equator (d : ℕ) :
    64*smoothedReplacementConstant d≤1/(36*(mollifierSecondDerivativeConstant d:ℝ)+32) := by
  have hh : smoothedReplacementConstant d≤(1/(36*(mollifierSecondDerivativeConstant d:ℝ)+32))/64 :=
    (min_le_right _ _).trans (min_le_right _ _)
  linarith

/-- Every normalized scale condition is discharged by the fixed choices. -/
theorem smoothedReplacement_parameters {t : ℝ} (ht : 0<t) (ht1 : t≤1) :
    0<t/32 ∧ t/32≤1/8 ∧ 4*(t/32)≤t/4 ∧
      t/32≤(t/4)/8 ∧ t/4+4*(t/32)=3*t/8 := by
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · ring

/-- The actual collar/normal-strip radius dominates twice the chosen
replacement scale. The calculation uses the same constructed derivative constant. -/
theorem smoothedReplacement_collar_radius (d : ℕ) {t : ℝ} (ht : 0<t) (ht1 : t≤1) :
    2*smoothedReplacementConstant d*t ≤
      1/(20*(smoothedRoundedLensDerivativeConstant d (t/32) (t/32)
        (by positivity) (by positivity):ℝ)) := by
  have hrad := smoothedRoundedLens_scaledRadius_le d (show 0<t/32 by positivity)
    (show t/32≤1 by linarith)
  have hc := mul_le_mul_of_nonneg_right (smoothedReplacementConstant_surface d) ht.le
  have hh : (1/(10*(smoothedRoundedLensDerivativeConstant d (t/32) (t/32)
      (by positivity) (by positivity):ℝ)))/2 =
      1/(20*(smoothedRoundedLensDerivativeConstant d (t/32) (t/32)
      (by positivity) (by positivity):ℝ)) := by ring
  rw [← hh]
  nlinarith [mul_pos (smoothedReplacementConstant_pos d) ht]

/-- The actual equator reach radius dominates twice the chosen scale. -/
theorem smoothedReplacement_equator_radius (d : ℕ) {t : ℝ} (ht : 0<t) :
    2*smoothedReplacementConstant d*t≤(t/32)/(36*(mollifierSecondDerivativeConstant d:ℝ)+32) := by
  have hh := mul_le_mul_of_nonneg_right (smoothedReplacementConstant_equator d) ht.le
  calc
    _ ≤ (1/(36*(mollifierSecondDerivativeConstant d:ℝ)+32))*t/32 := by linarith
    _ = _ := by ring

variable {d : ℕ} {t : ℝ} (ht : 0<t) (ht1 : t≤1)
variable {f g : Ambient d → Ambient d×ℝ}
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)
include hfg horder ht ht1

/-- Genuine surface reach at the normalized dimension-only replacement scale. -/
theorem smoothedReplacement_surface_hasReach :
    HasReach {p | smoothedRoundedLensFunction d (t/32) (by positivity) f g hf hg (t/32) (t/4) p=0}
      (2*smoothedReplacementConstant d*t) := by
  have hs := smoothedReplacement_parameters ht ht1
  intro z hz
  apply smoothedRoundedLens_scaled_unique_nearest hs.1 hf hg hfg horder hs.2.1 hs.2.2.1 z
  apply thickening_mono (E:={p | smoothedRoundedLensFunction d (t/32) hs.1 f g hf hg (t/32) (t/4) p=0}) _ hz
  have hh := mul_le_mul_of_nonneg_right (smoothedReplacementConstant_surface d) ht.le
  nlinarith [mul_pos (smoothedReplacementConstant_pos d) ht]

omit hfg horder in
/-- Genuine equator reach for the same literal smoothing and same constant. -/
theorem smoothedReplacement_equator_hasReach :
    HasReach (smoothedEquator d (t/32) f g hf hg) (2*smoothedReplacementConstant d*t) := by
  intro z hz
  apply smoothedEquator_unique_nearest d (show 0<t/32 by positivity)
    (show t/32≤1 by linarith) f g hf hg z
  exact thickening_mono (smoothedReplacement_equator_radius d ht) _ hz
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.smoothedReplacementConstant_pos,
      ``ExtendibilityPaper.Geometry.smoothedReplacement_parameters,
      ``ExtendibilityPaper.Geometry.smoothedReplacement_collar_radius,
      ``ExtendibilityPaper.Geometry.smoothedReplacement_surface_hasReach,
      ``ExtendibilityPaper.Geometry.smoothedReplacement_equator_hasReach] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
