import ExtendibilityPaper.Geometry.SmoothedRoundedLens
import Mathlib.Topology.Order.IntermediateValue

/-! A concrete interior point and actual boundary point of the rounded lens.
These statements include horizontal dimension zero and do not obtain
nonemptiness from a presumed ball parametrization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace ExtendibilityPaper.Geometry

variable {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
variable {f g : Ambient d → Ambient d × ℝ}
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)

def smoothedRoundedLensCenter : WithLp 2 (Ambient d × ℝ) :=
  WithLp.toLp 2 (smoothedSheetBase d ρ f 0,
    (smoothedSheetHeight d ρ f hf (smoothedSheetBase d ρ f 0) +
      smoothedSheetHeight d ρ g hg (smoothedSheetBase d ρ f 0))/2)

theorem smoothedLensSide_at_center :
    smoothedLensSide d ρ hρ f hf (smoothedSheetBase d ρ f 0) = -1 := by
  unfold smoothedLensSide nearIdentityDiskDefiningFunction
  rw [nearIdentityInverse_left (g := smoothedSheetBase d ρ f)]
  norm_num

include hfg horder

/-- The base center and midpoint height are strictly inside the literal
rounded sublevel whenever the rounding is smaller than both unit radius and gap. -/
theorem smoothedRoundedLensFunction_center_neg {η b : ℝ} (hη : 0 < η)
    (hηsmall : η < 1) (hb : η < b) :
    smoothedRoundedLensFunction d ρ hρ f g hf hg η b (smoothedRoundedLensCenter (ρ := ρ) hf hg) < 0 := by
  let z := smoothedSheetBase d ρ f 0
  let l := smoothedSheetHeight d ρ f hf z
  let u := smoothedSheetHeight d ρ g hg z
  have hlu : l ≤ u := smoothedSheetHeight_le ρ hf hg hfg horder z
  have hside : smoothedLensSide d ρ hρ f hf z = -1 := smoothedLensSide_at_center hρ hf
  have hh := roundedGraphLensFunction_le_max_add hη b (smoothedLensSide d ρ hρ f hf)
    (smoothedSheetHeight d ρ f hf) (smoothedSheetHeight d ρ g hg)
    (smoothedRoundedLensCenter (ρ := ρ) hf hg)
  change smoothedRoundedLensFunction d ρ hρ f g hf hg η b (smoothedRoundedLensCenter (ρ := ρ) hf hg) ≤
    max (smoothedLensSide d ρ hρ f hf z) (max (l-b-(l+u)/2) ((l+u)/2-u-b)) + η at hh
  rw [hside] at hh
  have hm : max (-1:ℝ) (max (l-b-(l+u)/2) ((l+u)/2-u-b)) < -η :=
    max_lt (by linarith) (max_lt (by linarith) (by linarith))
  linarith

theorem smoothedRoundedLensCenter_mem_interior {η b : ℝ} (hη : 0 < η)
    (hηsmall : η < 1) (hb : η < b) :
    smoothedRoundedLensCenter (ρ := ρ) hf hg ∈ interior (smoothedRoundedLens d ρ hρ f g hf hg η b) := by
  apply mem_interior.mpr
  refine ⟨{p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p < 0},
    (fun p hp => show smoothedRoundedLensFunction d ρ hρ f g hf hg η b p ≤ 0 from hp.le),
    ?_, smoothedRoundedLensFunction_center_neg hρ hf hg hfg horder hη hηsmall hb⟩
  exact isOpen_lt (smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b).continuous continuous_const

/-- A genuine zero-level point follows by intermediate value on a vertical
line from the explicit interior point to a point beyond the upper cap. -/
theorem smoothedRoundedLens_level_nonempty {η b : ℝ} (hη : 0 < η)
    (hηsmall : η < 1) (hb : η < b) :
    {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p = 0}.Nonempty := by
  let z := smoothedSheetBase d ρ f 0
  let l := smoothedSheetHeight d ρ f hf z
  let u := smoothedSheetHeight d ρ g hg z
  let F : ℝ → ℝ := fun t => smoothedRoundedLensFunction d ρ hρ f g hf hg η b (WithLp.toLp 2 (z,t))
  have hlu : l ≤ u := smoothedSheetHeight_le ρ hf hg hfg horder z
  have hinterval : (l+u)/2 ≤ u+b+1 := by linarith
  have hc : Continuous F :=
    (smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b).continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient d) ℝ).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
  have hlo : F ((l+u)/2) < 0 :=
    smoothedRoundedLensFunction_center_neg hρ hf hg hfg horder hη hηsmall hb
  have hhi : 0 ≤ F (u+b+1) := by
    have hh := (roundedGraphLensFunction_constraints hη b (smoothedLensSide d ρ hρ f hf)
      (smoothedSheetHeight d ρ f hf) (smoothedSheetHeight d ρ g hg)
      (WithLp.toLp 2 (z,u+b+1))).2.2
    change (u+b+1)-u-b ≤ F (u+b+1) at hh
    linarith
  obtain ⟨t, _ht, hzero⟩ := intermediate_value_Icc hinterval hc.continuousOn ⟨hlo.le,hhi⟩
  exact ⟨WithLp.toLp 2 (z,t), hzero⟩

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.smoothedLensSide_at_center,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensFunction_center_neg,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensCenter_mem_interior,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_level_nonempty] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
