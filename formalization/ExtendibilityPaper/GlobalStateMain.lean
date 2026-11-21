import ExtendibilityPaper.MainScaleConstants
import ExtendibilityPaper.Quantum.GlobalStateExistence

/-! Global-state existence with the common dimension-only constants. -/
noncomputable section
namespace ExtendibilityPaper
open Geometry Geometry.MicroRecipe
universe u
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {R : ℝ}

theorem global_state_from_extendible_data_main (data : BallData H R)
    {r micro : ℝ} (hr : 0<r) (hmicro : 0<micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    ∃! σ : GlobalState H.siteBasis,
      σ.ConsistentWithBallData data r (MainScales.constants_reference_le_data hr hscale) :=
  global_state_from_extendible_data_scales data hr hmicro hsmall hscale hdata

end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.global_state_from_extendible_data_main do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Global-state theorem depends on unexpected axiom {ax}"
