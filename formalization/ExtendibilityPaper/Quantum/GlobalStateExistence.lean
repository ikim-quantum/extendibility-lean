import ExtendibilityPaper.Quantum.RoundBallExistence
import ExtendibilityPaper.Quantum.RoundBallGlobal
import ExtendibilityPaper.MainScales

/-!
# A unique global state from extendible local ball data

Reference data construct a positive seed. Fixed-scale macro recovery gives
positive round witnesses at every radius. Round uniqueness then determines
compatible finite marginals, hence one global state with the prescribed
reference-ball densities. Neither nonemptiness nor compatibility of larger
positive witnesses is assumed in this theorem.
-/

noncomputable section

namespace ExtendibilityPaper

open Geometry Geometry.TameGrowth Geometry.MicroRecipe

universe u
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {R : ℝ}

/-- Extendible geometric data determine one compatible family of finite
density matrices with exactly the prescribed small-ball reference states. -/
theorem global_state_from_extendible_data (data : BallData H R)
    {r micro : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32))
      (13/2)*r ≤ R/2)
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hrR : r ≤ R := by have := TameMacroWitness.construction_scale hr hscale; linarith
    ∃! σ : GlobalState H.siteBasis, σ.ConsistentWithBallData data r hrR := by
  dsimp only
  exact RoundBallGlobal.exists_unique_consistent data (0 : Ambient d)
    (by have := TameMacroWitness.construction_scale hr hscale; linarith)
    hr hmicro hmicroMax hdata
    (RoundBallExistence.witnessSet_nonempty data 0 hr hscale hmicro hmicroMax hdata)

/-- The same result with explicit positive constants depending only on the
spatial dimension. The half-radius budget leaves room for the positive seed. -/
theorem global_state_from_extendible_data_scales (data : BallData H R)
    {r micro : ℝ} (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ MainScales.microscopic d*r)
    (hscale : r ≤ (MainScales.macroscopic d/2)*R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hrR : r ≤ R := by
      have hs : r ≤ MainScales.macroscopic d*(R/2) := by nlinarith [hscale]
      have := TameMacroWitness.construction_scale hr (MainScales.curvature_bound hs)
      linarith
    ∃! σ : GlobalState H.siteBasis, σ.ConsistentWithBallData data r hrR := by
  dsimp only
  have hs : r ≤ MainScales.macroscopic d*(R/2) := by nlinarith [hscale]
  exact global_state_from_extendible_data data hr (MainScales.curvature_bound hs)
    hmicro (MainScales.microscopic_bound hsmall) hdata

end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.global_state_from_extendible_data,
      ``ExtendibilityPaper.global_state_from_extendible_data_scales] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
