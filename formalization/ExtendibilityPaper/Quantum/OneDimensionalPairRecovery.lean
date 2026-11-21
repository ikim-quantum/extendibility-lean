import ExtendibilityPaper.Quantum.OneDimensionalUnboundedRecovery
import ExtendibilityPaper.Geometry.OneDimensionalPairGeometry

/-! # Unrestricted recovery for arbitrary named endpoints on the physical line
The canonical physical chart is constructed from the endpoints.  No target
radius, endpoint gap bound, or chart witness is supplied by the theorem.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Matrix
namespace ExtendibilityPaper.OneDimensionalPairRecovery
open Geometry Geometry.MicroRecipe FiniteSystem
variable (x y : Ambient 1) (hxy : x ≠ y)
include hxy
universe u
variable {H : AmbientSpinSystem.{0,u} (Ambient 1)} {σ : GlobalState H.siteBasis}
variable {micro r a : ℝ}

/-- Recovery for any two distinct physical points, without a target endpoint
gap bound or a supplied physical chart. -/
theorem pair_extendible
    (hmicro : 0 < micro) (hsmall : 4*micro ≤ r) (hthickness : micro ≤ a)
    (hσ : MicroExtendible H σ micro r) :
    ((configuration x y a).ambientConfiguration H (configuration_isBounded x y hxy a)).Extendible
      H.siteBasis
      (σ.state ((configuration x y a).ambientConfiguration H
        (configuration_isBounded x y hxy a)).support) := by
  have hp : Bornology.IsBounded
      ((lens x y hxy).pushforwardConfiguration (chart x y hxy) a).support := by
    rw [← configuration_eq_pushforward x y hxy a]
    exact configuration_isBounded x y hxy a
  have h := OneDimensionalUnboundedRecovery.graphLens_extendible hmicro hsmall hthickness hσ
    (lens x y hxy) (chart x y hxy) (fun _ => x) (fun _ => direction x y)
    (chart_affine x y hxy) hp
  have transfer (q : Configuration (Ambient 1)) (hq : Bornology.IsBounded q.support)
      (he : q = configuration x y a)
      (hh : (q.ambientConfiguration H hq).Extendible H.siteBasis
        (σ.state (q.ambientConfiguration H hq).support)) :
      ((configuration x y a).ambientConfiguration H
        (configuration_isBounded x y hxy a)).Extendible H.siteBasis
        (σ.state ((configuration x y a).ambientConfiguration H
          (configuration_isBounded x y hxy a)).support) := by
    subst q
    exact hh
  exact transfer _ hp (configuration_eq_pushforward x y hxy a).symm h

/-- One physical channel recovers all correlated extensions of the same
full BCDE reference, with the spectator chosen after the channel. -/
theorem pair_exists_recovery
    (hmicro : 0 < micro) (hsmall : 4*micro ≤ r) (hthickness : micro ≤ a)
    (hσ : MicroExtendible H σ micro r) :
    let q := (configuration x y a).ambientConfiguration H (configuration_isBounded x y hxy a)
    ∃ T : QChannel (Basis H.siteBasis q.input) (Basis H.siteBasis q.output),
      RecoveryFor (σ.state q.support) (q.inputReadout H.siteBasis) (q.outputReadout H.siteBasis) T ∧
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × Basis H.siteBasis q.support)),
        partialTraceLeft ρ.val = (σ.state q.support).val →
        (T.ancilla A).mapState (((q.inputReadout H.siteBasis).ancilla A).mapState ρ) =
          ((q.outputReadout H.siteBasis).ancilla A).mapState ρ := by
  obtain ⟨T, hT⟩ := pair_extendible x y hxy hmicro hsmall hthickness hσ
  exact ⟨T, hT, fun _ _ _ ρ hρ => hT.on_state ρ hρ⟩

end ExtendibilityPaper.OneDimensionalPairRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.OneDimensionalPairRecovery.interior_segment,
      ``ExtendibilityPaper.OneDimensionalPairRecovery.configuration_isBounded,
      ``ExtendibilityPaper.OneDimensionalPairRecovery.configuration_eq_pushforward,
      ``ExtendibilityPaper.OneDimensionalPairRecovery.pair_extendible,
      ``ExtendibilityPaper.OneDimensionalPairRecovery.pair_exists_recovery] do
    unless (← getEnv).contains decl do throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
