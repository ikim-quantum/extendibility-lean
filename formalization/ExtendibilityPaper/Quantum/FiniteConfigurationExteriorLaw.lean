import ExtendibilityPaper.Quantum.FiniteConfigurationExteriorRecovery

/-!
# Exact recovery with exterior systems

The same physical recovery channel recovers the output jointly with every
disjoint exterior region and every finite spectator. Only the full
configuration marginal is fixed to the reference state.
`HasExteriorRecovery` chooses the channel before these additional systems.
-/

noncomputable section

namespace ExtendibilityPaper.FiniteConfigurationExteriorRecovery

open FiniteSystem FiniteLocalAxioms

universe u v uA

variable {Ω : Type u} [DecidableEq Ω]
variable (H : Ω → Type v) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (p : Configuration Ω)

/-- For every joint state with configuration marginal `σref`, extending `Φ`
by the identity on the exterior and spectator recovers the literal joint
output marginal. Correlations with those systems are unrestricted. -/
def ExteriorRecoveryLaw (σref : QState (Basis H p.support))
    (Φ : QChannel (Basis H p.input) (Basis H p.output)) : Prop :=
  ∀ (D : Finset Ω) (hD : Disjoint D p.support),
    ∀ (A : Type uA) [Fintype A] [DecidableEq A]
      (ρ : QState (A × Basis H (D ∪ p.support))),
      (restriction (H := H)
        (Finset.subset_union_right (s₁ := D) (s₂ := p.support))).mapState
        ((QChannel.traceLeft A _).mapState ρ) = σref →
      ((extendOnUnion (H := H) (hD.mono_right p.input_subset)
        (hD.mono_right p.output_subset) Φ).ancilla A).mapState
          (((restriction (H := H)
            (Finset.union_subset_union (Finset.Subset.refl D) p.input_subset)).ancilla A).mapState ρ) =
        ((restriction (H := H)
          (Finset.union_subset_union (Finset.Subset.refl D) p.output_subset)).ancilla A).mapState ρ

/-- One channel, chosen before the exterior, spectator and joint state. -/
def HasExteriorRecovery (σref : QState (Basis H p.support)) : Prop :=
  ∃ Φ : QChannel (Basis H p.input) (Basis H p.output),
    RecoveryFor σref (p.inputReadout H) (p.outputReadout H) Φ ∧
    ExteriorRecoveryLaw.{u, v, uA} H p σref Φ

/-- Local extendibility of the full reference state supplies one recovery
channel satisfying the exterior law for every later exterior and spectator. -/
theorem hasExteriorRecovery_of_extendible (σref : QState (Basis H p.support))
    (h : p.Extendible H σref) : HasExteriorRecovery.{u, v, uA} H p σref := by
  obtain ⟨Φ,hΦ⟩ := h
  refine ⟨Φ,hΦ,?_⟩
  intro D hD A _ _ ρ hρ
  exact recovery_on_union_ancilla A hD p.input_subset p.output_subset hΦ ρ
    (congrArg QState.val hρ)

/-- Recover the original full configuration marginal of a finite source
state, using one channel selected before all exterior readouts. -/
theorem exists_recovery_law {U : Finset Ω} (hs : p.support ⊆ U)
    (σU : QState (Basis H U)) (h : p.Extendible H (p.reference H hs σU)) :
    ∃ Φ : QChannel (Basis H p.input) (Basis H p.output),
      RecoveryFor (p.reference H hs σU) (p.inputReadout H) (p.outputReadout H) Φ ∧
      ExteriorRecoveryLaw H p (p.reference H hs σU) Φ :=
  exists_recovery H p hs σU h

end ExtendibilityPaper.FiniteConfigurationExteriorRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.FiniteConfigurationExteriorRecovery.ExteriorRecoveryLaw,
      ``ExtendibilityPaper.FiniteConfigurationExteriorRecovery.exists_recovery_law,
      ``ExtendibilityPaper.FiniteConfigurationExteriorRecovery.HasExteriorRecovery,
      ``ExtendibilityPaper.FiniteConfigurationExteriorRecovery.hasExteriorRecovery_of_extendible] do
    unless (←getEnv).contains decl do throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
