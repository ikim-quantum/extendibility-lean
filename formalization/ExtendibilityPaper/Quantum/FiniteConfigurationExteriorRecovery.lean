import ExtendibilityPaper.Quantum.FiniteLocalAxioms
import ExtendibilityPaper.Quantum.FiniteSystemAncilla

/-! # One configuration recovery with arbitrary exterior correlations

The recovery channel is chosen from the original finite configuration
reference before the exterior region, spectator or joint state. Its actual
extension by the identity on every disjoint exterior recovers the literal
joint output marginal. Only the configuration marginal is constrained.
-/
noncomputable section
namespace ExtendibilityPaper.FiniteConfigurationExteriorRecovery
open FiniteSystem FiniteLocalAxioms
universe u v uA
variable {Ω:Type u} [DecidableEq Ω]
variable (H:Ω→Type v) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable (p:Configuration Ω) {U:Finset Ω} (hs:p.support⊆U)
variable (σU:QState (Basis H U))

/-- One BE-to-BC channel works on every exterior and every correlated
spectator, while recovering the unchanged original configuration reference. -/
theorem exists_recovery
    (h:p.Extendible H (p.reference H hs σU)) :
    ∃Φ:QChannel (Basis H p.input) (Basis H p.output),
      RecoveryFor (p.reference H hs σU) (p.inputReadout H) (p.outputReadout H) Φ ∧
      ∀(D:Finset Ω)(hD:Disjoint D p.support),
        ∀(A:Type uA) [Fintype A] [DecidableEq A]
          (ρ:QState (A×Basis H (D∪p.support))),
          (restriction (H:=H) (Finset.subset_union_right (s₁:=D) (s₂:=p.support))).mapState
              ((QChannel.traceLeft A _).mapState ρ)=p.reference H hs σU →
          ((extendOnUnion (hD.mono_right p.input_subset) (hD.mono_right p.output_subset) Φ).ancilla A).mapState
              (((restriction (H:=H)
                (Finset.union_subset_union (Finset.Subset.refl D) p.input_subset)).ancilla A).mapState ρ)=
            ((restriction (H:=H)
              (Finset.union_subset_union (Finset.Subset.refl D) p.output_subset)).ancilla A).mapState ρ := by
  obtain ⟨Φ,hΦ⟩:=h
  refine ⟨Φ,hΦ,?_⟩
  intro D hD A _ _ ρ hρ
  exact recovery_on_union_ancilla A hD p.input_subset p.output_subset hΦ ρ
    (congrArg QState.val hρ)

end ExtendibilityPaper.FiniteConfigurationExteriorRecovery
open Lean Elab Command in
run_cmd do
  let decl:=``ExtendibilityPaper.FiniteConfigurationExteriorRecovery.exists_recovery
  unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
  for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
