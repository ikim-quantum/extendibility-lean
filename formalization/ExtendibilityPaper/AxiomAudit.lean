import ExtendibilityPaper.Quantum.LocalExtendibility
import ExtendibilityPaper.Quantum.Convexity
import Lean.Util.CollectAxioms

/-! Reject transitive proof holes or custom axioms in the completed public API. -/
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``ExtendibilityPaper.QChannel.comp,
    ``ExtendibilityPaper.QChannel.ancilla,
    ``ExtendibilityPaper.QChannel.traceLeft,
    ``ExtendibilityPaper.QChannel.traceLeft_apply,
    ``ExtendibilityPaper.QState.purification,
    ``ExtendibilityPaper.canonicalPurification_marginal,
    ``ExtendibilityPaper.purification_test_iff_support,
    ``ExtendibilityPaper.purification_test_on_extension,
    ``ExtendibilityPaper.RecoveryFor.on_state,
    ``ExtendibilityPaper.LocallyRecoverable.outputs_eq,
    ``ExtendibilityPaper.RecoveryFor.of_supported,
    ``ExtendibilityPaper.QState.supportedBy_of_mixture,
    ``ExtendibilityPaper.RecoveryFor.of_mixture,
    ``ExtendibilityPaper.locallyExtendible_match,
    ``ExtendibilityPaper.LocallyExtendible.of_supported,
    ``ExtendibilityPaper.ChannelIso.toEquiv,
    ``ExtendibilityPaper.ChannelIso.trans,
    ``ExtendibilityPaper.ChannelIso.nonempty_iff,
    ``ExtendibilityPaper.ChannelIso.subsingleton_iff,
    ``ExtendibilityPaper.commonWitnessIso,
    ``ExtendibilityPaper.commonWitness_coherence,
    ``ExtendibilityPaper.Realizes.preserves_readout,
    ``ExtendibilityPaper.visibleStates_convex]
  for decl in declarations do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
