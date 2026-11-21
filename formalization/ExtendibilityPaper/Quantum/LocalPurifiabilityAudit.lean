import ExtendibilityPaper.Quantum.LocalPurifiabilitySplit
import ExtendibilityPaper.Quantum.LocalPurifiabilityMonotonicity
import ExtendibilityPaper.Quantum.LocalPurifiabilityIsometry
import ExtendibilityPaper.Quantum.LocalPurifiabilityLTQO
import ExtendibilityPaper.Quantum.LocalPurifiabilityShrink
import Lean.Util.CollectAxioms

/-! Transitive trust check for the concrete local-purifiability equivalences. -/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``ExtendibilityPaper.purification_test_iff_supported_states,
    ``ExtendibilityPaper.isMarkov_iff_exists_right_recovery,
    ``ExtendibilityPaper.LocalPurifiabilityEntropy.mutualInfo_eq_zero_iff_product,
    ``ExtendibilityPaper.locallyPurifiable_iff_purificationDecoupled,
    ``ExtendibilityPaper.locallyPurifiable_iff_supportedRepair,
    ``ExtendibilityPaper.locallyPurifiable_iff_fixedSupportedMarginal,
    ``ExtendibilityPaper.locallyPurifiable_iff_a0,
    ``ExtendibilityPaper.locallyPurifiable_iff_hasPurifyingSplit,
    ``ExtendibilityPaper.localPurifiability_equivalences,
    ``ExtendibilityPaper.a0Defect_nonneg,
    ``ExtendibilityPaper.PurificationDecoupled.on_extension,
    ``ExtendibilityPaper.LocallyPurifiable.marginal_eq_of_supported,
    ``ExtendibilityPaper.supportHamiltonian_energy_zero_iff,
    ``ExtendibilityPaper.supportHamiltonian_reference_energy,
    ``ExtendibilityPaper.LocallyPurifiable.ground_marginal,
    ``ExtendibilityPaper.locallyPurifiable_iff_product_of_purification,
    ``ExtendibilityPaper.LocallyPurifiable.decouples_extension,
    ``ExtendibilityPaper.LocallyPurifiable.enlarge_boundary,
    ``ExtendibilityPaper.LocallyPurifiable.shrink_interior,
    ``ExtendibilityPaper.LocallyPurifiable.mixture_components,
    ``ExtendibilityPaper.locallyPurifiable_localIsometricImage_iff,
    ``ExtendibilityPaper.locallyPurifiable_iff_exists_ltqoHamiltonian]
  for decl in declarations do
    let axioms ← Lean.collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}"

#print axioms ExtendibilityPaper.locallyPurifiable_iff_a0
#print axioms ExtendibilityPaper.locallyPurifiable_iff_fixedSupportedMarginal
#print axioms ExtendibilityPaper.localPurifiability_equivalences
