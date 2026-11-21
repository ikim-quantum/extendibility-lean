import ExtendibilityPaper.Quantum.PatchCausalStep
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.PatchGeometry.causalBase_subset,
      ``ExtendibilityPaper.PatchGeometry.causalBase_subset_target_union_patch,
      ``ExtendibilityPaper.PatchGeometry.causalChannel,
      ``ExtendibilityPaper.PatchGeometry.causalActive_factorization,
      ``ExtendibilityPaper.PatchGeometry.causalInactive_factorization,
      ``ExtendibilityPaper.PatchGeometry.causal_factorization,
      ``ExtendibilityPaper.PatchGeometry.causal_factorization_linearMap,
      ``ExtendibilityPaper.PatchGeometry.causal_factorization_ancilla_state,
      ``ExtendibilityPaper.PatchGeometry.causal_readout_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.PatchGeometry.causal_factorization_ancilla_state
