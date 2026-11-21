import ExtendibilityPaper.Quantum.PatchCausalRecoveryAncilla
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.PatchGeometry.causalBase_subset_host,
      ``ExtendibilityPaper.PatchGeometry.causalActive_reconstruct,
      ``ExtendibilityPaper.PatchGeometry.causal_reconstruct,
      ``ExtendibilityPaper.PatchGeometry.causal_reconstruct_ancilla] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.PatchGeometry.causal_reconstruct
#print axioms ExtendibilityPaper.PatchGeometry.causal_reconstruct_ancilla
