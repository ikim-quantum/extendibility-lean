import ExtendibilityPaper.Quantum.FiniteSystemLocality
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.FiniteSystem.restriction_union_exterior_tensor,
      ``ExtendibilityPaper.FiniteSystem.extendOnUnion_restrict_exterior,
      ``ExtendibilityPaper.FiniteSystem.extendOnUnion_restrict_exterior_linearMap,
      ``ExtendibilityPaper.FiniteSystem.extendOnUnion_restrict_exterior_state,
      ``ExtendibilityPaper.FiniteSystem.extendOnUnion_restrict_exterior_ancilla,
      ``ExtendibilityPaper.FiniteSystem.extendOnUnion_restrict_exterior_ancilla_state,
      ``ExtendibilityPaper.FiniteSystem.extendOnUnion_restrict_exterior_only,
      ``ExtendibilityPaper.FiniteSystem.extendOnUnion_restrict_exterior_only_ancilla_state] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.FiniteSystem.extendOnUnion_restrict_exterior_ancilla_state
