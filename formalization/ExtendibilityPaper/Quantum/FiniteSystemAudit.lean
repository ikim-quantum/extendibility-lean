import ExtendibilityPaper.Quantum.FiniteSystemAncilla
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.FiniteSystem.restriction,
      ``ExtendibilityPaper.FiniteSystem.restriction_apply,
      ``ExtendibilityPaper.FiniteSystem.restriction_self,
      ``ExtendibilityPaper.FiniteSystem.restriction_comp,
      ``ExtendibilityPaper.FiniteSystem.restrictState_self,
      ``ExtendibilityPaper.FiniteSystem.restrictState_trans,
      ``ExtendibilityPaper.FiniteSystem.restriction_self_linearMap,
      ``ExtendibilityPaper.FiniteSystem.restriction_comp_linearMap,
      ``ExtendibilityPaper.FiniteSystem.empty_state_unique,
      ``ExtendibilityPaper.FiniteSystem.unionSplit,
      ``ExtendibilityPaper.FiniteSystem.restriction_union_left,
      ``ExtendibilityPaper.FiniteSystem.restriction_union_right,
      ``ExtendibilityPaper.FiniteSystem.extendOnUnion,
      ``ExtendibilityPaper.FiniteSystem.extendOnUnion_exterior,
      ``ExtendibilityPaper.FiniteSystem.extendOnUnion_patch,
      ``ExtendibilityPaper.FiniteSystem.restriction_union_subregion,
      ``ExtendibilityPaper.FiniteSystem.restriction_comp_ancilla_state,
      ``ExtendibilityPaper.FiniteSystem.recovery_on_union,
      ``ExtendibilityPaper.FiniteSystem.recovery_on_union_ancilla] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.FiniteSystem.restriction_comp
#print axioms ExtendibilityPaper.FiniteSystem.recovery_on_union_ancilla
