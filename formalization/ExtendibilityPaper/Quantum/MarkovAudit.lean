import ExtendibilityPaper.Quantum.MarkovGluing
import Lean.Util.CollectAxioms

/-! Reject proof holes or extra axioms in the complete Markov merging proof. -/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``ExtendibilityPaper.MarkovGluing.rightPetz_uniform,
    ``ExtendibilityPaper.MarkovGluing.merging_universal,
    ``ExtendibilityPaper.MarkovGluing.merging,
    ``ExtendibilityPaper.MarkovGluing.merging_cmi,
    ``ExtendibilityPaper.isSSAEquality_rightEndpointMap,
    ``ExtendibilityPaper.isSSAEquality_leftEndpointMap]
  for decl in declarations do
    let axioms ← Lean.collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}"

#print axioms ExtendibilityPaper.MarkovGluing.merging_universal
#print axioms ExtendibilityPaper.MarkovGluing.merging_cmi
