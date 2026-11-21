import ExtendibilityPaper.Quantum.BallData
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.BallDataOn.finiteMarginal_independent,
      ``ExtendibilityPaper.BallDataOn.regionReference_independent,
      ``ExtendibilityPaper.BallDataOn.regionReference_restrict,
      ``ExtendibilityPaper.BallDataOn.reference,
      ``ExtendibilityPaper.BallDataOn.reference_self,
      ``ExtendibilityPaper.BallDataOn.reference_restrict,
      ``ExtendibilityPaper.BallDataOn.reference_overlap,
      ``ExtendibilityPaper.BallDataOn.restrictDomain,
      ``ExtendibilityPaper.BallDataOn.ofGlobalState,
      ``ExtendibilityPaper.BallDataOn.ofGlobalState_finiteMarginal] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.BallDataOn.finiteMarginal_independent
#print axioms ExtendibilityPaper.BallDataOn.reference_overlap
