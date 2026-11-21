import ExtendibilityPaper.Quantum.MarkovGluingTypes
import Lean.Util.CollectAxioms

/-! The arbitrary-finite-system merging and numerical CMI interface must not
depend on proof holes or any extra mathematical axioms. -/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.conditionalMutualInfo_nonneg,
      ``ExtendibilityPaper.conditionalMutualInfo_eq_zero_iff,
      ``ExtendibilityPaper.rightRecovery_recovers,
      ``ExtendibilityPaper.leftRecovery_recovers,
      ``ExtendibilityPaper.isMarkov_rightEndpointMap,
      ``ExtendibilityPaper.isMarkov_leftEndpointMap,
      ``ExtendibilityPaper.MarkovGluing.exists_uniform_markov_gluing_channel,
      ``ExtendibilityPaper.MarkovGluing.exists_uniform_markov_gluing_channel_cmi] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.conditionalMutualInfo_nonneg
#print axioms ExtendibilityPaper.MarkovGluing.exists_uniform_markov_gluing_channel_cmi
