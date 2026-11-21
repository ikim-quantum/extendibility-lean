import ExtendibilityPaper.Transport.Protected
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Transport.LocalTransport.Subdivision.action_eq,
      ``ExtendibilityPaper.Transport.LocalTransport.square,
      ``ExtendibilityPaper.Transport.LocalTransport.pathAction_homotopic,
      ``ExtendibilityPaper.Transport.LocalTransport.pathAction_trans,
      ``ExtendibilityPaper.Transport.LocalTransport.pathAction_symm,
      ``ExtendibilityPaper.Transport.LocalTransport.hasQuantumHomotopyTransport,
      ``ExtendibilityPaper.Transport.LocalTransport.pathAction_local,
      ``ExtendibilityPaper.Transport.LocalTransport.quantumHomotopyTransport,
      ``ExtendibilityPaper.Transport.LocalTransport.hasQuantumHomotopyTransport_of_forward,
      ``ExtendibilityPaper.Transport.LocalTransport.pathAction_preserves,
      ``ExtendibilityPaper.Transport.QuantumHomotopyTransport.onFiber,
      ``ExtendibilityPaper.Transport.LocalTransport.quantumHomotopyTransport_preservesReadout,
      ``ExtendibilityPaper.Transport.LocalTransport.protectedHomotopyTransport,
      ``ExtendibilityPaper.Transport.LocalTransport.protectedHomotopyTransport_toEquiv,
      ``ExtendibilityPaper.Transport.LocalTransport.exists_uniform_protected_transport] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
    logInfo m!"{decl}: {axioms}"
