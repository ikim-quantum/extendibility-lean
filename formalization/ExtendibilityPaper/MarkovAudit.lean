import ExtendibilityPaper.Quantum.MarkovGluing
import Lean.Util.CollectAxioms

/-! The fork's merging result must pass the same transitive trust check. -/
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.MarkovGluing.merging_universal,
      ``ExtendibilityPaper.MarkovGluing.merging] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
