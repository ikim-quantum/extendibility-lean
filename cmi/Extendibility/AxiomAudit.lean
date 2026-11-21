import Extendibility.ConditionalMutualInformation
import Lean.Util.CollectAxioms

/-!
The build fails if the proof transitively uses any axiom other than Lean's
standard classical foundations. In particular, `sorryAx` is forbidden.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``Sᵥₙ_strong_subadditivity,
    ``Extendibility.conditionalMutualInformation_eq_qcmi,
    ``Extendibility.conditionalMutualInformation_nonneg,
    ``Extendibility.qcmi_nonnegative]
  for decl in declarations do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
