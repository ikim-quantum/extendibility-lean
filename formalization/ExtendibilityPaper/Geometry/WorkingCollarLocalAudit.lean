import ExtendibilityPaper.Geometry.WorkingCollarLocal

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.unit_derivative_orthogonal,
      ``ExtendibilityPaper.Geometry.joint_normalOffset_injective,
      ``ExtendibilityPaper.Geometry.hasFDerivAt_normalOffset,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetMap_injOn_open,
      ``ExtendibilityPaper.Geometry.WorkingCollar.normalTube_injOn_open,
      ``ExtendibilityPaper.Geometry.WorkingCollar.signedNormalTube_injOn_open,
      ``ExtendibilityPaper.Geometry.WorkingCollar.extendedMap_isLocallyInjective,
      ``ExtendibilityPaper.Geometry.WorkingCollar.finite_completed_occurrences,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_isLocallyInjective,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.finite_completed_occurrences] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
