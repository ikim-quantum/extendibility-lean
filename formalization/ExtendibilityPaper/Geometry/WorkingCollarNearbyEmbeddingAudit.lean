import ExtendibilityPaper.Geometry.WorkingCollarNearbyEmbedding

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.eventually_injective_of_compact_local,
      ``ExtendibilityPaper.Geometry.exists_uniform_injOn_of_derivative,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_uniform_local_injective,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_lift_embeddings,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_nearby_embeddings,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_embedded_lift] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
