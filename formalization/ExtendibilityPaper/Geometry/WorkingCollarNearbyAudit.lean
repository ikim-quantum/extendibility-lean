import ExtendibilityPaper.Geometry.WorkingCollarNearby

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.exists_injOn_open_neighborhood_of_compact,
      ``ExtendibilityPaper.Geometry.exists_openPartialHomeomorph_near_compact,
      ``ExtendibilityPaper.Geometry.nonempty_nearbyMapLift,
      ``ExtendibilityPaper.Geometry.NearbyMapLift.unique,
      ``ExtendibilityPaper.Geometry.NearbyMapLift.continuous_map,
      ``ExtendibilityPaper.Geometry.NearbyMapLift.map_base,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.nonempty_nearbyLift,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.nearbyLift] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
