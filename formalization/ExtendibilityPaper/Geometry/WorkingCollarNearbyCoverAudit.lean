import ExtendibilityPaper.Geometry.WorkingCollarNearbyCover

#print axioms ExtendibilityPaper.Geometry.exists_uniform_surjOn_ball_of_remainder
#print axioms ExtendibilityPaper.Geometry.uniform_local_surjOn_of_remainder
#print axioms ExtendibilityPaper.Geometry.exists_eventual_local_range_cover
#print axioms ExtendibilityPaper.Geometry.eventually_range_cover_of_compact
#print axioms ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth.signedSource_uniform_surjOn
#print axioms ExtendibilityPaper.Geometry.TameParameterSpace.Point.completed_uniform_surjOn
#print axioms ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_lift_cover
#print axioms ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_lift_embedding_cover

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_lift_cover,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_lift_embedding_cover] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
