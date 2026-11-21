import ExtendibilityPaper.Geometry.WorkingCollarLift

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.exists_openPartialHomeomorph_of_local_section,
      ``ExtendibilityPaper.Geometry.OpenPartialHomeomorph.exists_ball_restriction,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.exists_local_section_of_interior,
      ``ExtendibilityPaper.Geometry.WorkingCollar.exists_local_section_boundary,
      ``ExtendibilityPaper.Geometry.WorkingCollar.exists_original_openPartialHomeomorph,
      ``ExtendibilityPaper.Geometry.WorkingCollar.exists_original_ball_chart,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_original_ball_chart] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
