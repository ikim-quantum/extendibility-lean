import ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothBoundary.compactSpace,
      ``ExtendibilityPaper.Geometry.WorkingCollar.original_injective,
      ``ExtendibilityPaper.Geometry.WorkingCollar.outer_injective,
      ``ExtendibilityPaper.Geometry.WorkingCollar.original_eq_outer_iff,
      ``ExtendibilityPaper.Geometry.WorkingCollar.original_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.WorkingCollar.outer_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.WorkingCollar.cover_isQuotientMap,
      ``ExtendibilityPaper.Geometry.WorkingCollar.continuous_iff_on_pieces,
      ``ExtendibilityPaper.Geometry.WorkingCollar.extendedMap_original,
      ``ExtendibilityPaper.Geometry.WorkingCollar.extendedMap_outer,
      ``ExtendibilityPaper.Geometry.WorkingCollar.continuous_extendedMap] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
