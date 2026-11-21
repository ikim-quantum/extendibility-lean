import ExtendibilityPaper.Geometry.WorkingCollarChart

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.continuous_signedChart,
      ``ExtendibilityPaper.Geometry.WorkingCollar.signedChart_injective,
      ``ExtendibilityPaper.Geometry.WorkingCollar.signedChart_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.WorkingCollar.extendedMap_signedChart,
      ``ExtendibilityPaper.Geometry.WorkingCollar.signedChart_image_lt,
      ``ExtendibilityPaper.Geometry.WorkingCollar.openSignedChart_isOpenEmbedding,
      ``ExtendibilityPaper.Geometry.WorkingCollar.extendedMap_openSignedChart,
      ``ExtendibilityPaper.Geometry.WorkingCollar.isOpen_original_interior,
      ``ExtendibilityPaper.Geometry.WorkingCollar.openBand_union_original_interior] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
