import ExtendibilityPaper.SectionNine.BridgeCapTwoRimsEndpoint

/-! Axiom audit for the two-rim modules. Every listed statement may depend
only on the three standard axioms. -/
open ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

#print axioms RimArc.rounding_correction_of_carrier
#print axioms TwoRims.exists_reference
#print axioms TwoRims.Reference.coverage
#print axioms TwoRims.Reference.refArc_collar
#print axioms TwoRims.Reference.body_raw
#print axioms TwoRims.RimProfile.ofGraph
#print axioms TwoRims.rim_carrier
#print axioms TwoRims.two_rim_disk
#print axioms TwoRims.TwoRimRounding.ofBand
#print axioms TwoRims.Reference.twoRimRounding
#print axioms DiskMaterialEndpoint.ofTwoRims
#print axioms DiskMaterialEndpoint.ofTwoRimsPieces
#print axioms two_rims_bridge_deformation

open Lean Elab Command in
run_cmd do
  for decl in #[``RimArc.rounding_correction_of_carrier,
      ``TwoRims.exists_reference,
      ``TwoRims.Reference.slice_iff,
      ``TwoRims.Reference.frontier_sq,
      ``TwoRims.Reference.refArc_mem,
      ``TwoRims.Reference.coverage,
      ``TwoRims.Reference.smooth_refArc,
      ``TwoRims.Reference.refArc_speed,
      ``TwoRims.Reference.ref_bounds,
      ``TwoRims.Reference.refArc_box,
      ``TwoRims.Reference.handle_iff,
      ``TwoRims.Reference.sqrt_refSq_eq_raw,
      ``TwoRims.Reference.refArc_collar,
      ``TwoRims.Reference.body_raw,
      ``TwoRims.velocity_const,
      ``TwoRims.RimProfile.ofGraph,
      ``TwoRims.RimProfile.axial_range,
      ``TwoRims.not_window_other,
      ``TwoRims.rim_carrier,
      ``TwoRims.TwoRimRounding.outside,
      ``TwoRims.two_rim_disk,
      ``TwoRims.handle_inner,
      ``TwoRims.handle_outer,
      ``TwoRims.TwoRimRounding.ofBand,
      ``TwoRims.Reference.twoRimRounding,
      ``DiskMaterialEndpoint.ofTwoRims,
      ``DiskMaterialEndpoint.ofTwoRimsPieces,
      ``two_rims_bridge_deformation] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
