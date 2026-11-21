import ExtendibilityPaper.SectionNine.BridgeCapRimArcPolar
import ExtendibilityPaper.SectionNine.BridgeCapRimArcDeformation

/-! Axiom audit for the rim arc modules which do not depend on the capped
handle. Every listed statement may depend only on the three standard
axioms. -/
open ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

#print axioms RimArc.push_along_chart
#print axioms RimArc.sheet_isotopy_extension
#print axioms RimArc.arc_isotopy_extension
#print axioms RimArc.arc_extension_of_common_direction
#print axioms RimArc.arc_ambient_deformation
#print axioms RimArc.body_matching
#print axioms RimArc.polar_lift
#print axioms RimArc.arc_rounding_correction

open Lean Elab Command in
run_cmd do
  for decl in #[``RimArc.surjective_of_injective,
      ``RimArc.exists_open_injOn_regular,
      ``RimArc.push_along_chart,
      ``RimArc.Linked.symm,
      ``RimArc.Linked.trans,
      ``RimArc.exists_cutoff,
      ``RimArc.local_step,
      ``RimArc.sheet_isotopy_extension,
      ``RimArc.smooth_velocity,
      ``RimArc.hasDerivAt_arc,
      ``RimArc.quarter_independent,
      ``RimArc.arc_isotopy_extension,
      ``RimArc.velocity_segment,
      ``RimArc.segment_isotopy,
      ``RimArc.arc_extension_of_common_direction,
      ``RimArc.velocity_timed,
      ``RimArc.arc_ambient_deformation,
      ``RimArc.eventually_mem_or_notMem,
      ``RimArc.body_matching,
      ``RimArc.escape_of_injOn_fst,
      ``RimArc.escape_of_axial,
      ``RimArc.polarMap_leftInverse,
      ``RimArc.smooth_polarMap,
      ``RimArc.polar_lift,
      ``RimArc.fiberHomeomorph,
      ``RimArc.arc_rounding_correction] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
