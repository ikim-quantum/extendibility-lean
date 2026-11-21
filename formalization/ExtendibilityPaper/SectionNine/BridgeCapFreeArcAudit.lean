import ExtendibilityPaper.SectionNine.BridgeCapFreeArcRounding
import ExtendibilityPaper.SectionNine.BridgeCapFreeArcComparison

/-! Axiom audit for the free arc modules. Every listed statement may depend
only on the three standard axioms. -/
open ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

#print axioms RimArc.escapes_of_regular_arc
#print axioms RimArc.escapes_of_regular_family
#print axioms RimArc.escape_of_arc_isotopy
#print axioms RimArc.arc_rounding_correction_free
#print axioms RimArc.disk_of_arc_isotopy_free
#print axioms RimArc.disk_of_arc_common_direction_free
#print axioms RimArc.ArcLinked.of_shared_initial
#print axioms RimArc.ArcLinked.of_own_directions
#print axioms RimArc.ArcLinked.of_transverse
#print axioms RimArc.rounding_correction_of_linked
#print axioms RimArc.disk_of_arc_linked
#print axioms RimArc.disk_of_transverse_arcs

open Lean Elab Command in
run_cmd do
  for decl in #[``RimArc.Escapes,
      ``RimArc.Escapes.of_image,
      ``RimArc.unbounded_ray,
      ``RimArc.escapes_of_injOn_functional,
      ``RimArc.pairing_self_pos,
      ``RimArc.pairing_quarterTurn,
      ``RimArc.quarterTurn_ne,
      ``RimArc.exists_strictMonoOn_pairing,
      ``RimArc.smooth_shorten,
      ``RimArc.smooth_shortenNormal,
      ``RimArc.hasDerivAt_shorten,
      ``RimArc.scaled_mem,
      ``RimArc.exists_shortening,
      ``RimArc.escapes_of_regular_arc,
      ``RimArc.escapes_of_regular_family,
      ``RimArc.escape_of_arc_isotopy,
      ``RimArc.arc_rounding_correction_free,
      ``RimArc.disk_of_arc_isotopy_free,
      ``RimArc.disk_of_arc_common_direction_free,
      ``RimArc.ArcLinked,
      ``RimArc.ArcLinked.refl,
      ``RimArc.ArcLinked.symm,
      ``RimArc.ArcLinked.trans,
      ``RimArc.ArcLinked.congr,
      ``RimArc.ArcLinked.mono,
      ``RimArc.ArcLinked.of_isotopy,
      ``RimArc.ArcLinked.of_common_direction,
      ``RimArc.ArcLinked.of_free_isotopy,
      ``RimArc.smooth_shortenFamily,
      ``RimArc.velocity_shortenFamily,
      ``RimArc.initial_scaled_mem,
      ``RimArc.ArcLinked.shorten,
      ``RimArc.ArcLinked.of_shared_initial,
      ``RimArc.smooth_gate,
      ``RimArc.hasDerivAt_lead,
      ``RimArc.smooth_lead,
      ``RimArc.lead_of_le,
      ``RimArc.lead_of_ge,
      ``RimArc.lead_mono,
      ``RimArc.lead_le_self,
      ``RimArc.lead_le,
      ``RimArc.le_lead,
      ``RimArc.le_reach,
      ``RimArc.reach_le_one,
      ``RimArc.lead_const,
      ``RimArc.hasDerivAt_follow,
      ``RimArc.smooth_follow,
      ``RimArc.follow_of_ge,
      ``RimArc.follow_const,
      ``RimArc.le_follow,
      ``RimArc.follow_le,
      ``RimArc.hasDerivAt_weight,
      ``RimArc.smooth_weight,
      ``RimArc.smooth_bridge,
      ``RimArc.bridge_of_le,
      ``RimArc.bridge_of_ge,
      ``RimArc.hasDerivAt_reparam,
      ``RimArc.hasDerivAt_plain,
      ``RimArc.fderiv_bridge,
      ``RimArc.bridge_direction,
      ``RimArc.lt_of_direction,
      ``RimArc.exists_direction_of_transverse,
      ``RimArc.fderiv_eq_of_eqOn,
      ``RimArc.ArcLinked.of_own_directions,
      ``RimArc.ArcLinked.of_transverse,
      ``RimArc.escapes_of_regular_plane_arc,
      ``RimArc.regular_of_direction,
      ``RimArc.rounding_correction_of_linked,
      ``RimArc.disk_of_arc_linked,
      ``RimArc.disk_of_transverse_arcs] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
