import ExtendibilityPaper.SectionNine.BridgeCapRimArcRounding
import ExtendibilityPaper.SectionNine.BridgeCapRimArcCoreAudit

/-! Axiom audit for the rim arc statements about the capped handle. The
statements which do not depend on the capped handle are audited in
`BridgeCapRimArcCoreAudit`. -/
open ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

#print axioms RimArc.disk_of_arc_isotopy
#print axioms RimArc.disk_of_arc_common_direction

open Lean Elab Command in
run_cmd do
  for decl in #[``RimArc.disk_of_arc_isotopy,
      ``RimArc.disk_of_arc_common_direction] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
