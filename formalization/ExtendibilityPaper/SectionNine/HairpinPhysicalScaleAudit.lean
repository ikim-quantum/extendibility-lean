import ExtendibilityPaper.SectionNine.HairpinPhysicalScaleNormalized

/-! Axiom audit of every declaration of the physical-scale modules. All
constants of the namespace, including auxiliary ones, are checked by
qualified name with `collectAxioms`. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let pre := `ExtendibilityPaper.SectionNine.HairpinPhysicalScale
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Array Name := #[]
  for (n, _) in env.constants.toList do
    if pre.isPrefixOf n then names := names.push n
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  let mut shown : Nat := 0
  for n in sorted do
    for ax in ← Lean.collectAxioms n do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    unless n.isInternalDetail do
      shown := shown + 1
      logInfo m!"ok {n}"
  logInfo m!"audited {sorted.size} constants ({shown} user-facing) with axioms ⊆ [propext, Classical.choice, Quot.sound]"
