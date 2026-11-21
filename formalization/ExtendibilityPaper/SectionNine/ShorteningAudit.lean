import ExtendibilityPaper.SectionNine.ShorteningTransported

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.Retraction.assemble_left,
      ``ExtendibilityPaper.SectionNine.Retraction.assemble_right,
      ``ExtendibilityPaper.SectionNine.Retraction.cap_on_seed,
      ``ExtendibilityPaper.SectionNine.Retraction.leftPatch_on_seed,
      ``ExtendibilityPaper.SectionNine.Retraction.tube_on_global,
      ``ExtendibilityPaper.SectionNine.Retraction.shortening_distal,
      ``ExtendibilityPaper.SectionNine.Retraction.shortening_on_sites,
      ``ExtendibilityPaper.SectionNine.Retraction.rightPatch_reference,
      ``ExtendibilityPaper.SectionNine.Retraction.readouts_from_matched_sites,
      ``ExtendibilityPaper.SectionNine.Retraction.physical_readouts_of_shortening,
      ``ExtendibilityPaper.SectionNine.Retraction.physicalElongated_raw,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.transported_shortening_readouts,
      ``ExtendibilityPaper.SectionNine.Retraction.query_dichotomy_of_collar,
      ``ExtendibilityPaper.SectionNine.Retraction.query_dichotomy,
      ``ExtendibilityPaper.SectionNine.Retraction.pass_on_stage,
      ``ExtendibilityPaper.SectionNine.Retraction.disk_pass,
      ``ExtendibilityPaper.SectionNine.Retraction.disk_layers,
      ``ExtendibilityPaper.SectionNine.Retraction.physical_layers,
      ``ExtendibilityPaper.SectionNine.Retraction.target_ball_in_old,
      ``ExtendibilityPaper.SectionNine.Retraction.shortening_step,
      ``ExtendibilityPaper.SectionNine.Retraction.translate_step,
      ``ExtendibilityPaper.SectionNine.Retraction.all_steps,
      ``ExtendibilityPaper.SectionNine.Retraction.shorten_to_fixed,
      ``ExtendibilityPaper.SectionNine.Retraction.front_fixed,
      ``ExtendibilityPaper.SectionNine.Retraction.distal_recovery,
      ``ExtendibilityPaper.SectionNine.Retraction.shortening_channel] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} uses forbidden axiom {ax}"
