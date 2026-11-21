import ExtendibilityPaper.SectionNine.SmallLink
import ExtendibilityPaper.SectionNine.ReverseCircuit
import ExtendibilityPaper.SectionNine.BridgeGluing
import ExtendibilityPaper.SectionNine.Merging
import ExtendibilityPaper.SectionNine.SeedMatching
import ExtendibilityPaper.SectionNine.ConcreteBend
import ExtendibilityPaper.SectionNine.CapRecovery
import ExtendibilityPaper.SectionNine.ElongationRecovery

/-! # Kernel axiom audit of the Section 9 theorems -/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionNine.Hairpin.physicalElongated_marginal,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.matched_source_marginal,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.embedded_initial,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.transported_mem,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.transported_frozen,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.transported_occurrences,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.transported_subregion,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.truncate_tube,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.truncate_protected,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.protectedRestriction_truncate,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.truncate_protected_branch,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.hairpinSeed_tube,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.hairpinSeed_annulus,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.hairpinSeed_protected_branch,
      ``ExtendibilityPaper.SectionNine.TransportedSeed.hairpinSeed_physical_tube,
      ``ExtendibilityPaper.SectionNine.Hairpin.bend_bounds,
      ``ExtendibilityPaper.SectionNine.Hairpin.movingBend_bounds,
      ``ExtendibilityPaper.SectionNine.Hairpin.bridge_nonempty_of_concrete_bends,
      ``ExtendibilityPaper.SectionNine.Hairpin.physical_elongation_channels,
      ``ExtendibilityPaper.SectionNine.Hairpin.block_endpoint_on_protected_sites,
      ``ExtendibilityPaper.SectionNine.Hairpin.bridge_nonempty_of_arm_chains,
      ``ExtendibilityPaper.SectionNine.Hairpin.strip_in_stages,
      ``ExtendibilityPaper.SectionNine.Hairpin.two_arm_circuit,
      ``ExtendibilityPaper.SectionNine.Hairpin.placed_endpoint_recovery,
      ``ExtendibilityPaper.SectionNine.Hairpin.linkPrefix_disjoint,
      ``ExtendibilityPaper.SectionNine.Hairpin.sector_chain,
      ``ExtendibilityPaper.SectionNine.Hairpin.accumulated_chain,
      ``ExtendibilityPaper.SectionNine.Hairpin.half_ball_elongation,
      ``ExtendibilityPaper.SectionNine.Hairpin.elongation_step,
      ``ExtendibilityPaper.SectionNine.Hairpin.elongation_recovery,
      ``ExtendibilityPaper.SectionNine.Hairpin.cap_recovery,
      ``ExtendibilityPaper.SectionNine.Hairpin.cap_circuit,
      ``ExtendibilityPaper.SectionNine.Hairpin.capsule_point_circuit,
      ``ExtendibilityPaper.SectionNine.Hairpin.ambient_cap_pass,
      ``ExtendibilityPaper.SectionNine.Hairpin.capsule_shell_cover,
      ``ExtendibilityPaper.SectionNine.Hairpin.elongation_erosion,
      ``ExtendibilityPaper.SectionNine.Hairpin.core_smooth,
      ``ExtendibilityPaper.SectionNine.Hairpin.core_regular,
      ``ExtendibilityPaper.SectionNine.Hairpin.core_injective,
      ``ExtendibilityPaper.SectionNine.Hairpin.core_arc_embedding,
      ``ExtendibilityPaper.SectionNine.Hairpin.core_deformation_smooth,
      ``ExtendibilityPaper.SectionNine.Hairpin.both_arms,
      ``ExtendibilityPaper.SectionNine.Hairpin.bend_ball_clearance,
      ``ExtendibilityPaper.SectionNine.Hairpin.arm_ball_clearance,
      ``ExtendibilityPaper.SectionNine.Hairpin.core_rescale,
      ``ExtendibilityPaper.SectionNine.Hairpin.tube_injective,
      ``ExtendibilityPaper.SectionNine.Hairpin.compact_normal_radius,
      ``ExtendibilityPaper.SectionNine.Hairpin.scaled_normal_radius,
      ``ExtendibilityPaper.SectionNine.Hairpin.embedded_normal_tube,
      ``ExtendibilityPaper.SectionNine.exists_state_subsequence,
      ``ExtendibilityPaper.SectionNine.sigma11_subset_separate,
      ``ExtendibilityPaper.SectionNine.sigma11_nonempty_of_approximate,
      ``ExtendibilityPaper.SectionNine.reverseExtendible_of_boundary_gluings,
      ``ExtendibilityPaper.SectionNine.approximateSigma11_of_hairpin,
      ``ExtendibilityPaper.SectionNine.sigma11_nonempty_of_hairpins,
      ``ExtendibilityPaper.SectionNine.conditional_recovery_posDef,
      ``ExtendibilityPaper.SectionNine.conditional_recovery,
      ``ExtendibilityPaper.SectionNine.merges_iff_on_purification,
      ``ExtendibilityPaper.SectionNine.exists_merging_of_extendible,
      ``ExtendibilityPaper.SectionNine.merges_of_glued_singletons,
      ``ExtendibilityPaper.SectionNine.exp_neg_gap_le_of_rotatedPetz_bound,
      ``ExtendibilityPaper.SectionNine.exists_reference_preserving_recovery,
      ``ExtendibilityPaper.SectionNine.reverseRecoveryOn_iff_doubled,
      ``ExtendibilityPaper.SectionNine.reverseExtendible_iff_on_purification,
      ``ExtendibilityPaper.SectionNine.reverseExtendible_iff_doubled,
      ``ExtendibilityPaper.SectionNine.reverse_circuit_invariance,
      ``ExtendibilityPaper.SectionNine.dual_support,
      ``ExtendibilityPaper.SectionNine.dual_support_subset,
      ``ExtendibilityPaper.SectionNine.dual_spectator,
      ``ExtendibilityPaper.SectionNine.dual_stronger,
      ``ExtendibilityPaper.SectionNine.reversePhysicalState_iff_dual,
      ``ExtendibilityPaper.SectionNine.reverse_geometric_monotonicity,
      ``ExtendibilityPaper.SectionNine.cmi_right_endpoint,
      ``ExtendibilityPaper.SectionNine.cmi_exchange,
      ``ExtendibilityPaper.SectionNine.exists_small_extended_link,
      ``ExtendibilityPaper.SectionNine.bridge_nonempty_of_long_chains,
      ``ExtendibilityPaper.SectionNine.traceNorm_sub_le_of_fidelity,
      ``ExtendibilityPaper.SectionNine.traceError_channel,
      ``ExtendibilityPaper.SectionNine.conditional_recovery_trace] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
