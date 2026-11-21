import ExtendibilityPaper.Quantum.TameSelectedTransport
import ExtendibilityPaper.Quantum.TameSelectedNearbyChoice
import ExtendibilityPaper.Quantum.TameSelectedAnchoredChoice
import ExtendibilityPaper.Quantum.TameSelectedAnchoredOverlapGeometry
import ExtendibilityPaper.Quantum.TameSelectedQuantumChartOverlap
import ExtendibilityPaper.Quantum.TameSelectedTransportAtlas
import ExtendibilityPaper.Quantum.TameSelectedTransportAtlasAncilla
import ExtendibilityPaper.Geometry.SelectedWitness
import ExtendibilityPaper.Geometry.TameGrowthSelectedCircuit
import ExtendibilityPaper.Geometry.TameGrowthSelectedCompletion
import ExtendibilityPaper.Geometry.TameGrowthSelectedCore
import ExtendibilityPaper.Geometry.TameGrowthSelectedReconstruction
import ExtendibilityPaper.Geometry.TameGrowthSelectedRoundBranch
import ExtendibilityPaper.Geometry.WorkingCollarSelectedCut
import ExtendibilityPaper.Geometry.WorkingCollarSelectedDeepCut
import ExtendibilityPaper.Geometry.WorkingCollarSelectedLift
import ExtendibilityPaper.Quantum.TameSelectedAnchorExistence
import ExtendibilityPaper.Quantum.TameSelectedAnchoredChannel
import ExtendibilityPaper.Quantum.TameSelectedAnchoredCoherence
import ExtendibilityPaper.Quantum.TameSelectedAnchoredCoreGeometry
import ExtendibilityPaper.Quantum.TameSelectedAnchoredCorePreservation
import ExtendibilityPaper.Quantum.TameSelectedAnchoredCoreReadout
import ExtendibilityPaper.Quantum.TameSelectedAnchoredGeometry
import ExtendibilityPaper.Quantum.TameSelectedCollarReconstruction
import ExtendibilityPaper.Quantum.TameSelectedMacroCircuit
import ExtendibilityPaper.Quantum.TameSelectedMacroExtension
import ExtendibilityPaper.Quantum.TameSelectedMacroRecovery
import ExtendibilityPaper.Quantum.TameSelectedMacroRoundGeometry
import ExtendibilityPaper.Quantum.TameSelectedMacroTransfer
import ExtendibilityPaper.Quantum.TameSelectedMacroWitness
import ExtendibilityPaper.Quantum.TameSelectedMacroWitnessReadout
import ExtendibilityPaper.Quantum.TameSelectedNearbyChannel
import ExtendibilityPaper.Quantum.TameSelectedQuantumChart
import ExtendibilityPaper.Quantum.TameSelectedRoundBranch
import ExtendibilityPaper.Quantum.TameSelectedStateFamily
import ExtendibilityPaper.Quantum.TameSelectedStateFamilyWidth
import ExtendibilityPaper.Quantum.TameSelectedTrivialAncilla
import ExtendibilityPaper.Quantum.TameSelectedWitnessRestriction

/-!
# Audit of the released selected-witness pipeline

This aggregate checks 229 exact public declaration names from 38 released modules,
including selected geometric circuits, actual positive witnesses, reconstruction,
macro extension, selected anchors, same-channel coherence, overlap compatibility,
and the actual ordinary and ancillary atlases. Each check
collects transitive axioms and permits only the standard Lean logical trio.

The scope includes the constructed global atlases and actual physical path
transport, uniformly with spectators. It does not certify a prescribed
closed-collar fiber theorem.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``ExtendibilityPaper.Geometry.WorkingCollar.selectedWitnessRegion,
    ``ExtendibilityPaper.Geometry.WorkingCollar.outer_mem_selectedWitnessRegion_iff,
    ``ExtendibilityPaper.Geometry.WorkingCollar.selectedWitnessRegion_empty,
    ``ExtendibilityPaper.Geometry.WorkingCollar.selectedWitnessRegion_univ,
    ``ExtendibilityPaper.Geometry.WorkingCollar.selectedWitnessRegion_subset_witnessRegion,
    ``ExtendibilityPaper.Geometry.WorkingCollar.inclusion_image_selectedWitnessRegion,
    ``ExtendibilityPaper.Geometry.Layer.outside_backward_subset,
    ``ExtendibilityPaper.Geometry.Circuit.outside_cone_subset,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.support_clopen_dichotomy_of_boundaryMetric_bound,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.selectedCircuit_transforms_of_supportBound,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.selectedCircuit_gate_provenance,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_selected_standard_macro_circuit,
    ``ExtendibilityPaper.Geometry.WorkingCollar.SelectedCompletedBallRealization.exists_exact_branch,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_selectedBallRealization,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_selected_admitted_completion_circuit_eight,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_disjoint_fixedBand,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_disjoint_selectedCut,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_disjoint_selectedCut,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_outside_disjoint_selectedCut,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_outside_protected_selectedCut,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.ReconstructionBallRealization.support_clopen_dichotomy,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_selected_standard_reconstruction_circuit,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_selectedReconstructionBallRealization,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_selected_admitted_reconstruction_completion_circuit_eight,
    ``ExtendibilityPaper.Geometry.WorkingCollar.outwardPlacement_mem_selectedWitnessRegion,
    ``ExtendibilityPaper.Geometry.WorkingCollar.completeStrictSourceBranch_mem_selectedWitnessRegion,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.inwardBallSection_mem_clopen_iff,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.exists_large_roundEnclosure_selected_branch,
    ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_causalRound_selected_branch,
    ``ExtendibilityPaper.Geometry.WorkingCollar.selectedCut_zero,
    ``ExtendibilityPaper.Geometry.WorkingCollar.selectedCut_univ,
    ``ExtendibilityPaper.Geometry.WorkingCollar.selectedCut_eq_placed,
    ``ExtendibilityPaper.Geometry.WorkingCollar.selectedCut_subset_selectedWitnessRegion,
    ``ExtendibilityPaper.Geometry.WorkingCollar.selectedWitnessRegion_subset_selectedCut,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_selected_transforms,
    ``ExtendibilityPaper.Geometry.WorkingCollar.original_mem_fixedBand_iff,
    ``ExtendibilityPaper.Geometry.WorkingCollar.isClosed_selectedDeepOriginal,
    ``ExtendibilityPaper.Geometry.WorkingCollar.fixed_chart_mem_selectedDeepOriginal,
    ``ExtendibilityPaper.Geometry.WorkingCollar.closed_fixed_collar_subset_selectedDeepOriginal,
    ``ExtendibilityPaper.Geometry.WorkingCollar.original_mem_selectedCut_neg_iff,
    ``ExtendibilityPaper.Geometry.WorkingCollar.selectedCut_neg_eq_original_image,
    ``ExtendibilityPaper.Geometry.WorkingCollar.inclusion_image_selectedCut_neg,
    ``ExtendibilityPaper.Geometry.WorkingCollar.selectedCut_neg_independent_innerWidth,
    ``ExtendibilityPaper.Geometry.WorkingCollar.image_selectedWitness_subset_of_stationary_outer,
    ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_outer_of_stationary,
    ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_selectedWitness,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completed_lift_stationary_outer,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_stationary_outer,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_anchored_selectedWitness,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.stationaryRegion_rebase,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.isOpen_preimage_stationaryRegion,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.exists_anchor_from,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.exists_anchor,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.exists_anchor_at_relative,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.stationaryRegion,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.embedding_closed,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.embedding_witness,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_preserves,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.exists_macros,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_diagonal,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_triangle,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_inverse,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_diagonal_state,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_inverse_state,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_triangle_state,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channelIsoWithAncilla,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channelIso,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreGeometry.fixedCollar_subset_selectedDeep,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreGeometry.selectedDeep_eq_deep_union_fixedCollar,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.selectedCore_bounds_of_stationary,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.exists_open_selectedCore,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.selectedSourceCore_sandwich,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.embedding_selectedDeep_of_bounds,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.exists_open_embedding_selectedDeep,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.macroCore_restrict,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.smallCorePullback_coreReadout,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.transitionOriginal_readout,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.hostOriginal_core_protected,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.hostOriginal_readout_ancilla,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.coreReadout_channel,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.cut_eq_original_image,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.selectedCoreToDeep_readout,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.selectedOriginalReadout_injOn,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.sourceCore_sandwich,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.originalAnchor,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.originalAnchor_image,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.coreReadout,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.coreEquiv_symm_apply,
    ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.coreReadout_injOn,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.exists_open_selectedWitness,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.selectedReadout_fullRestriction,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.selectedReadout_fullRestriction_ancilla,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.selectedReadout_mem_stateSet,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.selectedReadout_mem_stateSetWithAncilla,
    ``ExtendibilityPaper.TameSelectedCollarReconstruction.exists_admitted_circuit,
    ``ExtendibilityPaper.TameSelectedCollarReconstruction.exists_recovery,
    ``ExtendibilityPaper.TameSelectedCollarReconstruction.exists_original_recovery,
    ``ExtendibilityPaper.TameSelectedCollarReconstruction.deepReadout_witnessReadout_ancilla,
    ``ExtendibilityPaper.TameSelectedCollarReconstruction.exists_recovery_on_stateSet,
    ``ExtendibilityPaper.TameSelectedCollarReconstruction.deepReadout_injOn_stateSetWithAncilla,
    ``ExtendibilityPaper.TameSelectedCollarReconstruction.addTrivialAncilla_mem,
    ``ExtendibilityPaper.TameSelectedCollarReconstruction.deepReadout_injOn_stateSet,
    ``ExtendibilityPaper.TameSelectedCollarReconstruction.deepReadout_injOn_stateSetWithAncilla_any_width,
    ``ExtendibilityPaper.TameSelectedCollarReconstruction.deepReadout_injOn_stateSet_any_width,
    ``ExtendibilityPaper.TameSelectedMacroCircuit.transfer_transforms,
    ``ExtendibilityPaper.TameSelectedMacroCircuit.exists_geometricData,
    ``ExtendibilityPaper.TameSelectedMacroCircuit.GeometricData.support_in_working_band,
    ``ExtendibilityPaper.TameSelectedMacroCircuit.GeometricData.gate_unclipped,
    ``ExtendibilityPaper.TameSelectedMacroCircuit.GeometricData.compile,
    ``ExtendibilityPaper.TameSelectedMacroCircuit.GeometricData.compile_geometric,
    ``ExtendibilityPaper.TameSelectedMacroCircuit.GeometricData.compile_length,
    ``ExtendibilityPaper.TameSelectedMacroCircuit.GeometricData.compile_counts,
    ``ExtendibilityPaper.TameSelectedMacroCircuit.GeometricData.compile_finite_geometric,
    ``ExtendibilityPaper.TameSelectedMacroExtension.originalReadout_mem,
    ``ExtendibilityPaper.TameSelectedMacroExtension.deepReadout_originalReadout,
    ``ExtendibilityPaper.TameSelectedMacroExtension.originalReadout_eq,
    ``ExtendibilityPaper.TameSelectedMacroExtension.exists_extension_channel,
    ``ExtendibilityPaper.TameSelectedMacroRecovery.cut_zero,
    ``ExtendibilityPaper.TameSelectedMacroRecovery.initial_cut_subset_witness,
    ``ExtendibilityPaper.TameSelectedMacroRecovery.positive_cut_subset_full_cut,
    ``ExtendibilityPaper.TameSelectedMacroRecovery.selectedWitness_subset_cut,
    ``ExtendibilityPaper.TameSelectedMacroRoundGeometry.exists_round_geometry,
    ``ExtendibilityPaper.Geometry.Circuit.cone_disjoint_of_support_disjoint,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_cone_disjoint_fixedBand,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_cone_mem_selectedCut_iff,
    ``ExtendibilityPaper.TameSelectedMacroTransfer.transfer_cone_mem_cut_iff,
    ``ExtendibilityPaper.TameSelectedMacroTransfer.transfer_cone_inter_cut_subset_placed,
    ``ExtendibilityPaper.TameSelectedMacroTransfer.exists_source_of_mem_transfer_cone_cut,
    ``ExtendibilityPaper.TameSelectedMacroTransfer.center_not_mem_fixed_of_gate_hit,
    ``ExtendibilityPaper.TameSelectedMacroTransfer.query_disjoint_fixedCylinder_of_center,
    ``ExtendibilityPaper.TameSelectedMacroTransfer.query_disjoint_fixedCylinder_of_active,
    ``ExtendibilityPaper.TameSelectedMacroWitness.construction_scale,
    ``ExtendibilityPaper.TameSelectedMacroWitness.query_dichotomy,
    ``ExtendibilityPaper.TameSelectedMacroWitness.output_consistent,
    ``ExtendibilityPaper.TameSelectedMacroWitness.transfer_protected_core,
    ``ExtendibilityPaper.TameSelectedMacroWitness.compile_protected_cut,
    ``ExtendibilityPaper.TameSelectedMacroWitness.compile_preserves_cut_operator,
    ``ExtendibilityPaper.TameSelectedMacroWitness.coreReadout,
    ``ExtendibilityPaper.TameSelectedMacroWitness.exists_original_witness_channel_full,
    ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.deepReadout,
    ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.deepReadout_witnessReadout,
    ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.deepReadout_witnessReadout_ancilla,
    ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel,
    ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_preserves_core_operator,
    ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_preserves_core_ancilla,
    ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_preserves_spectator,
    ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_consistent,
    ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_consistent_of_width,
    ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_consistent_ancilla,
    ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.channel_consistent_ancilla_of_width,
    ``ExtendibilityPaper.TameSelectedMacroWitnessReadout.exists_uniform_channel,
    ``ExtendibilityPaper.TameSelectedNearbyChannel.MacroPreserves,
    ``ExtendibilityPaper.TameSelectedNearbyChannel.MacroCore,
    ``ExtendibilityPaper.TameSelectedNearbyChannel.channel,
    ``ExtendibilityPaper.TameSelectedNearbyChannel.channel_preserves,
    ``ExtendibilityPaper.TameSelectedNearbyChannel.channel_preservesA,
    ``ExtendibilityPaper.TameSelectedQuantumChart.exists_chart,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.isOpen_domain,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.channel_preserves,
    ``ExtendibilityPaper.TameSelectedRoundBranch.exists_admitted_causalRound_branch,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSet,
    ``ExtendibilityPaper.TameSelectedStateFamily.mem_stateSet_iff,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSet_empty,
    ``ExtendibilityPaper.TameSelectedStateFamily.full_stateSet_subset,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSet_nonempty_iff,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSet_mono_fixed,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSet_univ,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla,
    ``ExtendibilityPaper.TameSelectedStateFamily.mem_stateSetWithAncilla_iff,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla_empty,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla_nonempty_iff,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla_mono_fixed,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla_univ,
    ``ExtendibilityPaper.TameSelectedStateFamily.witnessReadout_fullRestriction_ancilla,
    ``ExtendibilityPaper.TameSelectedStateFamily.full_stateSetWithAncilla_subset,
    ``ExtendibilityPaper.TameSelectedStateFamily.mem_rawStateSet_width_iff,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSet_width_eq_of_le,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSet_width_eq,
    ``ExtendibilityPaper.TameSelectedStateFamily.mem_rawStateSetWithAncilla_width_iff,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla_width_eq_of_le,
    ``ExtendibilityPaper.TameSelectedStateFamily.stateSetWithAncilla_width_eq,
    ``ExtendibilityPaper.TameSelectedStateFamily.mem_stateSet_iff_trivialAncilla,
    ``ExtendibilityPaper.TameSelectedStateFamily.mem_stateSetWithTrivialAncilla_iff,
    ``ExtendibilityPaper.TameSelectedWitnessRestriction.visible_subset_host,
    ``ExtendibilityPaper.TameSelectedWitnessRestriction.pulledWitnessChannel,
    ``ExtendibilityPaper.TameSelectedWitnessRestriction.witnessReadout_pulledWitnessChannel,
    ``ExtendibilityPaper.TameSelectedWitnessRestriction.witnessReadout_pulledWitnessChannel_ancilla,
    ``ExtendibilityPaper.TameSelectedWitnessRestriction.pulledWitnessChannel_isConsistent,
    ``ExtendibilityPaper.TameSelectedWitnessRestriction.pulledWitnessChannel_mem_withAncilla,
    ``ExtendibilityPaper.TameSelectedWitnessRestriction.channel_mem_stateSet,
    ``ExtendibilityPaper.TameSelectedWitnessRestriction.channel_mem_stateSetWithAncilla,
    ``ExtendibilityPaper.TameSelectedWitnessRestriction.channel_mem_of_informationConvex,
    ``ExtendibilityPaper.TameSelectedWitnessRestriction.channel_mem_of_informationConvexWithAncilla,
    ``ExtendibilityPaper.TameSelectedNearbyChoice.comparison_congr,
    ``ExtendibilityPaper.TameSelectedNearbyChoice.coreReadout_comparison_eq,
    ``ExtendibilityPaper.TameSelectedNearbyChoice.comparison_eqOn,
    ``ExtendibilityPaper.TameSelectedNearbyChoice.comparison_eqOn_of_macroPreserves,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.embedding_deep_core,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_eqOn_of_embedding_eq,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.exists_open_channel_overlap_preimage,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.exists_open_channel_overlap,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.exists_open_embedding_overlap_preimage,
    ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.exists_open_embedding_overlap,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.exists_open_channel_overlap,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.iso,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.iso_forward,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.iso_backward,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.iso_self,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.iso_triangle,
    ``ExtendibilityPaper.TameSelectedQuantumChart.chosenChart,
    ``ExtendibilityPaper.TameSelectedQuantumChart.atlas,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.isoWithAncilla,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.isoWithAncilla_forward,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.isoWithAncilla_backward,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.isoWithAncilla_self,
    ``ExtendibilityPaper.TameSelectedQuantumChart.Chart.isoWithAncilla_triangle,
    ``ExtendibilityPaper.TameSelectedQuantumChart.atlasWithAncilla,
    ``ExtendibilityPaper.TameSelectedQuantumChart.atlasWithAncilla_domain,
    ``ExtendibilityPaper.TameSelectedQuantumChart.atlasRepresentative_toEquiv,
    ``ExtendibilityPaper.TameSelectedQuantumChart.atlasRepresentativeWithAncilla_toEquiv,
    ``ExtendibilityPaper.TameSelectedQuantumChart.atlasRepresentativeWithAncilla_forward,
    ``ExtendibilityPaper.TameSelectedQuantumChart.atlasRepresentativeWithAncilla_backward,
    ``ExtendibilityPaper.TameSelectedTransport.bufferedTransport,
    ``ExtendibilityPaper.TameSelectedTransport.hasQuantumHomotopyTransport_buffered,
    ``ExtendibilityPaper.TameSelectedTransport.bufferedTransportWithAncilla,
    ``ExtendibilityPaper.TameSelectedTransport.bufferedTransport_toEquiv,
    ``ExtendibilityPaper.TameSelectedTransport.bufferedTransportWithAncilla_toEquiv,
    ``ExtendibilityPaper.TameSelectedTransport.bufferedTransportWithAncilla_forward,
    ``ExtendibilityPaper.TameSelectedTransport.bufferedTransportWithAncilla_backward ]
  for decl in declarations do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
  logInfo m!"Selected pipeline audit passed: {declarations.size} declarations."

#print axioms ExtendibilityPaper.TameSelectedMacroWitness.exists_original_witness_channel_full
#print axioms ExtendibilityPaper.TameSelectedCollarReconstruction.deepReadout_injOn_stateSetWithAncilla_any_width
#print axioms ExtendibilityPaper.TameSelectedMacroExtension.exists_extension_channel
#print axioms ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channelIsoWithAncilla
