import ExtendibilityPaper.Quantum.ImmersedConstraintsAudit
import ExtendibilityPaper.Quantum.ImmersedBranchGeometry
import ExtendibilityPaper.Quantum.ImmersedGeometricCircuit
import ExtendibilityPaper.Quantum.ImmersedSourceCircuit
import ExtendibilityPaper.Quantum.ImmersedSourceConsistency
import ExtendibilityPaper.Quantum.ImmersedSourceConsistencyAncilla
import ExtendibilityPaper.Quantum.ImmersedBranchCausal
import ExtendibilityPaper.Quantum.ImmersedSourceCircuitBuilder
import ExtendibilityPaper.Quantum.ImmersedAdmittedCircuit
import ExtendibilityPaper.Quantum.ImmersedBranchReference
import ExtendibilityPaper.Quantum.ImmersedLocalWitness
import ExtendibilityPaper.Quantum.ImmersedBranchWitnessReference
import ExtendibilityPaper.Quantum.ImmersedBranchWitness
import ExtendibilityPaper.Quantum.ImmersedBranchSeed
import ExtendibilityPaper.Quantum.RoundBallCircuit
import ExtendibilityPaper.Quantum.RoundBallUniqueness
import ExtendibilityPaper.Quantum.RoundBallEmbedding
import ExtendibilityPaper.Quantum.RoundBallConsistency
import ExtendibilityPaper.Quantum.ImmersedWitnessAncilla
import ExtendibilityPaper.Quantum.ImmersedRoundCausalWitness
import ExtendibilityPaper.Quantum.ImmersedRoundCausalWitnessAncilla
import ExtendibilityPaper.Quantum.ImmersedRoundCausalCover
import ExtendibilityPaper.Quantum.ImmersedRoundCausalDichotomy
import ExtendibilityPaper.Quantum.TameRoundBranch
import ExtendibilityPaper.Quantum.ImmersedSourceCausalCover
import ExtendibilityPaper.Quantum.TameMacroCircuit
import ExtendibilityPaper.Geometry.WorkingCollarCausalTransfer
import ExtendibilityPaper.Quantum.TameMacroRoundGeometry
import ExtendibilityPaper.Quantum.TameMacroTransfer
import ExtendibilityPaper.Quantum.TameMacroCircuitCore
import ExtendibilityPaper.Quantum.TameMacroWitness
import ExtendibilityPaper.Quantum.TameMacroWitnessReadout
import ExtendibilityPaper.Quantum.TameMacroWitnessFull
import ExtendibilityPaper.Quantum.BallDataRadius
import ExtendibilityPaper.Quantum.ImmersedDataRadius
import ExtendibilityPaper.Quantum.RoundBallWitnessTransfer
import ExtendibilityPaper.Quantum.RoundBallPhysical
import ExtendibilityPaper.Quantum.RoundBallExistence
import ExtendibilityPaper.Quantum.RoundBallGlobal
import ExtendibilityPaper.Quantum.GlobalStateExistence
import ExtendibilityPaper.Quantum.TameMacroExtensionRetained
import ExtendibilityPaper.Quantum.TameNearbyFixedReadout
import ExtendibilityPaper.Quantum.TameNearbyProtectedChannel
import ExtendibilityPaper.Geometry.ProtectedInnerCollar
import ExtendibilityPaper.Geometry.WorkingCollarStationaryInward
import ExtendibilityPaper.Quantum.ProtectedInnerCollarReadout
import ExtendibilityPaper.Quantum.TameAnchoredProtectedGeometry
import ExtendibilityPaper.Transport.AtlasProtected
import ExtendibilityPaper.Quantum.TameAnchoredProtectedReadout
import ExtendibilityPaper.Transport.AtlasPullback
import ExtendibilityPaper.Quantum.TameProtectedAtlas
import ExtendibilityPaper.MainProtectedTransport
import ExtendibilityPaper.MainProtectedTransportGlobal
import ExtendibilityPaper.Quantum.TameSelectedAudit
import Lean.Util.CollectAxioms

/-!
# Transitive trust check for immersed recovery circuits

The checked path starts with actual source occurrences and original physical
ball references, proves the reference and partial-trace coordinate changes,
transports purification recovery, and compiles geometric layers into physical
channels on the complete local-ball witness family. Full geometric admission
is retained before extracting finite spin configurations. Source circuit
compilation, consistency under source embeddings with every spectator, and
actual causal factorization with the physical distance bound are included.
The audit also covers compilation from admitted geometric provenance,
reference-seeded uniqueness, explicit positive local witnesses, agreement on
finite common occurrence patches, causal construction of consistent outputs,
and reference-seeded reconstruction from subregions of tested open balls.
The actual completed round-ball circuit and translated round-ball uniqueness
theorems are checked as well. Their branch embeddings and positive witness
comparisons produce consistent circuit outputs with every spectator; the
round causal covers are constructed directly from geometric ball data.
The actual tame round-enclosure branches and the alternative of an unchanged
original reference test are also checked, including all spectator outputs.
The same-channel ordinary, spectator, and protected-core conclusions are
included, together with radius restriction of everywhere-defined data,
round witness transfer, and exact physical-coordinate round consistency.
Finally, a supplied reference constructs the positive seed, actual macro
growth supplies round witnesses at every radius, and uniqueness assembles
the global state with its prescribed reference-ball densities.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``ExtendibilityPaper.FiniteSystem.restriction_relabel,
    ``ExtendibilityPaper.FiniteSystem.ancilla_restriction_relabel,
    ``ExtendibilityPaper.RecoveryFor.relabel,
    ``ExtendibilityPaper.RecoveryFor.relabel_on_extension,
    ``ExtendibilityPaper.LocallyRecoverable.relabel_of_naturality,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullOccurrenceEquiv,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullBasisEquiv,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullConfiguration,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullSites_regionSites,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullToPhysical_restriction,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.ancilla_pullToPhysical_restriction_state,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullToPhysical_branch_restriction,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullToPhysical_reference,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference_restriction_eq_pullFromPhysical,
    ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.consistent_of_ball_consistent,
    ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.informationConvex_subset,
    ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.reference_eq_pullFromPhysical,
    ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.reference_recoverable,
    ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.localGate,
    ``ExtendibilityPaper.ImmersedBranchCircuit.witnessStatesWithAncilla_subset,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerStep.channel,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerStep.realizes_ancilla,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.channel,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.realizes_ancilla,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.coherent,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.preserves_joint,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.isoWithAncilla,
    ``ExtendibilityPaper.ImmersedConstraints.Source.occurrenceLayer_transforms,
    ``ExtendibilityPaper.ImmersedConstraints.Source.occurrenceCircuit_transforms,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.patch_inter_preimage_eq_section_image,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.sourceGate_transforms,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullConfigurationGate_ambient_eq_occurrenceGate,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.toConfigurationFamily,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.localGate,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.exists_channel,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.channel_realizes_ancilla,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerStep.toFiniteStep,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.geometric_transforms,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_geometric,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_length,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_counts,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.image_toFiniteCircuit_cone_subset,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.channel,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.realizes_ancilla,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.exists_channel,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.coherent,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.preserves_joint,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.isoWithAncilla,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.section_mem_iff,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.section_readout_toTarget,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.section_readout_toTarget_state,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.section_readout_toTarget_ancilla,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.section_reference_toTarget,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.isConsistentOn_toTarget_iff,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.isConsistentOn_fromTarget_iff,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexOn_toTarget_iff,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexOn_fromTarget_iff,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexOn_channelIso,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.traceLeft_toTarget_state,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fromTarget_toTarget_ancilla_state,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.toTarget_fromTarget_ancilla_state,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_toTarget_ancilla_state,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_fromTarget_ancilla_state,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.witnessStatesWithAncilla_toTarget_iff,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.witnessStatesWithAncilla_fromTarget_iff,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexWithAncilla_toTarget_iff,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexWithAncilla_fromTarget_iff,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexWithAncilla_channelIso,
    ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.exists_uniform_informationConvexWithAncilla_channelIso,
    ``ExtendibilityPaper.ImmersedBranchCircuit.occurrencePosition_eq_map,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerStep.support_position_mem_ball,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerStep.physical_supportBound,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalBase_subset,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalChannel,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causal_factorization,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causal_factorization_ancilla,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causal_factorization_state,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causal_factorization_ancilla_state,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalBase_subset_cone,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.geometric_physicalSupportBound,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalBase_near_physical,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalBase_near_sourceImage,
    ``ExtendibilityPaper.Geometry.Gate.Transforms.inter_host,
    ``ExtendibilityPaper.Geometry.Layer.Transforms.inter_host,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.HasProvenance,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.HasProvenance.input_subset,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.exists_ofTransforms_inter,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.exists_ofTransforms,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.ofTransforms,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.ofTransforms_geometric,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.ofTransforms_finite_geometric,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.exists_channel_ofTransforms,
    ``ExtendibilityPaper.ImmersedConstraints.AdmittedRecipe,
    ``ExtendibilityPaper.ImmersedConstraints.admittedRecipeFamily,
    ``ExtendibilityPaper.ImmersedConstraints.HasAdmittedRecipeProvenance,
    ``ExtendibilityPaper.ImmersedConstraints.compileAdmittedCircuit,
    ``ExtendibilityPaper.ImmersedConstraints.compileAdmittedCircuit_geometric,
    ``ExtendibilityPaper.ImmersedConstraints.exists_channel_of_admittedCircuit,
    ``ExtendibilityPaper.PatchCircuit.LayerPlan.realizes,
    ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.realizes,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerStep.realizes,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.realizes,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.referenceOutput,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.reference_output_eq,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.reference_output_mem_eq,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.reference_output_subset_singleton,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.reference_output_subsingleton,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.reference_output_eq_singleton,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.reference_output_eq_singleton_iff,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.realizes,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.referenceOutput,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.reference_output_eq,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.reference_output_subset_singleton,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.reference_output_subsingleton,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.reference_output_eq_singleton,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.ball_subset_of_patch_subset,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.patch_eq_inter_preimage,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.basisEquiv_apply_occurrenceEquiv,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.basisEquiv_symm_apply,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.nested_mem_iff,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.nested_subsetBasisEquiv,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.nested_section_readout,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.nested_section_readout_state,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.nested_section_readout_ancilla,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.nested_reference_readout,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference_isConsistentOn,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.restricted_reference_isConsistentOn,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.exists_consistent_on_subset,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.restricted_reference_mem_informationConvexOn,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.informationConvexOn_nonempty,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.finiteLabels,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.label_injective_on_branch,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.finiteOccurrenceEquiv,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.finiteBasisEquiv,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.finiteBasisEquiv_eq,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.finiteLabels_subset,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.finite_mem_iff,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.finiteSubsetBasisEquiv,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.finite_readout,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.finite_readout_state,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference_finite_readout,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference_restrict_common,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference_restrict_of_sites_subset,
    ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.reference_eq_restrict_branch,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalBase_subset_host,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalChannel_on_localWitness,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_eq_localWitness,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.allCausal_supports_subset_host_of_cone,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.target_subset_host_of_cone,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalBase_subset_host_of_cone,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.matchesCausal_branch,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalChannel_on_branch,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_eq_branch,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_eq_branch_of_cone,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_reference_of_cone,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_consistent_of_cones,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.exists_consistent_output_of_cones,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seedReference,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seedOutput,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seed_restriction_eq,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seed_output_eq,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seed_output_mem_eq,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seed_output_subsingleton,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seed_output_eq_singleton,
    ``ExtendibilityPaper.RoundBallSource.sourceGate_eq_pullback,
    ``ExtendibilityPaper.RoundBallSource.admittedRecipeOfPhysical,
    ``ExtendibilityPaper.RoundBallSource.hasAdmittedRecipeProvenance_pullback,
    ``ExtendibilityPaper.RoundBallSource.compilePhysicalCircuit,
    ``ExtendibilityPaper.RoundBallSource.compilePhysicalCircuit_geometric,
    ``ExtendibilityPaper.RoundBallSource.exists_channel_of_physicalCircuit,
    ``ExtendibilityPaper.RoundBallUniqueness.rawSet_subsingleton_of_sourceCircuit,
    ``ExtendibilityPaper.RoundBallUniqueness.stateSet_subsingleton_of_sourceCircuit,
    ``ExtendibilityPaper.RoundBallUniqueness.stateSet_subsingleton_of_physicalCircuit,
    ``ExtendibilityPaper.RoundBallUniqueness.stateSet_subsingleton_zero,
    ``ExtendibilityPaper.RoundBallUniqueness.stateSet_subsingleton_on,
    ``ExtendibilityPaper.RoundBallUniqueness.stateSet_subsingleton,
    ``ExtendibilityPaper.RoundBallUniqueness.rawSet_subsingleton_on,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.roundBallEmbedding,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.continuous_roundBallEmbedding,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.isEmbedding_roundBallEmbedding,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.range_roundBallEmbedding,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.roundBallEmbedding_visible_image,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.roundBallEmbedding_witness_image,
    ``ExtendibilityPaper.RoundBallConsistency.pulledWitness_isConsistent,
    ``ExtendibilityPaper.RoundBallConsistency.pulled_visible_mem_rawSet,
    ``ExtendibilityPaper.RoundBallConsistency.pulled_visible_mem_stateSet,
    ``ExtendibilityPaper.RoundBallConsistency.image_informationConvex_subsingleton_on,
    ``ExtendibilityPaper.RoundBallConsistency.host_visible_eq_on,
    ``ExtendibilityPaper.RoundBallConsistency.finite_host_visible_eq_on,
    ``ExtendibilityPaper.RoundBallConsistency.host_visible_eq,
    ``ExtendibilityPaper.ImmersedConstraints.witness_output_traceLeft,
    ``ExtendibilityPaper.ImmersedConstraints.witness_output_consistent_ancilla,
    ``ExtendibilityPaper.ImmersedConstraints.witness_output_mem_informationConvexWithAncilla,
    ``ExtendibilityPaper.ImmersedConstraints.witness_output_preserves_spectator,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.RoundCausalCover,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.round_causalBase_eq,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_consistent_of_roundCovers,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standardFiniteExtendible,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standard_output_consistent_of_roundCovers,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standardWitnessChannel,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standardWitnessChannel_preserves_consistency,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.exists_consistent_output_of_roundCovers,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standard_output_consistent_of_roundCovers_ancilla,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standard_output_mem_informationConvexWithAncilla_of_roundCovers,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.exists_uniform_witness_channel_of_roundCovers,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalBase_subset_branch_closedBall,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.RoundCausalCover.ofBranchGeometry,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.RoundCausalCover.ofBranchBounds,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.untouched_source_subset,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_reference_of_untouched,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_consistent_of_roundCausalOrUntouched,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standardWitnessChannel_preserves_consistency_of_dichotomy,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standard_output_consistent_of_roundCausalOrUntouched_ancilla,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standard_output_mem_informationConvexWithAncilla_of_dichotomy,
    ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.exists_uniform_witness_channel_of_dichotomy,
    ``ExtendibilityPaper.TameRoundBranch.working_width_lt,
    ``ExtendibilityPaper.TameRoundBranch.ballSection_data_buffer,
    ``ExtendibilityPaper.TameRoundBranch.exists_admitted_causalRound_branch,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.sourcePoint_mem_toFiniteCircuit_cone,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_cone_subset_regionSites,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.sourcePoint_mem_toFiniteCircuit_causalBase,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_query_untouched,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_causalBase_norm_le,
    ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.roundCausalCover_of_sourceBounds,
    ``ExtendibilityPaper.TameMacroCircuit.transfer_transforms,
    ``ExtendibilityPaper.TameMacroCircuit.exists_geometricData,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.support_in_working_band,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.gate_unclipped,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_geometric,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_length,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_counts,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_finite_geometric,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_cone_subset_placed,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_cone_inter_cut_subset_placed,
    ``ExtendibilityPaper.Geometry.WorkingCollar.exists_bandPoint_of_mem_transferCircuit_cone_cut,
    ``ExtendibilityPaper.Geometry.WorkingCollar.exists_source_of_mem_transferCircuit_cone_cut,
    ``ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_cone_inter_cut_subset_source_enclosure,
    ``ExtendibilityPaper.TameMacroRoundGeometry.exists_round_geometry,
    ``ExtendibilityPaper.TameMacroCircuit.placedSourceSet_mono,
    ``ExtendibilityPaper.TameMacroCircuit.transfer_cone_subset_placed,
    ``ExtendibilityPaper.TameMacroCircuit.transfer_cone_inter_cut_subset_placed,
    ``ExtendibilityPaper.TameMacroCircuit.exists_source_of_mem_transfer_cone_cut,
    ``ExtendibilityPaper.TameMacroCircuit.transfer_gate_support_provenance,
    ``ExtendibilityPaper.TameMacroCircuit.transfer_support_subset_placed,
    ``ExtendibilityPaper.TameMacroCircuit.raw_inter_nonempty_of_placed_inter_nonempty,
    ``ExtendibilityPaper.TameMacroCircuit.raw_hit_of_transfer_hit,
    ``ExtendibilityPaper.TameMacroCircuit.initial_cut_subset_witness,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.transfer_protected_core,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_protected_core,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_protected_cut,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_finite_protected_core,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_cut_operator,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_cut_operator_ancilla,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_cut,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_core_operator,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_core_operator_ancilla,
    ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_core,
    ``ExtendibilityPaper.TameMacroWitness.construction_scale,
    ``ExtendibilityPaper.TameMacroWitness.query_dichotomy,
    ``ExtendibilityPaper.TameMacroWitness.output_consistent,
    ``ExtendibilityPaper.TameMacroWitness.exists_witness_channel,
    ``ExtendibilityPaper.TameMacroWitness.exists_original_witness_channel,
    ``ExtendibilityPaper.TameMacroWitness.exists_original_witness_channel_with_core,
    ``ExtendibilityPaper.TameMacroWitnessReadout.deepReadout_witnessReadout,
    ``ExtendibilityPaper.TameMacroWitnessReadout.deepReadout_witnessReadout_ancilla,
    ``ExtendibilityPaper.TameMacroWitnessReadout.coreReadout,
    ``ExtendibilityPaper.TameMacroWitnessReadout.coreReadout_deepReadout_ancilla,
    ``ExtendibilityPaper.TameMacroWitnessReadout.channel,
    ``ExtendibilityPaper.TameMacroWitnessReadout.channel_preserves_cut,
    ``ExtendibilityPaper.TameMacroWitnessReadout.channel_consistent,
    ``ExtendibilityPaper.TameMacroWitnessReadout.channel_consistent_of_width,
    ``ExtendibilityPaper.TameMacroWitnessReadout.channel_consistent_ancilla,
    ``ExtendibilityPaper.TameMacroWitnessReadout.channel_preserves_spectator,
    ``ExtendibilityPaper.TameMacroWitnessReadout.exists_uniform_channel,
    ``ExtendibilityPaper.TameMacroWitness.exists_original_witness_channel_full,
    ``ExtendibilityPaper.BallData.restrictRadius,
    ``ExtendibilityPaper.BallData.restrictRadius_finiteMarginal,
    ``ExtendibilityPaper.BallData.restrictRadius_regionReference,
    ``ExtendibilityPaper.BallData.restrictRadius_reference,
    ``ExtendibilityPaper.BallData.restrictRadius_recipeReference,
    ``ExtendibilityPaper.BallData.restrictRadius_extendible,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference_restrictRadius,
    ``ExtendibilityPaper.ImmersedConstraints.isConsistentOn_restrictRadius_iff,
    ``ExtendibilityPaper.RoundBallStateFamily.witnessSet_restrictRadius,
    ``ExtendibilityPaper.RoundBallWitnessTransfer.roundEmbedding,
    ``ExtendibilityPaper.RoundBallWitnessTransfer.isEmbedding_roundEmbedding,
    ``ExtendibilityPaper.RoundBallWitnessTransfer.roundEmbedding_witness_image,
    ``ExtendibilityPaper.RoundBallWitnessTransfer.roundEmbedding_visible_image,
    ``ExtendibilityPaper.RoundBallWitnessTransfer.range_roundEmbedding,
    ``ExtendibilityPaper.RoundBallWitnessTransfer.pullWitness_mem,
    ``ExtendibilityPaper.RoundBallWitnessTransfer.stateSet_nonempty_of_consistent,
    ``ExtendibilityPaper.RoundBallWitnessTransfer.witnessSet_nonempty_next,
    ``ExtendibilityPaper.RoundBallWitnessTransfer.stateSet_nonempty_next,
    ``ExtendibilityPaper.RoundBallWitnessTransfer.pushWitness_isConsistent,
    ``ExtendibilityPaper.RoundBallWitnessTransfer.pushWorkingWitness_isConsistent,
    ``ExtendibilityPaper.RoundBallWitnessTransfer.stateSet_nonempty_of_le,
    ``ExtendibilityPaper.RoundBallPhysical.IsConsistent.restrict,
    ``ExtendibilityPaper.RoundBallPhysical.branch_consistent_iff,
    ``ExtendibilityPaper.RoundBallPhysical.fromPhysical_consistent,
    ``ExtendibilityPaper.RoundBallPhysical.exists_consistent_of_witness_nonempty,
    ``ExtendibilityPaper.RoundBallPhysical.physicalWitness_isConsistent,
    ``ExtendibilityPaper.RoundBallPhysical.innerReadout_physicalWitness,
    ``ExtendibilityPaper.RoundBallPhysical.inner_restriction_eq,
    ``ExtendibilityPaper.RoundBallExistence.witnessSet_nonempty_step,
    ``ExtendibilityPaper.RoundBallExistence.witnessSet_nonempty_from_seed,
    ``ExtendibilityPaper.RoundBallExistence.witnessSet_nonempty,
    ``ExtendibilityPaper.RoundBallGlobal.RoundFamily.finiteMarginal_independent,
    ``ExtendibilityPaper.RoundBallGlobal.RoundFamily.toGlobalState,
    ``ExtendibilityPaper.RoundBallGlobal.RoundFamily.toGlobalState_consistent,
    ``ExtendibilityPaper.RoundBallGlobal.RoundFamily.global_unique,
    ``ExtendibilityPaper.RoundBallGlobal.exists_unique_consistent,
    ``ExtendibilityPaper.global_state_from_extendible_data,
    ``ExtendibilityPaper.global_state_from_extendible_data_scales,
    ``ExtendibilityPaper.TameMacroExtensionRetained.originalReadout_eq,
    ``ExtendibilityPaper.TameMacroExtensionRetained.originalReadout_comp_eqOn,
    ``ExtendibilityPaper.TameMacroExtensionRetained.originalReadout_eq_of_width,
    ``ExtendibilityPaper.TameNearbyFixedReadout.occurrenceEquiv,
    ``ExtendibilityPaper.TameNearbyFixedReadout.occurrenceEquiv_label,
    ``ExtendibilityPaper.TameNearbyFixedReadout.occurrenceEquiv_source,
    ``ExtendibilityPaper.TameNearbyFixedReadout.basisEquiv_symm_apply,
    ``ExtendibilityPaper.TameNearbyFixedReadout.coordinates,
    ``ExtendibilityPaper.TameNearbyFixedReadout.coordinates_subsetReadout,
    ``ExtendibilityPaper.TameNearbyFixedReadout.originalSubsetReadout_channel,
    ``ExtendibilityPaper.TameNearbyFixedReadout.originalSubsetReadout_channel_state,
    ``ExtendibilityPaper.TameNearbyFixedReadout.originalSubsetReadout_channel_ancilla,
    ``ExtendibilityPaper.TameNearbyFixedReadout.originalSubsetReadout_channel_ancilla_state,
    ``ExtendibilityPaper.TameNearbyFixedReadout.image_eq_of_fixes,
    ``ExtendibilityPaper.TameNearbyFixedReadout.originalSubsetReadout_macro_channel_ancilla_state,
    ``ExtendibilityPaper.TameNearbyProtectedChannel.comparison,
    ``ExtendibilityPaper.TameNearbyProtectedChannel.originalSubsetReadout_comparison_ancilla_state,
    ``ExtendibilityPaper.TameNearbyProtectedChannel.originalSubsetReadout_comparison_eqOn,
    ``ExtendibilityPaper.TameNearbyProtectedChannel.originalSubsetReadout_comparison_of_width,
    ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.region_eq_chart_image,
    ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.collarMap_injective,
    ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.parameterEquiv,
    ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.regionEquiv_trans,
    ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.image_original_region_eq,
    ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.normal_eq_of_eqOn_open,
    ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.regionEquiv_physical,
    ``ExtendibilityPaper.Geometry.ProtectedInnerCollar.physical_image_eq,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completed_lift_stationary_inward,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_stationary_inward,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.physicalAgreement_of_stationary,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.occurrenceEquiv,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.occurrenceEquiv_label,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.occurrenceEquiv_source,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.occurrenceEquiv_trans,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.basisEquiv,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.basisEquiv_symm_apply,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.basisEquiv_trans,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.readout,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.coordinates_comp,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.coordinates_comp_ancilla,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.coordinates_comp_ancilla_state,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.embedded_region_image,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.embedding_regionEquiv,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.nearby_occurrenceEquiv_eq,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.nearby_basisEquiv_eq,
    ``ExtendibilityPaper.ProtectedInnerCollarReadout.nearby_coordinates_eq,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.embedding_original_eq,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.embedding_inwardStrip,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.embedding_protectedInnerCollar_image,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.exists_open_protectedInnerCollar,
    ``ExtendibilityPaper.TameAnchoredChannel.Anchor.exists_open_protected_embedding,
    ``ExtendibilityPaper.Transport.AtlasTransport.identify_preserves_readout_of_continuous,
    ``ExtendibilityPaper.Transport.AtlasTransport.segment_preserves_readout,
    ``ExtendibilityPaper.Transport.AtlasTransport.pathAction_preserves_readout,
    ``ExtendibilityPaper.Transport.AtlasTransport.quantumHomotopyTransport_preservesReadout,
    ``ExtendibilityPaper.Transport.AtlasTransport.protectedHomotopyTransport,
    ``ExtendibilityPaper.Transport.AtlasTransport.protectedHomotopyTransport_toEquiv,
    ``ExtendibilityPaper.Transport.AtlasTransport.exists_uniform_protected_transport,
    ``ExtendibilityPaper.TameAnchoredProtectedReadout.channel_readout_eq_of_parameter,
    ``ExtendibilityPaper.TameQuantumChart.Chart.exists_open_protected_readout,
    ``ExtendibilityPaper.Transport.AtlasTransport.pullback,
    ``ExtendibilityPaper.Transport.AtlasTransport.pullback_intervalSequence,
    ``ExtendibilityPaper.Transport.AtlasTransport.pullback_pathAction,
    ``ExtendibilityPaper.Transport.AtlasTransport.quantumPullback_preservesReadout,
    ``ExtendibilityPaper.Transport.AtlasTransport.protectedQuantumPullback,
    ``ExtendibilityPaper.Transport.AtlasTransport.protectedQuantumPullback_forward,
    ``ExtendibilityPaper.Transport.AtlasTransport.protectedQuantumPullback_backward,
    ``ExtendibilityPaper.TameProtectedAtlas.familyReadout,
    ``ExtendibilityPaper.TameProtectedAtlas.locallyPreservesReadout,
    ``ExtendibilityPaper.TameProtectedTransport.buffered_preservesReadout,
    ``ExtendibilityPaper.TameProtectedTransport.bufferedProtectedTransport,
    ``ExtendibilityPaper.TameProtectedTransport.bufferedProtectedTransport_forward,
    ``ExtendibilityPaper.TameProtectedTransport.bufferedProtectedTransport_backward,
    ``ExtendibilityPaper.TameProtectedTransport.hasQuantumHomotopyTransport_buffered,
    ``ExtendibilityPaper.TameProtectedTransport.globalFamilyReadout,
    ``ExtendibilityPaper.TameProtectedTransport.preservesReadout,
    ``ExtendibilityPaper.TameProtectedTransport.protectedTransport,
    ``ExtendibilityPaper.TameProtectedTransport.protectedTransport_forward,
    ``ExtendibilityPaper.TameProtectedTransport.protectedTransport_backward,
    ``ExtendibilityPaper.TameProtectedTransport.hasQuantumHomotopyTransport]
  for decl in declarations do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
  logInfo m!"Immersed branch audit passed for {declarations.size} declarations."

#print axioms ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.reference_recoverable
#print axioms ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.realizes_ancilla
#print axioms ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.channel_realizes_ancilla
#print axioms ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.exists_channel
#print axioms ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.isConsistentOn_toTarget_iff
#print axioms ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.exists_uniform_informationConvexWithAncilla_channelIso
#print axioms ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causal_factorization_ancilla_state
#print axioms ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalBase_near_physical
#print axioms ExtendibilityPaper.ImmersedConstraints.exists_channel_of_admittedCircuit
#print axioms ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.reference_output_eq_singleton_iff
#print axioms ExtendibilityPaper.ImmersedConstraints.BallSection.reference_isConsistentOn
#print axioms ExtendibilityPaper.ImmersedConstraints.BallSection.reference_restrict_common
#print axioms ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.exists_consistent_output_of_cones

#print axioms ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seed_output_subsingleton
#print axioms ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seed_output_eq_singleton
#print axioms ExtendibilityPaper.RoundBallSource.exists_channel_of_physicalCircuit
#print axioms ExtendibilityPaper.RoundBallUniqueness.stateSet_subsingleton_on
#print axioms ExtendibilityPaper.RoundBallUniqueness.stateSet_subsingleton
#print axioms ExtendibilityPaper.ImmersedConstraints.BallSection.isEmbedding_roundBallEmbedding
#print axioms ExtendibilityPaper.RoundBallConsistency.finite_host_visible_eq_on
#print axioms ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.exists_uniform_witness_channel_of_roundCovers
#print axioms ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.RoundCausalCover.ofBranchGeometry

#print axioms ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.roundCausalCover_of_sourceBounds
#print axioms ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_finite_geometric
#print axioms ExtendibilityPaper.Geometry.WorkingCollar.transferCircuit_cone_inter_cut_subset_source_enclosure
#print axioms ExtendibilityPaper.TameMacroRoundGeometry.exists_round_geometry

#print axioms ExtendibilityPaper.TameMacroCircuit.exists_source_of_mem_transfer_cone_cut
#print axioms ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_preserves_core_operator_ancilla

#print axioms ExtendibilityPaper.TameMacroWitness.exists_original_witness_channel_with_core
#print axioms ExtendibilityPaper.TameMacroWitnessReadout.exists_uniform_channel

#print axioms ExtendibilityPaper.TameMacroWitness.exists_original_witness_channel_full
#print axioms ExtendibilityPaper.BallData.restrictRadius_extendible
#print axioms ExtendibilityPaper.ImmersedConstraints.isConsistentOn_restrictRadius_iff
#print axioms ExtendibilityPaper.RoundBallWitnessTransfer.witnessSet_nonempty_next
#print axioms ExtendibilityPaper.RoundBallPhysical.inner_restriction_eq
#print axioms ExtendibilityPaper.RoundBallExistence.witnessSet_nonempty
#print axioms ExtendibilityPaper.RoundBallGlobal.exists_unique_consistent
#print axioms ExtendibilityPaper.global_state_from_extendible_data_scales

#print axioms ExtendibilityPaper.TameProtectedTransport.bufferedProtectedTransport_forward

#print axioms ExtendibilityPaper.TameProtectedTransport.hasQuantumHomotopyTransport_buffered

#print axioms ExtendibilityPaper.TameProtectedTransport.protectedTransport_forward

#print axioms ExtendibilityPaper.TameProtectedTransport.hasQuantumHomotopyTransport
