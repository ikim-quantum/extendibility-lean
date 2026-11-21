import ExtendibilityPaper.Quantum.CommonOriginalFixedCollar
import ExtendibilityPaper.Quantum.SelectedSubsourceRecoveryAgreement
import ExtendibilityPaper.Quantum.SmoothDiskGoodTripleCollar
import ExtendibilityPaper.Quantum.SmoothDiskGoodTripleReadoutGeometry
import ExtendibilityPaper.Quantum.SmoothDiskGoodTripleRecovery
import ExtendibilityPaper.Quantum.SmoothDiskGoodTripleSelected
import ExtendibilityPaper.Quantum.SmoothDiskOriginalSourceCopyGeometry
import ExtendibilityPaper.Quantum.SourceFiniteRecoveryChannel
import ExtendibilityPaper.Quantum.SourceGoodTripleAnnulusRecovery
import ExtendibilityPaper.Quantum.SourceGoodTripleReadout
import ExtendibilityPaper.Quantum.SourceGoodTripleRecovery
import ExtendibilityPaper.Quantum.SourceReadoutRecoveryAgreement
import ExtendibilityPaper.Transport.AtlasPredicate
import ExtendibilityPaper.Transport.AtlasSection
import ExtendibilityPaper.Quantum.TameSelectedEmbeddedReferencePath
import ExtendibilityPaper.Quantum.TameSelectedReadoutReferencePropagation
import ExtendibilityPaper.Quantum.TameSelectedTransportReadoutReference
import ExtendibilityPaper.Quantum.ImmersedSourceImageCoordinates
import ExtendibilityPaper.Quantum.TameReparametrizationRecovery
import ExtendibilityPaper.Quantum.FixedCollarRecovery
import ExtendibilityPaper.Quantum.TameSelectedEmbeddedReference
import ExtendibilityPaper.Quantum.SmoothDiskCompletedSource
import ExtendibilityPaper.Quantum.SmoothDiskCompletedSourceCopies
import ExtendibilityPaper.Quantum.SmoothDiskSourceCopyGeometry
import ExtendibilityPaper.Quantum.RoundSourceGoodTripleDomain
import ExtendibilityPaper.Quantum.GeometricSourceMonotonicity
import ExtendibilityPaper.Quantum.RoundSourceGoodTripleOfEmbeddings
import ExtendibilityPaper.Quantum.SmoothedDiskCopyWindow
import ExtendibilityPaper.Quantum.MicroRecipeWindow
import ExtendibilityPaper.Quantum.SourceSubannulusCopyGeometry
import ExtendibilityPaper.Quantum.RoundSourceGoodTripleGlobalRecovery
import ExtendibilityPaper.Quantum.RoundSourceGoodTripleFiniteRecovery
import ExtendibilityPaper.Quantum.RoundSourceGoodTripleRecovery
import ExtendibilityPaper.Quantum.RoundSourceGoodTripleGeometry
import ExtendibilityPaper.Quantum.SourceOriginalSubsourceReadout
import ExtendibilityPaper.Quantum.SourceFiniteRecovery
import ExtendibilityPaper.Quantum.SourceReadoutRecovery
import ExtendibilityPaper.Quantum.SourceOccurrenceReadout
import ExtendibilityPaper.Quantum.RoundGoodTripleFiniteRecovery
import ExtendibilityPaper.Quantum.RoundGoodTripleGuard
import ExtendibilityPaper.Quantum.SmoothedDiskCopyGeometry
import ExtendibilityPaper.Quantum.RoundGoodTripleGlobalRecovery
import ExtendibilityPaper.Quantum.RoundGoodTripleRecovery
import ExtendibilityPaper.Quantum.RoundGoodTripleGeometry
import ExtendibilityPaper.Quantum.DoubledOriginalSubsourceReadout
import ExtendibilityPaper.Quantum.FiniteEmbeddedSourceNaturality
import ExtendibilityPaper.Quantum.RoundAnnulusSubsourceReference
import ExtendibilityPaper.Quantum.FiniteAnnulusSubsourceReference
import ExtendibilityPaper.Quantum.ImmersedSourceComposition
import ExtendibilityPaper.Quantum.SelectedOriginalSubsource
import ExtendibilityPaper.Quantum.CommonPhysicalFixedCollar
import ExtendibilityPaper.Quantum.ImmersedFullSourceEquivalence
import ExtendibilityPaper.Quantum.PhysicalFixedCollarHostReference
import ExtendibilityPaper.Quantum.RoundFiniteAnnulusReference
import ExtendibilityPaper.Quantum.DoubledFiniteReferenceWindowRecovery
import ExtendibilityPaper.Quantum.DoubledSelectedSubsourceReadout
import ExtendibilityPaper.Quantum.FiniteAnnulusReferenceWindow
import ExtendibilityPaper.Quantum.FiniteAnnulusWindowAgreement
import ExtendibilityPaper.Quantum.FiniteSelectedReferenceWindow
import ExtendibilityPaper.Quantum.FiniteEmbeddedReferenceWindow
import ExtendibilityPaper.Quantum.PhysicalFixedCollarSubsource
import ExtendibilityPaper.Quantum.DoubledSubsourceReadout
import ExtendibilityPaper.Quantum.FiniteAnnulusStateExistence
import ExtendibilityPaper.Quantum.FiniteAnnulusAgreement
import ExtendibilityPaper.Quantum.PhysicalFixedCollarUniqueness
import ExtendibilityPaper.Quantum.PhysicalFixedCollarReference
import ExtendibilityPaper.Quantum.PhysicalFixedCollar
import ExtendibilityPaper.Quantum.DoubledFiniteSourceRecovery
import ExtendibilityPaper.Quantum.ImmersedAdmittedCircuitImage
import ExtendibilityPaper.Quantum.FiniteConfigurationPureReference
import ExtendibilityPaper.Quantum.FiniteSelectedReference
import ExtendibilityPaper.Quantum.FinitePureSourceRecovery
import ExtendibilityPaper.Quantum.FiniteConfigurationCoordinates
import ExtendibilityPaper.Quantum.DoubledReadoutRecovery
import ExtendibilityPaper.Quantum.ImmersedStateRecovery
import ExtendibilityPaper.Quantum.FixedAnnulusUniqueness
import ExtendibilityPaper.Quantum.FixedAnnulusRelativeUniqueness
import ExtendibilityPaper.Quantum.ImmersedSourcePullback
import ExtendibilityPaper.Quantum.SelectedSubsourceReadout
import ExtendibilityPaper.Quantum.FixedAnnulusBufferedUniqueness
import ExtendibilityPaper.Quantum.SelectedSubsourceAgreement
import ExtendibilityPaper.Quantum.DoubledOccurrenceReadout
import ExtendibilityPaper.Quantum.SmoothDiskOccurrenceReadout
import ExtendibilityPaper.Quantum.FiniteSourceWitness
import ExtendibilityPaper.Quantum.PureReferenceRecovery
import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness

/-!
# Audit of the released annulus-recovery ingredients

This aggregate checks 588 declarations from 86 released modules. Every named
result must exist and depend transitively only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.

The quantum purification and doubled-extension criteria are proved directly.
The source readouts use literal finite occurrences: shared factors coincide,
while distinct physical copies retain separate tensor factors. The supplied
finite-state construction gives actual positive consistent witnesses, including
arbitrary external ancillas. The explicit BCDE coordinate and purification
bridges yield recovery for the unchanged finite reference when the actual
doubled-state readout equalities hold. Fixed-collar coordinates retain physical
site labels across the supplied embedded collars, and their finite-reference
readouts are proved equal to literal physical partial traces. Equality on the
physical collar determines the annulus state through the derived uniqueness
theorem, with the finite density supplying its own positive witness. The
reference may live in a smaller window inside the local-data domain: its
purification is never extended to that larger domain. Backward transport
constructs a positive annular state and its selected witness from the finite
terminal reference. Actual source inclusions identify the fixed-collar and
doubled-copy readouts by their literal tensor coordinates. Joint physical collar
equality is equivalent to the reference equation on the same host occurrences.
Surjective source inclusions preserve full states and literal subsource readouts.
For the stated round terminal geometry, the finite marginal supplies a positive
relative state whose uniqueness follows from the actual reconstruction circuit.
Common actual host collars transfer full joint references between subsources.
The constructed immersed state therefore has the embedded annulus reference;
original-source inclusions and finite-reference naturality turn this agreement
into the literal doubled-copy marginals, without embedding unused completions.

The end-to-end round good-triple theorem constructs the purification, immersed
and doubled states, and both required readout equations internally. Its conclusion
is recovery for the exact original configuration reference under the raw finite
microscopic axiom, also for a global state under its microscopic extendibility. The smoothed disk construction
supplies the literal finite copy geometry. A supplied triple of relative paths
determines a common full-completion guard before microscopic and quantum data,
with exactly the common main-scale ceiling. Finite window discretization equals
the entire ambient configuration when the whole support is contained in it.

The direct-host recovery version needs no identification with a native double.
It constructs the copy coordinates from actual embedded subannuli, their physical
coverage, shared G occurrences and distinct C occurrences. These source-level
facts yield the full geometry interface without quantum compatibility premises.
Enlarging the admitted data domain preserves all source points, maps, and copy
occurrences while lifting the same paths with their full buffer proofs.
The remaining input
is geometric good-triple data, including actual buffered paths and source maps.
This audit does not establish existence of that geometry package for every
manuscript good triple, and therefore does not claim the full geometric T9 result.
-/

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.CommonOriginalFixedCollar.physicalRegion_subset,
      ``ExtendibilityPaper.CommonOriginalFixedCollar.transfer_readout,
      ``ExtendibilityPaper.SelectedSubsourceRecoveryAgreement.state_eq_finite_reference,
      ``ExtendibilityPaper.SelectedSubsourceRecoveryAgreement.subsource_eq_finite_reference,
      ``ExtendibilityPaper.SelectedSubsourceRecoveryAgreement.original_subsource_eq_finite_reference,
      ``ExtendibilityPaper.SmoothDiskGoodTripleCollar.upper_hostCollar,
      ``ExtendibilityPaper.SmoothDiskGoodTripleCollar.lower_hostCollar,
      ``ExtendibilityPaper.SmoothDiskGoodTripleReadoutGeometry.upperGeometry,
      ``ExtendibilityPaper.SmoothDiskGoodTripleReadoutGeometry.lowerGeometry,
      ``ExtendibilityPaper.SmoothDiskGoodTripleRecovery.support_subset_window,
      ``ExtendibilityPaper.SmoothDiskGoodTripleRecovery.supportBounded,
      ``ExtendibilityPaper.SmoothDiskGoodTripleRecovery.extendible_of_annulus_path,
      ``ExtendibilityPaper.SmoothDiskGoodTripleRecovery.exists_recovery_of_annulus_path,
      ``ExtendibilityPaper.SmoothDiskGoodTripleSelected.selectedUpper_visible,
      ``ExtendibilityPaper.SmoothDiskGoodTripleSelected.selectedLower_visible,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.completedUpper_visible,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.completedLower_visible,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.originalUpperEmbedding,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.originalLowerEmbedding,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.copyGeometry,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.copyGeometry_leftDomain,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.copyGeometry_rightDomain,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.copyGeometry_left_copy,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.copyGeometry_right_copy,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.extendible_of_window_readout_channel,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.exists_recovery_of_window_readout_channel,
      ``ExtendibilityPaper.SourceGoodTripleRecovery.extendible_of_annulus_path,
      ``ExtendibilityPaper.SourceGoodTripleRecovery.exists_recovery_of_annulus_path,
      ``ExtendibilityPaper.SourceGoodTripleRecovery.ReadoutGeometry.copyReadout_eq,
      ``ExtendibilityPaper.SourceGoodTripleRecovery.extendible_of_host_channel,
      ``ExtendibilityPaper.SourceGoodTripleRecovery.exists_recovery_of_host_channel,
      ``ExtendibilityPaper.SourceReadoutRecoveryAgreement.copyReadout_eq_finite_reference,

      ``ExtendibilityPaper.Transport.AtlasTransport.LocallyPreservesPredicate,
      ``ExtendibilityPaper.Transport.AtlasTransport.locallyPreservesReadout_of_predicate,
      ``ExtendibilityPaper.Transport.AtlasTransport.pathAction_predicate_iff,
      ``ExtendibilityPaper.Transport.AtlasTransport.pathAction_preserves_predicate,
      ``ExtendibilityPaper.Transport.AtlasTransport.imagePath_predicate_iff,
      ``ExtendibilityPaper.Transport.AtlasTransport.imagePath_preserves_predicate,

      ``ExtendibilityPaper.Transport.AtlasTransport.intervalSequence_section,
      ``ExtendibilityPaper.Transport.AtlasTransport.pathAction_section,
      ``ExtendibilityPaper.TameSelectedEmbeddedReferencePath.EmbeddedIn,
      ``ExtendibilityPaper.TameSelectedEmbeddedReferencePath.reference,
      ``ExtendibilityPaper.TameSelectedEmbeddedReferencePath.reference_mem,
      ``ExtendibilityPaper.TameSelectedEmbeddedReferencePath.path_reference,
      ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.pullback_toSource_ancilla_state,
      ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.restriction_reference_of_pullback_reference,
      ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.pullback_of_preserved_reference,
      ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.originalSubset_channel,
      ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.originalSubset_channel_ancilla_state,
      ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.known_reference_on_visible_image,
      ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.reference_of_preserved_core,
      ``ExtendibilityPaper.TameSelectedReadoutReferencePropagation.reference_of_selected_macro,
      ``ExtendibilityPaper.TameSelectedTransportReadoutReference.nativeReadout,
      ``ExtendibilityPaper.TameSelectedTransportReadoutReference.transportedEmbedding,
      ``ExtendibilityPaper.TameSelectedTransportReadoutReference.transportedEmbedding_isEmbedding,
      ``ExtendibilityPaper.TameSelectedTransportReadoutReference.transportedEmbedding_witness,
      ``ExtendibilityPaper.TameSelectedTransportReadoutReference.nativeReadout_channel_ancilla_state,
      ``ExtendibilityPaper.TameSelectedTransportReadoutReference.nativeReadout_iso_forward_ancilla_state,
      ``ExtendibilityPaper.TameSelectedTransportReadoutReference.reference_of_chart_channel,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.toRegion,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fromRegion,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fromRegion_toRegion,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.toRegion_fromRegion,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_toRegion,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_fromRegion,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexWithAncilla_toRegion_iff,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexWithAncilla_fromRegion_iff,
      ``ExtendibilityPaper.TameReparametrization.workingEmbedding,
      ``ExtendibilityPaper.TameReparametrization.visibleToTarget,
      ``ExtendibilityPaper.TameReparametrization.visibleFromTarget,
      ``ExtendibilityPaper.TameReparametrization.toTarget,
      ``ExtendibilityPaper.TameReparametrization.fromTarget,
      ``ExtendibilityPaper.TameReparametrization.fromTarget_toTarget,
      ``ExtendibilityPaper.TameReparametrization.toTarget_fromTarget,
      ``ExtendibilityPaper.TameReparametrization.stateSetWithAncilla_toTarget_iff,
      ``ExtendibilityPaper.TameReparametrization.stateSetWithAncilla_fromTarget_iff,
      ``ExtendibilityPaper.TameReparametrization.subsetToTarget,
      ``ExtendibilityPaper.TameReparametrization.subsetFromTarget,
      ``ExtendibilityPaper.TameReparametrization.subsetFromTarget_subsetToTarget,
      ``ExtendibilityPaper.TameReparametrization.readout_toTarget,
      ``ExtendibilityPaper.TameReparametrization.readout_fromTarget,
      ``ExtendibilityPaper.TameReparametrization.exists_recovery,
      ``ExtendibilityPaper.TameReparametrization.exists_reference_recovery,
      ``ExtendibilityPaper.TameRelativeStateFamily.HasFixedCollarRecovery,
      ``ExtendibilityPaper.TameRelativeStateFamily.HasFixedCollarRecovery.readout_injOn,
      ``ExtendibilityPaper.TameRelativeStateFamily.HasFixedCollarRecovery.relative_subsingleton,

      ``ExtendibilityPaper.TameSelectedEmbeddedReference.coreReference,
      ``ExtendibilityPaper.TameSelectedEmbeddedReference.coreCoordinates_reference,
      ``ExtendibilityPaper.TameSelectedEmbeddedReference.coreCoordinates_reference_ancilla_state,
      ``ExtendibilityPaper.TameSelectedEmbeddedReference.common_core_reference,
      ``ExtendibilityPaper.TameSelectedEmbeddedReference.reference,
      ``ExtendibilityPaper.TameSelectedEmbeddedReference.originalSubsetReadout_reference,
      ``ExtendibilityPaper.TameSelectedEmbeddedReference.coreReadout_reference,
      ``ExtendibilityPaper.TameSelectedEmbeddedReference.coreReadout_reference_ancilla_state,
      ``ExtendibilityPaper.TameSelectedEmbeddedReference.reference_mem,
      ``ExtendibilityPaper.TameSelectedEmbeddedReference.fixedCore_injOn,
      ``ExtendibilityPaper.TameSelectedEmbeddedReference.fixedCore_image_subset,
      ``ExtendibilityPaper.TameSelectedEmbeddedReference.channel_reference,

      ``ExtendibilityPaper.SmoothDiskCompletedSource.completedUpperSourceEmbedding,
      ``ExtendibilityPaper.SmoothDiskCompletedSource.completedUpperSourceEmbedding_isClosedEmbedding,
      ``ExtendibilityPaper.SmoothDiskCompletedSource.completedLowerSourceEmbedding,
      ``ExtendibilityPaper.SmoothDiskCompletedSource.completedLowerSourceEmbedding_isClosedEmbedding,
      ``ExtendibilityPaper.SmoothDiskCompletedSourceCopies.completed_sources_eq_on_G,
      ``ExtendibilityPaper.SmoothDiskCompletedSourceCopies.completed_sources_ne_on_C,
      ``ExtendibilityPaper.SmoothDiskSourceCopyGeometry.copyGeometry,

      ``ExtendibilityPaper.ImmersedStateRecovery.completedChannel_pure,
      ``ExtendibilityPaper.ImmersedStateRecovery.exists_partialIsometry_of_gram_eq,
      ``ExtendibilityPaper.ImmersedStateRecovery.exists_channel_between_purifications,
      ``ExtendibilityPaper.ImmersedStateRecovery.exists_channel_of_pure_extension,
      ``ExtendibilityPaper.ImmersedStateRecovery.recovery_iff_compatible_extension,
      ``ExtendibilityPaper.ImmersedStateRecovery.doubledABC_apply,
      ``ExtendibilityPaper.ImmersedStateRecovery.doubledACD_apply,
      ``ExtendibilityPaper.ImmersedStateRecovery.originalACD_apply,
      ``ExtendibilityPaper.ImmersedStateRecovery.recovery_iff_doubled,
      ``ExtendibilityPaper.ImmersedStateRecovery.locallyExtendible_iff_doubled,
      ``ExtendibilityPaper.FixedAnnulusUniqueness.exists_recovery_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusUniqueness.readout_injOn_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusUniqueness.fixed_fiber_subsingleton_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusUniqueness.fixed_fiber_eq_singleton_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.fixedToCompleted_readout,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.exists_original_recovery_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.fixed_readout_injOn_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.relative_fiber_subsingleton_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.relative_fiber_subsingleton_along_path,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.existsUnique_relative_state_along_path,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.smooth_fiber_subsingleton_along_path,
      ``ExtendibilityPaper.FixedAnnulusRelativeUniqueness.smooth_fiber_eq_singleton_along_path,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_pullback,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_restriction,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_pullback_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_restriction_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.traceLeft_pullback,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_isConsistent,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_mem_witnessStatesWithAncilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_mem_informationConvexOn,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_mem_informationConvexWithAncilla,
      ``ExtendibilityPaper.SelectedSubsourceReadout.channel,
      ``ExtendibilityPaper.SelectedSubsourceReadout.channel_restrict,
      ``ExtendibilityPaper.SelectedSubsourceReadout.channel_restrict_ancilla,
      ``ExtendibilityPaper.SelectedSubsourceReadout.witnessReadout_pullback,
      ``ExtendibilityPaper.SelectedSubsourceReadout.witnessReadout_pullback_ancilla,
      ``ExtendibilityPaper.SelectedSubsourceReadout.channel_mem_stateSetWithAncilla,
      ``ExtendibilityPaper.SelectedSubsourceReadout.channel_mem_of_informationConvexWithAncilla,
      ``ExtendibilityPaper.FixedAnnulusBufferedUniqueness.exists_recovery_along_path,
      ``ExtendibilityPaper.FixedAnnulusBufferedUniqueness.fixed_readout_injOn_along_path,
      ``ExtendibilityPaper.FixedAnnulusBufferedUniqueness.relative_fiber_subsingleton_along_path,
      ``ExtendibilityPaper.FixedAnnulusBufferedUniqueness.existsUnique_relative_state_along_path,
      ``ExtendibilityPaper.SelectedSubsourceAgreement.channel_eq_of_same_fixed_readout,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.source,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.leftEmbedding,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.rightEmbedding,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copyOccurrenceEquiv,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copyBasisEquiv,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copyReadout,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copySites_regionSites,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copySites_union,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copySites_disjoint,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copyReadout_restrict,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.copyReadout_restrict_ancilla,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.leftSites_eq_rightSites,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.disjoint_copySites,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.leftOccurrence_eq_rightOccurrence_iff,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.leftRegionReadout,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.rightRegionReadout,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.leftRegionReadout_restrict,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.rightRegionReadout_restrict,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.leftRegionReadout_restrict_ancilla,
      ``ExtendibilityPaper.DoubledOccurrenceReadout.rightRegionReadout_restrict_ancilla,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.shared_isOpen,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.source,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.leftEmbedding,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.rightEmbedding,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.leftReadout,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.rightReadout,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.leftReadout_restrict_ancilla,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.rightReadout_restrict_ancilla,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.exists_distinct_C_occurrences,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.exists_shared_surrounding_occurrence,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.disjoint_C_sites,
      ``ExtendibilityPaper.SmoothDiskOccurrenceReadout.surrounding_sites_eq,
      ``ExtendibilityPaper.FiniteSourceWitness.occurrenceEquiv,
      ``ExtendibilityPaper.FiniteSourceWitness.toPhysical_fromPhysical,
      ``ExtendibilityPaper.FiniteSourceWitness.branch_readout,
      ``ExtendibilityPaper.FiniteSourceWitness.fromPhysical_isConsistent,
      ``ExtendibilityPaper.FiniteSourceWitness.fromPhysical_mem_witnessStatesWithAncilla,
      ``ExtendibilityPaper.FiniteSourceWitness.isEmbedding_physicalEmbedding,
      ``ExtendibilityPaper.FiniteSourceWitness.toSubsource_isConsistent,
      ``ExtendibilityPaper.FiniteSourceWitness.toSubsource_mem_witnessStatesWithAncilla,
      ``ExtendibilityPaper.FiniteSourceWitness.restriction_toSubsource_ancilla,
      ``ExtendibilityPaper.FiniteSourceWitness.toSubsource_mem_informationConvexWithAncilla,
      ``ExtendibilityPaper.FiniteSourceWitness.toSubsource_mem_informationConvexOn,
      ``ExtendibilityPaper.PureReferenceRecovery.exists_left_channel_between_purifications,
      ``ExtendibilityPaper.PureReferenceRecovery.ancilla_amplifyLeft,
      ``ExtendibilityPaper.PureReferenceRecovery.recoveryFor_iff_on_pure_extension,
      ``ExtendibilityPaper.PureReferenceRecovery.locallyRecoverable_iff_on_pure_extension,
      ``ExtendibilityPaper.PureReferenceRecovery.locallyExtendible_iff_doubled_of_purification,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.occurrenceEquiv,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toPhysical_fromPhysical,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.branch_readout,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.nested_readout,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toPhysical_toSource_operator,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.restriction_toSource_operator,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.restriction_toSource_ancilla,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toSource_isConsistent,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toSource_mem_witnessStatesWithAncilla,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toSource_mem_informationConvexWithAncilla,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toSource_mem_informationConvexOn,
      ``ExtendibilityPaper.DoubledReadoutRecovery.split_readout,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Factors.leftReadout_eq,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Factors.rightReadout_eq,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Factors.extract,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Factors.extract_left,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Factors.extract_right,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Factors.exists_recovery,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.copyCoordinates_eq,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.disjoint_copies_of_labels,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.disjoint_copies_of_disjoint_C,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.factors,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.leftReadout_eq,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.rightReadout_eq,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.disjoint_C_sites,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.extract,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.extract_left,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.extract_right,
      ``ExtendibilityPaper.DoubledReadoutRecovery.Actual.Regions.locallyExtendible_of_readouts,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.supportCoordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.inputCoordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.outputCoordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.inputReadout_coordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.outputReadout_coordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.inputReadout_coordinates_ancilla,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.outputReadout_coordinates_ancilla,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.extendible_iff_coordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.cdCoordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.cd_subset,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.cdReadout,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.cdReadout_coordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.originalACD_coordinates,
      ``ExtendibilityPaper.FiniteSystem.regroup_physical_marginal,
      ``ExtendibilityPaper.FiniteSystem.regroup_is_purification,
      ``ExtendibilityPaper.FiniteSystem.recoveryFor_iff_on_regrouped_pure_source,
      ``ExtendibilityPaper.FiniteSystem.locallyRecoverable_iff_on_regrouped_pure_source,
      ``ExtendibilityPaper.FiniteSelectedReference.witnessChannel_mem,
      ``ExtendibilityPaper.FiniteSelectedReference.witnessChannel_mem_withAncilla,
      ``ExtendibilityPaper.FiniteSelectedReference.channel_mem_stateSet,
      ``ExtendibilityPaper.FiniteSelectedReference.channel_mem_stateSetWithAncilla,
      ``ExtendibilityPaper.FiniteSelectedReference.originalSubsetReadout_channel,
      ``ExtendibilityPaper.FiniteSelectedReference.originalSubsetReadout_channel_ancilla,
      ``ExtendibilityPaper.FiniteSelectedReference.readout_channel,
      ``ExtendibilityPaper.FiniteSelectedReference.readout_channel_ancilla,
      ``ExtendibilityPaper.FiniteSelectedReference.channel_mem_relativeStateSet,
      ``ExtendibilityPaper.FiniteSelectedReference.channel_mem_relativeStateSetWithAncilla,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.pureReferenceCoordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.pureReference_eq_reindex,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.pureReference_isPure,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.pureReference_marginal,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.extendible_iff_doubled_on_finite_purification,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.mapSection_patch_inter_preimage,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.mapSection_sourceGate,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.mapAdmittedRecipe,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.mapAdmittedRecipe_sourceGate,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.recipe_admitted_of_host_buffer,
      ``ExtendibilityPaper.ImmersedConstraints.HasAdmittedRecipeProvenance.image_of_gate_provenance,
      ``ExtendibilityPaper.ImmersedConstraints.HasAdmittedRecipeProvenance.image,
      ``ExtendibilityPaper.ImmersedConstraints.HasAdmittedRecipeProvenance.image_of_host_buffer,
      ``ExtendibilityPaper.ImmersedConstraints.HasAdmittedRecipeProvenance.image_transforms,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.regroup_joint_restriction,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.originalLeftCoordinates,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.originalRightCoordinates,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.pureReference_left,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.pureReference_right,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.regions,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.leftReadout,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.rightReadout,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.leftJointReadout_eq,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.rightJointReadout_eq,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.extendible_of_readouts,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.exists_recovery_of_readouts,
      ``ExtendibilityPaper.PhysicalFixedCollar.physicalRegion_bounded,
      ``ExtendibilityPaper.PhysicalFixedCollar.physical_injOn,
      ``ExtendibilityPaper.PhysicalFixedCollar.image_collar,
      ``ExtendibilityPaper.PhysicalFixedCollar.basisEquiv,
      ``ExtendibilityPaper.PhysicalFixedCollar.fromPhysical_toPhysical,
      ``ExtendibilityPaper.PhysicalFixedCollar.toPhysical_fromPhysical,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.image_completed_collar,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.physicalRegion_subset,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.toPhysical_coordinates_fromTarget,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.toPhysical_collarChannel,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.toPhysical_collarChannel_ancilla,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.toPhysical_collarChannel_ancilla_state,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.collarChannel_ancilla_state,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.toPhysical_readout_reference_ancilla_state,
      ``ExtendibilityPaper.PhysicalFixedCollarUniqueness.readout_eq_iff,
      ``ExtendibilityPaper.PhysicalFixedCollarUniqueness.exists_recovery_along_path,
      ``ExtendibilityPaper.PhysicalFixedCollarUniqueness.readout_injOn_along_path,
      ``ExtendibilityPaper.FiniteAnnulusAgreement.state_eq_finite_reference,
      ``ExtendibilityPaper.FiniteAnnulusAgreement.subsource_eq_finite_reference,
      ``ExtendibilityPaper.FiniteAnnulusStateExistence.channel,
      ``ExtendibilityPaper.FiniteAnnulusStateExistence.channel_mem_relativeStateSetWithAncilla,
      ``ExtendibilityPaper.FiniteAnnulusStateExistence.channel_mem_stateSetWithAncilla,
      ``ExtendibilityPaper.FiniteAnnulusStateExistence.channel_fixed_readout,
      ``ExtendibilityPaper.FiniteAnnulusStateExistence.relativeStateSetWithAncilla_nonempty,
      ``ExtendibilityPaper.FiniteAnnulusStateExistence.exists_selected_witness,
      ``ExtendibilityPaper.FiniteAnnulusStateExistence.canonical_relativeStateSetWithAncilla_nonempty,
      ``ExtendibilityPaper.DoubledSubsourceReadout.pullFull,
      ``ExtendibilityPaper.DoubledSubsourceReadout.pullback_readout,
      ``ExtendibilityPaper.DoubledSubsourceReadout.pullback_readout_ancilla,
      ``ExtendibilityPaper.DoubledSubsourceReadout.copySites_subset_image,
      ``ExtendibilityPaper.DoubledSubsourceReadout.selected_mem_iff,
      ``ExtendibilityPaper.DoubledSubsourceReadout.selectedBasisEquiv_eq,
      ``ExtendibilityPaper.DoubledSubsourceReadout.copyReadout_pullFull,
      ``ExtendibilityPaper.DoubledSubsourceReadout.copyReadout_pullFull_ancilla,
      ``ExtendibilityPaper.DoubledSubsourceReadout.copyReadout_pullFull_state,
      ``ExtendibilityPaper.DoubledSubsourceReadout.readout_eq_of_pullFull_eq,
      ``ExtendibilityPaper.DoubledSubsourceReadout.fromFinitePhysical,
      ``ExtendibilityPaper.DoubledSubsourceReadout.physicalReadout_fromFinite,
      ``ExtendibilityPaper.DoubledSubsourceReadout.readout_eq_of_pullFull_eq_fromFinite,
      ``ExtendibilityPaper.DoubledSubsourceReadout.readout_eq_of_pullback_eq_fromFinite,
      ``ExtendibilityPaper.DoubledSubsourceReadout.fromFinitePhysical_eq_toSource,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.original_collar_injOn,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.hostCollar_injOn,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.image_hostCollar,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.hostOccurrenceEquiv,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.coordinates_eq,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.coordinates_operator,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.readout_channel,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.readout_channel_ancilla,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.readout_channel_ancilla_state,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.injOn_of_image_eq,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.image_of_image_eq,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.readout_channel_of_image_eq,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.readout_channel_of_image_eq_ancilla_state,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_restrict_operator,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_restrict,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_restrict_ancilla,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_isConsistent,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_mem_witnessStatesWithAncilla,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_mem_informationConvexWithAncilla,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_mem_informationConvexOn,
      ``ExtendibilityPaper.FiniteSelectedReferenceWindow.witnessChannel_mem_withAncilla,
      ``ExtendibilityPaper.FiniteSelectedReferenceWindow.channel_mem_stateSetWithAncilla,
      ``ExtendibilityPaper.FiniteSelectedReferenceWindow.channel_mem_relativeStateSetWithAncilla,
      ``ExtendibilityPaper.FiniteAnnulusWindowAgreement.state_eq_finite_reference,
      ``ExtendibilityPaper.FiniteAnnulusWindowAgreement.subsource_eq_finite_reference,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.channel,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.channel_mem_relativeStateSetWithAncilla,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.channel_mem_stateSetWithAncilla,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.channel_fixed_readout,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.channel_physical_fixed_readout,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.relativeStateSetWithAncilla_nonempty,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.exists_selected_witness,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.canonical_relativeStateSetWithAncilla_nonempty,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.fromOriginal_channel,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.fromOriginal_channel_ancilla,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.fromOriginal_finiteChannel,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.fromOriginal_finiteChannel_ancilla,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.pullback_eq_toSource_of_original_eq,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.labels_subset_finite,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.copyReadout_eq_of_original_eq,
      ``ExtendibilityPaper.DoubledFiniteReferenceWindowRecovery.reference_restriction,
      ``ExtendibilityPaper.DoubledFiniteReferenceWindowRecovery.extendible_of_readouts,
      ``ExtendibilityPaper.DoubledFiniteReferenceWindowRecovery.exists_recovery_of_readouts,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.terminal_selected_injOn,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.terminal_selected_image_subset_window,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.channel,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.channel_mem_relativeStateSetWithAncilla,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.relativeStateSetWithAncilla_nonempty,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.existsUnique_relativeState,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.canonical_existsUnique_relativeState,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostBasisEquivOn,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostCoordinatesOn_eq_reindex,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.inverseHostCoordinates,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.inverseHostCoordinates_hostCoordinatesOn,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostCoordinatesOn_inverseHostCoordinates,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostCoordinatesOn_ancilla_bijective,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.image_subset,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostCoordinatesOn_toSource,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostCoordinatesOn_toSource_ancilla,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostCoordinatesOn_toSource_ancilla_state,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.inverseHostCoordinates_restriction_ancilla_state,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.readout_eq_iff_host_restriction,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullBasisEquiv,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullFromTarget_fullToTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullToTarget_fullFromTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.readout_fullToTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_readout_fullToTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_readout_fullToTarget_ancilla,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.physicalRegion_eq,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.physicalRegion_subset,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.readout_eq_iff,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.transfer_readout,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.identityEmbedding,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.identity_pullback_operator,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.identity_channel_fromOriginal_ancilla_state,
      ``ExtendibilityPaper.SelectedOriginalSubsource.original_originalMap,
      ``ExtendibilityPaper.SelectedOriginalSubsource.embedding,
      ``ExtendibilityPaper.SelectedOriginalSubsource.original_image_range,
      ``ExtendibilityPaper.SelectedOriginalSubsource.imageCoordinates_compatible,
      ``ExtendibilityPaper.SelectedOriginalSubsource.channel,
      ``ExtendibilityPaper.SelectedOriginalSubsource.selected_channel_fromOriginal,
      ``ExtendibilityPaper.SelectedOriginalSubsource.selected_channel_fromOriginal_ancilla,
      ``ExtendibilityPaper.SelectedOriginalSubsource.selected_channel_fromOriginal_ancilla_state,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.comp,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.comp_occurrenceMap,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_comp,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_comp_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_comp_ancilla_state,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullReadout,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_readout,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_readout_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullReadout_comp_fullToTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullReadout_comp_fullToTarget_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullReadout_comp_fullToTarget_ancilla_state,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_comp_readout_fullToTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_comp_readout_fullToTarget_ancilla_state,
      ``ExtendibilityPaper.FiniteAnnulusSubsourceReference.hostChannel,
      ``ExtendibilityPaper.FiniteAnnulusSubsourceReference.hostChannel_mem,
      ``ExtendibilityPaper.FiniteAnnulusSubsourceReference.subsource_eq_finite_reference,
      ``ExtendibilityPaper.FiniteAnnulusSubsourceReference.original_subsource_eq_finite_reference,
      ``ExtendibilityPaper.RoundAnnulusSubsourceReference.hostChannel,
      ``ExtendibilityPaper.RoundAnnulusSubsourceReference.subsource_eq_finite_reference,
      ``ExtendibilityPaper.RoundAnnulusSubsourceReference.original_subsource_eq_finite_reference,
      ``ExtendibilityPaper.FiniteEmbeddedSourceNaturality.physical_image,
      ``ExtendibilityPaper.FiniteEmbeddedSourceNaturality.source_injOn,
      ``ExtendibilityPaper.FiniteEmbeddedSourceNaturality.source_image_subset,
      ``ExtendibilityPaper.FiniteEmbeddedSourceNaturality.fromTarget_toSource,
      ``ExtendibilityPaper.FiniteEmbeddedSourceNaturality.fromTarget_toSource_ancilla,
      ``ExtendibilityPaper.FiniteEmbeddedSourceNaturality.fromTarget_toSource_ancilla_state,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.fullCoordinates,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.fullReadout_original_channel,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.fullReadout_original_channel_ancilla,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.original_injOn,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.original_image_subset,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.originalReadout_finiteChannel,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.originalReadout_finiteChannel_ancilla,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.pushChannel,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.composite_readout_push,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.composite_readout_push_ancilla,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.labels_subset_window,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.copyReadout_push_eq_of_original_eq,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.windowSites,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.originalEmbedding,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.original_physical_injective,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.original_image_subset_window,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Data.host_bijective,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Data.left_labels_subset,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Data.right_labels_subset,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Data.leftComposite,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Data.rightComposite,
      ``ExtendibilityPaper.RoundGoodTripleRecovery.channel,
      ``ExtendibilityPaper.RoundGoodTripleRecovery.leftReadout_channel,
      ``ExtendibilityPaper.RoundGoodTripleRecovery.rightReadout_channel,
      ``ExtendibilityPaper.RoundGoodTripleRecovery.extendible,
      ``ExtendibilityPaper.RoundGoodTripleRecovery.exists_recovery,
      ``ExtendibilityPaper.RoundGoodTripleGlobalRecovery.extendible,
      ``ExtendibilityPaper.RoundGoodTripleGlobalRecovery.exists_recovery,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.configuration,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.support_subset,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.mem_support_iff,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.mem_exterior,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.left_labels,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.right_labels,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.exterior_shared,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.C_not_shared,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.shared_isOpen,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.source,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.shared_exterior_sites,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.disjoint_C_sites,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.copyGeometry,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.family,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.continuous_family,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.guard,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.scale_bound,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.window_subset,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.point_buffer,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.terminal_buffer,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.bufferedPoint,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.bufferedPath,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.bufferedPoint_val,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.bufferedPath_val,
      ``ExtendibilityPaper.RoundGoodTripleFiniteRecovery.extendible,
      ``ExtendibilityPaper.RoundGoodTripleFiniteRecovery.exists_recovery,
      ``ExtendibilityPaper.SmoothedDiskCopyGeometry.configuration_eq_ambient,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.ReferenceExtendible,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.GlobalReferenceExtendible,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.referenceExtendible_global_iff,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.referenceExtendible_congr,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.toFinite_regionSites_eq_ambientConfiguration,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.toFinite_regionSites_window_independent,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.map_physicalPreimage,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.copyMap_physical,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.copyMap_eq_of_physical,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.range_copyMap,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.mem_copySites_iff,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.copySites_eq_of_agreement,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.copySites_disjoint_of_separation,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.ofEmbeddings,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.ofEmbeddings_left_copy,
      ``ExtendibilityPaper.SourceSubannulusCopyGeometry.ofEmbeddings_right_copy,
      ``ExtendibilityPaper.RoundSourceGoodTripleGlobalRecovery.extendible,
      ``ExtendibilityPaper.RoundSourceGoodTripleGlobalRecovery.exists_recovery,
      ``ExtendibilityPaper.RoundSourceGoodTripleFiniteRecovery.extendible,
      ``ExtendibilityPaper.RoundSourceGoodTripleFiniteRecovery.exists_recovery,
      ``ExtendibilityPaper.RoundSourceGoodTripleRecovery.channel,
      ``ExtendibilityPaper.RoundSourceGoodTripleRecovery.leftReadout_channel,
      ``ExtendibilityPaper.RoundSourceGoodTripleRecovery.rightReadout_channel,
      ``ExtendibilityPaper.RoundSourceGoodTripleRecovery.extendible,
      ``ExtendibilityPaper.RoundSourceGoodTripleRecovery.exists_recovery,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.left_labels_subset,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.right_labels_subset,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.pullFull,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.pullback_readout,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.pullback_readout_ancilla,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.copySites_subset_image,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.selected_mem_iff,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.selectedBasisEquiv_eq,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.copyReadout_pullFull,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.copyReadout_pullFull_ancilla,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.copyReadout_pullFull_state,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.readout_eq_of_pullFull_eq,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.fromFinitePhysical,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.physicalReadout_fromFinite,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.readout_eq_of_pullFull_eq_fromFinite,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.readout_eq_of_pullback_eq_fromFinite,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.fromFinitePhysical_eq_toSource,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.hostChannel,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.pullFull_hostChannel,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.pullFull_hostChannel_ancilla,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.labels_subset_window,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.copyReadout_eq_of_original_eq,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.regions,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.leftJointReadout_eq,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.rightJointReadout_eq,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.extendible_of_readouts,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.exists_recovery_of_readouts,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.extendible_of_window_readouts,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.exists_recovery_of_window_readouts,
      ``ExtendibilityPaper.SourceReadoutRecovery.copyCoordinates_eq,
      ``ExtendibilityPaper.SourceReadoutRecovery.disjoint_copies_of_labels,
      ``ExtendibilityPaper.SourceReadoutRecovery.disjoint_copies_of_disjoint_C,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.factors,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.leftReadout_eq,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.rightReadout_eq,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.disjoint_C_sites,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.extract,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.extract_left,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.extract_right,
      ``ExtendibilityPaper.SourceReadoutRecovery.Regions.locallyExtendible_of_readouts,
      ``ExtendibilityPaper.SourceOccurrenceReadout.mem_copySites,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copyOccurrenceEquiv_label,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copyOccurrenceEquiv_symm_label,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copySites_mono,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copySites_union,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copySites_disjoint,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copySites_regionSites,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copyReadout_restrict,
      ``ExtendibilityPaper.SourceOccurrenceReadout.copyReadout_restrict_ancilla,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.guard_ceiling,
      ``ExtendibilityPaper.RoundGoodTripleGuard.Paths.le_guard_ceiling,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.ofEmbeddings,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.ofEmbeddings_host,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.ofEmbeddings_left,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.ofEmbeddings_right,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.Stronger.referenceExtendible,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.Stronger.extendible_globalSource,
      ``ExtendibilityPaper.Geometry.MicroRecipe.FiniteSource.IsExtendible.of_stronger_family,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource.IsExtendible.of_stronger_family,
      ``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.enlargeDomain,
      ``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.continuous_enlargeDomain,
      ``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.enlargeDomain_val,
      ``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.enlargeDomain_trans,
      ``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.enlargePath,
      ``ExtendibilityPaper.Geometry.TameRelative.BufferedRegion.enlargePath_val,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.enlarge,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.enlarge_point_val,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.enlarge_embedding,
      ``ExtendibilityPaper.RoundGoodTripleGeometry.Subannulus.enlarge_path_val,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_host_val,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_left_point_val,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_right_point_val,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_copies,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_left_embedding,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_right_embedding,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_host_path_val,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_refl,
      ``ExtendibilityPaper.RoundSourceGoodTripleGeometry.Data.enlarge_trans ] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
