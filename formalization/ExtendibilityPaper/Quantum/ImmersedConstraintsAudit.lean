import ExtendibilityPaper.Quantum.ImmersedConstraints
import ExtendibilityPaper.Quantum.ImmersedConstraintsSection
import Lean.Util.CollectAxioms

/-!
# Transitive trust check for immersed-source quantum constraints

The audit includes occurrence finiteness and selection, actual partial traces,
the physical/source branch coordinate equivalence, open embeddings constructed
from continuous sections, and the positive-witness information convex.
Every listed declaration must exist and may depend only on Lean's standard
logical axioms. No existence of a globally consistent quantum witness is
asserted by this audit or inferred from the local reference data.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``ExtendibilityPaper.AmbientSpinSystem.occurrence_ne_of_source_ne,
    ``ExtendibilityPaper.AmbientSpinSystem.finite_fiber,
    ``ExtendibilityPaper.AmbientSpinSystem.finite_occurrences,
    ``ExtendibilityPaper.ImmersedConstraints.Source.occurrenceFintype,
    ``ExtendibilityPaper.ImmersedConstraints.Source.mem_regionSites,
    ``ExtendibilityPaper.ImmersedConstraints.Source.mem_allSites,
    ``ExtendibilityPaper.ImmersedConstraints.Source.regionSites_subset_all,
    ``ExtendibilityPaper.ImmersedConstraints.Source.regionSites_mono,
    ``ExtendibilityPaper.ImmersedConstraints.Source.regionSites_univ,
    ``ExtendibilityPaper.ImmersedConstraints.Source.regionSites_empty,
    ``ExtendibilityPaper.ImmersedConstraints.Source.regionSites_union,
    ``ExtendibilityPaper.ImmersedConstraints.Source.regionSites_inter,
    ``ExtendibilityPaper.ImmersedConstraints.Source.regionSites_sdiff,
    ``ExtendibilityPaper.ImmersedConstraints.Source.fullBasisEquiv,
    ``ExtendibilityPaper.ImmersedConstraints.Source.restriction,
    ``ExtendibilityPaper.ImmersedConstraints.Source.readout,
    ``ExtendibilityPaper.ImmersedConstraints.Source.restriction_trans,
    ``ExtendibilityPaper.ImmersedConstraints.Source.restriction_readout,
    ``ExtendibilityPaper.ImmersedConstraints.isOpenEmbedding_of_continuous_section,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.ofContinuousSection,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.ofContinuousSection_section,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.ofContinuousSection_patch,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.isOpen_patch,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.map_injective_on_patch,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.occurrenceEquiv,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.occurrenceEquiv_label,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.occurrenceEquiv_symm_label,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.basisEquiv,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.toPhysical,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.fromPhysical,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.fromPhysical_toPhysical,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.toPhysical_fromPhysical,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.toPhysical_preserves_purity,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.fromPhysical_preserves_purity,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.reference,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.toPhysical_reference,
    ``ExtendibilityPaper.ImmersedConstraints.BallSection.lifts_ne_of_source_ne,
    ``ExtendibilityPaper.ImmersedConstraints.constraints,
    ``ExtendibilityPaper.ImmersedConstraints.IsConsistentOn.reference_equation,
    ``ExtendibilityPaper.ImmersedConstraints.isConsistentOn_iff_reference_equations,
    ``ExtendibilityPaper.ImmersedConstraints.IsConsistentOn.restrict,
    ``ExtendibilityPaper.ImmersedConstraints.informationConvexOn,
    ``ExtendibilityPaper.ImmersedConstraints.mem_informationConvexOn_iff,
    ``ExtendibilityPaper.ImmersedConstraints.informationConvexOn_convex,
    ``ExtendibilityPaper.ImmersedConstraints.informationConvexOn_nonempty_iff,
    ``ExtendibilityPaper.ImmersedConstraints.informationConvexOn_restrict_visible,
    ``ExtendibilityPaper.ImmersedConstraints.informationConvexOn_mono_host,
    ``ExtendibilityPaper.ImmersedConstraints.reference_informationConvexOn_subsingleton,
    ``ExtendibilityPaper.ImmersedConstraints.fullConstraints,
    ``ExtendibilityPaper.ImmersedConstraints.informationConvex,
    ``ExtendibilityPaper.ImmersedConstraints.mem_informationConvex_iff,
    ``ExtendibilityPaper.ImmersedConstraints.informationConvex_convex,
    ``ExtendibilityPaper.ImmersedConstraints.informationConvex_nonempty_iff]
  for decl in declarations do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for axiomName in ← Lean.collectAxioms decl do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}"

#print axioms ExtendibilityPaper.ImmersedConstraints.Source.occurrenceFintype
#print axioms ExtendibilityPaper.ImmersedConstraints.Source.restriction_trans
#print axioms ExtendibilityPaper.ImmersedConstraints.isOpenEmbedding_of_continuous_section
#print axioms ExtendibilityPaper.ImmersedConstraints.BallSection.occurrenceEquiv
#print axioms ExtendibilityPaper.ImmersedConstraints.isConsistentOn_iff_reference_equations
#print axioms ExtendibilityPaper.ImmersedConstraints.mem_informationConvexOn_iff
#print axioms ExtendibilityPaper.ImmersedConstraints.informationConvexOn_convex
#print axioms ExtendibilityPaper.ImmersedConstraints.informationConvexOn_mono_host
#print axioms ExtendibilityPaper.ImmersedConstraints.informationConvex_nonempty_iff
