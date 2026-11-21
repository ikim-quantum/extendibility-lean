import ExtendibilityPaper.Geometry.MicroRecipeInterior
import ExtendibilityPaper.Geometry.MicroRecipeNormalGate
import ExtendibilityPaper.Geometry.MicroRecipeRescaled
import ExtendibilityPaper.Geometry.MicroRecipePoint
import ExtendibilityPaper.Geometry.MicroRecipeStability
import ExtendibilityPaper.Geometry.MicroRecipeLocal
import ExtendibilityPaper.Geometry.MicroRecipePushforward
import ExtendibilityPaper.Geometry.MicroRecipePushforwardBounds
import ExtendibilityPaper.Geometry.MicroRecipePerturbation
import ExtendibilityPaper.Geometry.MicroRecipeNearIdentity
import ExtendibilityPaper.Geometry.MicroRecipePointPushforward
import ExtendibilityPaper.Geometry.MicroRecipeReparametrize
import ExtendibilityPaper.Quantum.MicroRecipeStandard
import ExtendibilityPaper.Quantum.MicroRecipeAdmission
import ExtendibilityPaper.Geometry.NormalChartSheets
import ExtendibilityPaper.Geometry.RoundBallGraphEstimates
import ExtendibilityPaper.Geometry.RoundSphereOffsetChart
import ExtendibilityPaper.Geometry.RoundSphereChartMargins
import ExtendibilityPaper.Geometry.RoundSphereStandardRecipe
import ExtendibilityPaper.Geometry.RoundSpherePointRecipe
import ExtendibilityPaper.Geometry.RoundSphereScheduleProvenance
import Lean.Util.CollectAxioms

/-!
# Transitive trust check for concrete microscopic recipes

This audit checks the physical geometry, complete ambient site selection,
geometric admission, point-base endpoint bounds, exact family invariance under
horizontal isometries, and the actual recovery channels together. The audit
also covers explicit round-sphere charts, their quantitative margins, both
point and positive-dimensional recipes, and canonical scheduled provenance. It makes no
claim that the graph-component definition has been identified with linking
degree, or that the graph subclass exhausts all near-flat embeddings.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``ExtendibilityPaper.Geometry.MicroRecipe.isEmbedding_graphSphereMap,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.isEmbedding_physicalSphereMap,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.image_physicalSphereMap_lowerHemisphere,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.image_physicalSphereMap_upperHemisphere,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.closure_interior,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.isPathConnected_interior,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.frontier_physicalInterior,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.connectedComponentIn_compl_physicalSphere,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.configuration_support_subset_ball,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.normalizedPhysicalSheet_lipschitz,
    ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.Stronger.transforms,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.configuration_toGate_eq_graphBand,
    ``ExtendibilityPaper.Geometry.MicroRecipe.physical_graphBand_gate_transforms,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.normal_configuration_transforms,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.rescaledLens_configuration_toGate,
    ``ExtendibilityPaper.Geometry.MicroRecipe.unitBallProjection_lipschitz,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.ofDisk,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.ofDisk_eq_outside,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.ofLocalDisk,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.ofLocalDisk_configuration_toGate,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.ofLocalDisk_mem_standardGraphConfigurations,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.ofLocalDisk_mem_standardPointGraphConfigurations,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.configuration_stronger_of_height_close,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.configurationOfMap_input,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.configurationOfMap_discardedSide,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.configurationOfMap_support,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.isEmbedding_pushforwardSphereMap,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.image_pushforwardSphereMap_lowerHemisphere,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.image_pushforwardSphereMap_upperHemisphere,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.range_pushforwardSphereMap,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.isPathConnected_pushforwardInterior,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.closure_pushforwardInterior,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.frontier_pushforwardInterior,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.connectedComponentIn_compl_pushforwardSphere,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.pushforwardConfiguration_toGate_eq_graphBand,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.pushforwardConfiguration_transforms,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.images_eq_of_eqOn_closedLens,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.pushforwardConfiguration_eq_local,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.isEmbedding_localSphere_of_extension,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.closedLens_dist_to_boundary_le_two,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.image_closedLens_subset_closedBall_of_lipschitz,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.configurationOfMap_support_subset_ball_of_closedLens_bound,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.pushforwardConfiguration_support_subset_ball,
    ``ExtendibilityPaper.Geometry.MicroRecipe.smallDisplacementEquiv,
    ``ExtendibilityPaper.Geometry.MicroRecipe.smallDisplacementHomeomorph,
    ``ExtendibilityPaper.Geometry.MicroRecipe.smallDisplacementHomeomorph_apply,
    ``ExtendibilityPaper.Geometry.MicroRecipe.smallDisplacementHomeomorph_lipschitz,
    ``ExtendibilityPaper.Geometry.MicroRecipe.smallDisplacementHomeomorph_symm_lipschitz,
    ``ExtendibilityPaper.Geometry.MicroRecipe.smallDisplacementHomeomorph_inverse_bound,
    ``ExtendibilityPaper.Geometry.MicroRecipe.retracted_displacement_lipschitz,
    ``ExtendibilityPaper.Geometry.MicroRecipe.retractedPerturbationHomeomorph,
    ``ExtendibilityPaper.Geometry.MicroRecipe.retractedPerturbationHomeomorph_agrees,
    ``ExtendibilityPaper.Geometry.MicroRecipe.exists_homeomorph_of_retracted_displacement,
    ``ExtendibilityPaper.Geometry.MicroRecipe.dist_le_of_normalizedSheetDeviation,
    ``ExtendibilityPaper.Geometry.MicroRecipe.image_disk_subset_closedBall_of_normalizedSheetDeviation,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.image_closedLens_subset_of_fiber_affine,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.image_closedLens_subset_closedBall_of_nearIdentity,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.configurationOfMap_support_subset_ball_of_nearIdentity,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.normalized_lower_lipschitzOn,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.normalized_upper_lipschitzOn,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.closedLens_image_subset_closedBall,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.support_subset_ball,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.isEmbedding_sphereMap,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.configuration_C_eq_component,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.configuration_toGate_eq_graphBand,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.configuration_eq_local,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.sphereMap_eq_local,
    ``ExtendibilityPaper.Geometry.MicroRecipe.standardNearIdentityConfigurations_support_bounded,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardGraphRecipe.support_subset_ball,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardGraphRecipe.isEmbedding_sphereMap,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardGraphRecipe.normalized_lower_lipschitz,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardGraphRecipe.normalized_upper_lipschitz,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.point_endpoint_dist,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.point_configuration_support_subset_ball,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointGraphRecipe.support_subset_ball,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointGraphRecipe.isEmbedding_sphereMap,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.point_endpoint_dist_of_fiber_affine,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.point_image_closedLens_subset_closedBall,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.point_configurationOfMap_support_subset_ball,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.endpointGap_pos,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.endpointGap_eq,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.normalized_lower_lipschitz,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.normalized_upper_lipschitz,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.closedLens_image_subset_closedBall,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.support_subset_ball,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.isEmbedding_sphereMap,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.image_lowerHemisphere,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.image_upperHemisphere,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.configuration_C_eq_component,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.configuration_toGate_eq_graphBand,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.configuration_eq_local,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.sphereMap_eq_local,
    ``ExtendibilityPaper.Geometry.MicroRecipe.standardPointNearIdentityConfigurations_support_bounded,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.image_lowerSheet_reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.image_upperSheet_reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.image_interior_reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.image_closedLens_reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.configurationOfMap_reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.pushforwardConfiguration_reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.normalizedSheetDeviation_reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.configuration_reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.range_sphereMap_reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.standardNearIdentityConfigurations_eq_of_isometry,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.configuration_reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.endpointGap_reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.range_sphereMap_reparametrize,
    ``ExtendibilityPaper.Geometry.MicroRecipe.standardPointNearIdentityConfigurations_eq_of_isometry,
    ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.Stronger.channel,
    ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.Stronger.recoveryFor,
    ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.Stronger.extendible,
    ``ExtendibilityPaper.FiniteLocalAxioms.FinitePatchA1.of_stronger_family,
    ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.Stronger.toFinite,
    ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.ambientConfiguration_support,
    ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.Stronger.ambientConfiguration,
    ``ExtendibilityPaper.Geometry.MicroRecipe.StandardGraphRecipe.referenceAt_eq_finiteMarginal,
    ``ExtendibilityPaper.Geometry.MicroRecipe.isReferenceExtendible_iff_isExtendible_admitted,
    ``ExtendibilityPaper.Geometry.MicroRecipe.isReferenceExtendible_iff_isExtendible_global,
    ``ExtendibilityPaper.Geometry.MicroRecipe.IsReferenceExtendible.exists_recovery,
    ``ExtendibilityPaper.Geometry.MicroRecipe.Admission.isReferenceExtendible_iff_isExtendible_admitted,
    ``ExtendibilityPaper.Geometry.MicroRecipe.Admission.IsReferenceExtendible.exists_recovery,
    ``ExtendibilityPaper.Geometry.MicroRecipe.admission_standardGraph_iff,
    ``ExtendibilityPaper.Geometry.MicroRecipe.admission_standardGraph_family_eq,
    ``ExtendibilityPaper.Geometry.MicroRecipe.admission_pointGraph_iff,
    ``ExtendibilityPaper.Geometry.normalChart_sheet_displacement,
    ``ExtendibilityPaper.Geometry.normalChart_normalized_sheet_nearflat,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.capRoot_lower,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.capRoot_lower_thirtyNineFortieths,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.height_zero,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.height_nonpos,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.abs_height_le_norm_sq_div,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.abs_height_le_radius_div,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.abs_height_le_radius_fortieth,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.height_lipschitzOn,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.spherePoint_norm,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.spherePoint_lipschitzOn,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.spherePoint_dist_pole_le,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.normalizedNormal_norm,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.normalizedNormal_lipschitzOn,
    ``ExtendibilityPaper.Geometry.RoundBallGraph.normalizedNormal_tilt_le_one_fifth,
    ``ExtendibilityPaper.Geometry.RoundSphere.offsetMap_displacement_lipschitzOnWith_sharp,
    ``ExtendibilityPaper.Geometry.RoundSphere.offsetCoordinateHomeomorph,
    ``ExtendibilityPaper.Geometry.RoundSphere.offsetCoordinateHomeomorph_eq,
    ``ExtendibilityPaper.Geometry.RoundSphere.offsetCoordinateHomeomorph_symm_lipschitz,
    ``ExtendibilityPaper.Geometry.RoundSphere.offsetMap_injOn,
    ``ExtendibilityPaper.Geometry.RoundSphere.offsetMap_inverse_dist_le,
    ``ExtendibilityPaper.Geometry.RoundSphere.offsetMap_slab_displacement_lipschitzOnWith,
    ``ExtendibilityPaper.Geometry.RoundSphere.offsetMap_slab_inverse_dist_bound,
    ``ExtendibilityPaper.Geometry.RoundSphere.offsetCoordinateHomeomorph_slabInverseBound,
    ``ExtendibilityPaper.Geometry.RoundSphere.normalizedOffsetChart_sheet_nearflat,
    ``ExtendibilityPaper.Geometry.RoundSphere.normalizedOffsetChart_agrees,
    ``ExtendibilityPaper.Geometry.RoundSphere.standardRecipe,
    ``ExtendibilityPaper.Geometry.RoundSphere.standardRecipe_configuration_toGate,
    ``ExtendibilityPaper.Geometry.RoundSphere.pointLens_endpoint_dist,
    ``ExtendibilityPaper.Geometry.RoundSphere.pointRecipe,
    ``ExtendibilityPaper.Geometry.RoundSphere.pointRecipe_endpointGap_eq,
    ``ExtendibilityPaper.Geometry.RoundSphere.pointRecipe_configuration_eq_affine,
    ``ExtendibilityPaper.Geometry.RoundSphere.pointRecipe_configuration_toGate,
    ``ExtendibilityPaper.Geometry.RoundSphere.pointRecipe_support_subset_ball,
    ``ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe,
    ``ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe_endpointGap_eq,
    ``ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe_configuration_eq_affine,
    ``ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe_configuration_toGate,
    ``ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe_support_subset_ball,
    ``ExtendibilityPaper.Geometry.RoundSphere.physicalGate_has_canonical_configuration,
    ``ExtendibilityPaper.Geometry.RoundSphere.scheduled_physicalGate_has_canonical_configuration,
    ``ExtendibilityPaper.Geometry.RoundSphere.macro_scheduled_physicalGate_has_canonical_configuration,
    ``ExtendibilityPaper.Geometry.RoundSphere.normalizedOffsetChart_sheet_eq,
    ``ExtendibilityPaper.Geometry.RoundSphere.standardRecipe_lowerSheet,
    ``ExtendibilityPaper.Geometry.RoundSphere.standardRecipe_upperSheet,
    ``ExtendibilityPaper.Geometry.RoundSphere.standardRecipe_graphBand,
    ``ExtendibilityPaper.Geometry.RoundSphere.pointRecipe_lowerEndpoint,
    ``ExtendibilityPaper.Geometry.RoundSphere.pointRecipe_upperEndpoint,
    ``ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe_lowerEndpoint,
    ``ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe_upperEndpoint]
  for decl in declarations do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    let axioms ← Lean.collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}"
  logInfo m!"Micro recipe audit passed for {declarations.size} declarations."

#print axioms ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.connectedComponentIn_compl_physicalSphere
#print axioms ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.normal_configuration_transforms
#print axioms ExtendibilityPaper.FiniteLocalAxioms.Configuration.Stronger.extendible
#print axioms ExtendibilityPaper.Geometry.MicroRecipe.isReferenceExtendible_iff_isExtendible_admitted
#print axioms ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.pushforwardConfiguration_transforms
#print axioms ExtendibilityPaper.Geometry.MicroRecipe.exists_homeomorph_of_retracted_displacement
#print axioms ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.support_subset_ball
#print axioms ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.support_subset_ball
#print axioms ExtendibilityPaper.Geometry.MicroRecipe.standardNearIdentityConfigurations_eq_of_isometry
#print axioms ExtendibilityPaper.Geometry.MicroRecipe.standardPointNearIdentityConfigurations_eq_of_isometry

#print axioms ExtendibilityPaper.Geometry.RoundSphere.offsetCoordinateHomeomorph_slabInverseBound
#print axioms ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe_configuration_eq_affine
#print axioms ExtendibilityPaper.Geometry.RoundSphere.macro_scheduled_physicalGate_has_canonical_configuration
