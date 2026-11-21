import ExtendibilityPaper.Geometry.TameRelativePathWorkingScale
import ExtendibilityPaper.Geometry.TameOuterEnlargementFixed
import ExtendibilityPaper.Geometry.TameSelectedEnclosureSimilarity
import ExtendibilityPaper.Geometry.TameOuterEnlargementEmbeddedPath
import ExtendibilityPaper.Geometry.TameOuterEnlargementReference
import ExtendibilityPaper.Geometry.ComponentwiseNormalCollar
import ExtendibilityPaper.Geometry.ConfinedOuterEnlargement
import ExtendibilityPaper.Geometry.TameOuterEnlargement
import ExtendibilityPaper.Geometry.CompactEmbeddedNeighborhood
import ExtendibilityPaper.Geometry.WorkingCollarSmallEmbeddedCompletion
import ExtendibilityPaper.Geometry.RawFamilyEmbeddedEndpointPath
import ExtendibilityPaper.Geometry.RawFamilyParametricGluing
import ExtendibilityPaper.Geometry.RawFamilyParametricGlobalLift
import ExtendibilityPaper.Geometry.RawFamilyParametricNormalTube
import ExtendibilityPaper.Geometry.RawFamilyParametricNormalEmbedding
import ExtendibilityPaper.Geometry.RawFamilyParametricStripOpen
import ExtendibilityPaper.Geometry.RawFamilyParametricNormalCollar
import ExtendibilityPaper.Geometry.RawFamilyParametricInterval
import ExtendibilityPaper.Geometry.TameRelativeReferenceScale
import ExtendibilityPaper.Geometry.ParametricHalfSpaceInverse
import ExtendibilityPaper.Geometry.RawFamilyParametricNormalCoordinates
import ExtendibilityPaper.Geometry.RawFamilyParametricNormalLift
import ExtendibilityPaper.Geometry.ParametricInverseContinuity
import ExtendibilityPaper.Geometry.RawFamilyNormalCollarAssembly
import ExtendibilityPaper.Geometry.RawFamilyNormalStripOpen
import ExtendibilityPaper.Geometry.RawFamilyNormalCollar
import ExtendibilityPaper.Geometry.RawFamilyNormalLiftDerivative
import ExtendibilityPaper.Geometry.RawFamilyNormalLiftOpen
import ExtendibilityPaper.Geometry.RawNormalTubeSmoothInverse
import ExtendibilityPaper.Geometry.HalfSpaceBoundaryCoverage
import ExtendibilityPaper.Geometry.TameRelativeFamilyStart
import ExtendibilityPaper.Geometry.TamePointMapExt
import ExtendibilityPaper.Geometry.TameConfinedReparametrization
import ExtendibilityPaper.Geometry.TameRelativeEndpointRestoration
import ExtendibilityPaper.Geometry.RawFamilyGlobalNormalEmbedding
import ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedLevel
import ExtendibilityPaper.Geometry.ConfinedDilationFamily
import ExtendibilityPaper.Geometry.RawFamilyLocalNormalLiftSmooth
import ExtendibilityPaper.Geometry.RawFamilyGlobalNormalLift
import ExtendibilityPaper.Geometry.ConfinedDilationLevelGeometry
import ExtendibilityPaper.Geometry.SmoothLevelSimilarity
import ExtendibilityPaper.Geometry.SmoothLevelGerm
import ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement
import ExtendibilityPaper.Geometry.ConfinedDilationInverseCore
import ExtendibilityPaper.Geometry.RawFamilyLocalNormalLift
import ExtendibilityPaper.Geometry.RawFamilyLocalNormalCoordinates
import ExtendibilityPaper.Geometry.SmoothWithinInverse
import ExtendibilityPaper.Geometry.RawFamilyNormal
import ExtendibilityPaper.Geometry.CollarParameterScaling
import ExtendibilityPaper.Geometry.ImmersedSimilarity
import ExtendibilityPaper.Geometry.ImmersedSimilarityCollar
import ExtendibilityPaper.Geometry.TamePointSimilarity
import ExtendibilityPaper.Geometry.WorkingCollarSimilarity
import ExtendibilityPaper.Geometry.TamePointSimilarityWitness
import ExtendibilityPaper.Geometry.TameDilationPath
import ExtendibilityPaper.Geometry.TameFamilyAmplification
import ExtendibilityPaper.Geometry.TamePathAmplification
import ExtendibilityPaper.Geometry.RawFamilyCurvature
import ExtendibilityPaper.Geometry.RawFamilyNormalDepth
import ExtendibilityPaper.Geometry.HalfSpaceLocalInverse
import ExtendibilityPaper.Geometry.ConfinedDilation
import ExtendibilityPaper.Geometry.ConfinedDilationGeometry
import ExtendibilityPaper.Geometry.ImmersedLocalDilation
import ExtendibilityPaper.Geometry.CollarParameterPiecewiseScaling
import ExtendibilityPaper.Geometry.ImmersedLocalDilationCollar
import ExtendibilityPaper.Geometry.TameConfinedDilation
import ExtendibilityPaper.Geometry.TameRelativeConfinedDilation

/-! # Audit of TameScaling

Actual similarities transport arbitrary immersed regions and completed
witnesses. A family at a uniform positive radius amplifies to any prescribed
radius, with paths restoring the original endpoints. One reference source
collar constructs jointly smooth normals and a common curvature bound for
raw compact smooth immersion families. A local halfspace inverse proves
inward-ray coverage from the actual derivative. Actual normal-ray source lifts are constructed on a uniform strip over
a compact boundary and are proved smooth up to depth zero. A smaller strip is smooth and injective, with closed embeddings at every
retained closed depth. The actual strip is an open embedding with smooth inverse, giving a genuine
inward collar and positive tame radius for every raw immersion with the same
source boundary. Compact parameter gluing, uniform local injectivity and open-image arguments
now supply a single genuine tame radius for raw compact families, including
parameters with corners. Actual interval families retain their original
immersions, and globally amplified paths reach embedded endpoints with finite
data guards. Confined ambient dilation, componentwise depth
scaling, and actual local-dilation collars now construct genuine Point and
relative Region endpoint paths. Literal metric placement of the closed input
collars is required, and every intermediate region retains the original radius.
Actual confined level functions also have proved normal and curvature
scaling and two-sided tubes enlarged by the full factor. Compactness chooses
a core before later scales and distant fixed outer collars. These results advance manuscript `rmk:scale-homotopy`; they do not yet amplify
a smaller-radius relative middle family with deeper fixed-component collars.
-/

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_injective_of_le,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.selectedWitness_image_subset_of_le,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_isClosedEmbedding_of_le,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.workingScale_width_le,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.workingScalePath,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.workingScalePath_val,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.workingScale_endpoint_injective,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.workingScale_endpoint_selected_injective,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.workingScale_endpoint_selected_image,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.exists_workingScalePath,

      ``ExtendibilityPaper.Geometry.TameRelative.Reference.restrictFixed,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.restrictFixedRegion,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.continuous_restrictFixedRegion,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargementFixed,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargementFixed_base,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargementFixed_collar_map,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargementFixed_collar_region_subset,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.exists_outerEnlargementFixed_embedded_path,

      ``ExtendibilityPaper.Geometry.continuous_divideClosedDepth,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargement_map_divided_collar,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargement_closed_collar_eq,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargement_physical_isEmbedding,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargement,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargement_collar_map,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargement_collar_region_subset,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredAmplifyAt,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredAmplifyAt_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredAmplifyAt_normal,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredAmplifyAt_completedMap,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_centeredAmplifyAt,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredAmplifyAt_completedMap_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargementAmplifiedPath,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargementAmplifiedPath_fixed,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.exists_outerEnlargement_embedded_path,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredSimilarity_dist,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredSimilarity_selectedWitness_subset_closedBall,

      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.onComponents,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.restrictScale,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.changeImmersion,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.rescale,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.rescale_chart_apply,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.disjoint_targets,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.splice,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.splice_chart_of_mem,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.splice_chart_of_not_mem,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.splice_symm_of_mem_left,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.splice_symm_of_mem_right,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.spliceAtScale,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.ComponentNormalCollar.raysSeparated_of_disjoint,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.centeredDilation,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.centeredDilation_apply,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.centeredDilation_symm_apply,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.centeredDilation_dist_center,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.confined_comp_enlargement,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_core,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_symm_core,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_symm_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.eventuallyEq_core,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.eventuallyEq_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_mem_closedBall_iff,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_mem_ball_iff,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_mem_sphere_iff,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_image_closedBall,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_image_ball,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_image_sphere,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_eqOn_core_set,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_image_core_set,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_preimage_core_set,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_image_interior_core_set,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_image_closedBall_sdiff,
      ``ExtendibilityPaper.Geometry.ConfinedOuterEnlargement.enlargement_image_ball_sdiff,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargement_localFormula,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargement_collarFormula,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt_normal,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt_boundary_inner,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt_boundary_outer,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt_confinedPlacement,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredDilationAt,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredDilationAt_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementAt_confined_one,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementConfinedPath,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementConfinedPath_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementConfinedPath_normal,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementConfinedPath_fixed,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.outerEnlargementConfinedPath_fixed_closed_collar,
      ``ExtendibilityPaper.Geometry.exists_open_injective_neighborhood,
      ``ExtendibilityPaper.Geometry.exists_injective_small_sublevel,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_parameterized_isLocallyInjective,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_uniform_small_embedded_completion,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_small_embedded_completion,

      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_embedded_endpoint_path,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_embedded_endpoint_path_with_dataGuard,

      ``ExtendibilityPaper.Geometry.exists_open_source_relation_at_boundary,
      ``ExtendibilityPaper.Geometry.exists_uniform_continuous_inward_lift_at_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_parametric_normal_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_parametric_smooth_normal_lift,
      ``ExtendibilityPaper.Geometry.WorkingCollar.normalTube_eventually_injOn_open,
      ``ExtendibilityPaper.Geometry.WorkingCollar.signedNormalTube_eventually_injOn_open,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_parametric_injective_normal_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_parametric_closed_normal_embedding,
      ``ExtendibilityPaper.Geometry.set_mem_nhds_of_local_section_at,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLift_isOpenEmbedding_of_curvature,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_inducedNormal_collars,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_isTame,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_tame_family,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_isTame_of_compact_source,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_isTame_unitInterval,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_tame_unitInterval,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.restrictScale_collar_apply,
      ``ExtendibilityPaper.Geometry.ClosedFixedNormalCollar.restrictScale,
      ``ExtendibilityPaper.Geometry.ClosedFixedNormalCollar.restrictScale_region_subset,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.restrictScale,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.restrictScale_completedMap,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.restrictScale_collar_map,

      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_parametric_inward_ray_of_remainder,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_parametric_halfSpace_inward_inverse,
      ``ExtendibilityPaper.Geometry.contMDiffWithinAt_partialFDerivWithin,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_contMDiffWithinAt_joint,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateFamilyDerivative_contMDiffWithinAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateFamilyDerivative_continuousWithinAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateFamilyDerivative_center,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateFamilyDerivative_eventually_hasFDerivWithinAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_local_parametric_normal_lift,

      ``ExtendibilityPaper.Geometry.continuousWithinAt_inverse_of_uniform_estimate,
      ``ExtendibilityPaper.Geometry.continuousWithinAt_inverse_of_approximatesLinearOn,
      ``ExtendibilityPaper.Geometry.openPartialHomeomorphOfOpenEmbeddingOn,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftChart,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftChart_smooth,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftChart_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftChart_physical,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftChart_smooth_symm,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCollarOfOpenLift,
      ``ExtendibilityPaper.Geometry.isOpenEmbedding_restrict_of_image_interior,
      ``ExtendibilityPaper.Geometry.exists_open_embedding_closed_strip,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftSourceClosedEquiv,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_open_normal_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_inducedNormal_collar,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_isTame,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_isTame_of_compact_source,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftTransition_physical_derivative,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftTransition_mfderiv_injective,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftTransition_inward_depth_pos,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftCoordinateTransition_hasFDerivWithinAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftCoordinateTransition_contDiffWithinAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftCoordinateTransition_fixed_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLift_image_mem_nhds_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetMap_exists_smooth_inverse,
      ``ExtendibilityPaper.Geometry.WorkingCollar.exists_signedNormalTube_smooth_inverse,
      ``ExtendibilityPaper.Geometry.WorkingCollar.contMDiffWithinAt_signedNormalTube_lift,
      ``ExtendibilityPaper.Geometry.WorkingCollar.contMDiffOn_signedNormalTube_lift,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_inverse_near_fixed_boundary,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.image_mem_nhdsWithin_of_fixed_boundary,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.halfSpace_eq_of_zero_depth,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.image_mem_nhdsWithin_of_boundary_fixed_derivative,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.isOpen_relative_image_of_boundary_fixed_derivative,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.normal_eq_of_boundary_fixed_from_region,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.covers_fixed_boundary_family_from_region,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.lift_path_from_region,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.eq_of_map_eq,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.confinedCollarPlacement,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.point_confinedDilationAt,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.restore_confined_endpoint,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.append_confined_endpoint_restoration,
      ``ExtendibilityPaper.Geometry.exists_injective_inward_strip,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_inducedNormal_curvatureBound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_smooth_injective_normal_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_closed_normal_embedding,
      ``ExtendibilityPaper.Geometry.exists_open_source_relation,
      ``ExtendibilityPaper.Geometry.exists_uniform_continuous_inward_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_normal_lift,
      ``ExtendibilityPaper.Geometry.hasFDerivWithinAt_lift_of_continuous,
      ``ExtendibilityPaper.Geometry.contDiffOn_lift_of_continuous,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateSource_mem_nhdsWithin_at,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateSource_uniqueDiffOn,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_contDiffOn,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_exists_derivative_equiv,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contDiffOn_normalCoordinate_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contMDiffOn_normalCoordinate_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contMDiffOn_source_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contMDiffOn_lift_in_collar_target,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contMDiffOn_normal_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_local_smooth_normal_lift,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.postcomposeFamily_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.postcomposeFamily_symm_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.transportedFunction_postcomposeFamily,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.contDiff_postcomposeFamily,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.postcomposeFamily_fixed,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.postcomposeFamily_fixed_closedCollar,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedLevel.exists_base_geometry,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedLevel.exists_amplification,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateBoundary_depth,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinate_range,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_contDiffWithinAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_hasFDerivWithinAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_contDiffWithinAt_halfSpace,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_hasFDerivWithinAt_halfSpace,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateBoundary_continuousAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateSource_mem_nhdsWithin,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateSource_mem_nhdsWithin_halfSpace,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateBoundary_mem_source,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_continuous_inward_ray_family,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_local_normal_lift,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_symm_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_eqOn_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_symm_eqOn_scaledCore,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_eventuallyEq_affine,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_symm_eventuallyEq_affine,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_core_dist_center,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_symm_eventuallyEq_at_core_image,
      ``ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement.offset_dist_le,
      ``ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement.exists_core_radius,
      ``ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement.exists_outer_radius,
      ``ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement.exists_core_and_outer_radii,
      ``ExtendibilityPaper.Geometry.CompactFamilyDilationPlacement.confined_isotopy_fixed_outer_collar,
      ``ExtendibilityPaper.Geometry.SmoothLevel.scalarGradient_eq_of_eventuallyEq,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_eq_of_eventuallyEq,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_eventuallyEq_of_eventuallyEq,
      ``ExtendibilityPaper.Geometry.SmoothLevel.fderiv_normal_eq_of_eventuallyEq,
      ``ExtendibilityPaper.Geometry.SmoothLevel.contDiff_scaledFunction,
      ``ExtendibilityPaper.Geometry.SmoothLevel.fderiv_scaledFunction,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_scaledFunction_dilation,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regular_scaledFunction_dilation,
      ``ExtendibilityPaper.Geometry.SmoothLevel.fderiv_normal_scaledFunction_dilation,
      ``ExtendibilityPaper.Geometry.SmoothLevel.norm_fderiv_normal_scaledFunction_dilation,
      ``ExtendibilityPaper.Geometry.SmoothLevel.scaledLevelEquiv,
      ``ExtendibilityPaper.Geometry.SmoothLevel.scaledLevel_normalMap,
      ``ExtendibilityPaper.Geometry.SmoothLevel.scaledLevel_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.levelFunction_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.contDiff_levelFunction,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.levelFunction_eventuallyEq_scaled,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.normal_levelFunction_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.regular_levelFunction_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.fderiv_normal_levelFunction_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.norm_fderiv_normal_levelFunction_apply,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.levelEquiv,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.level_normalMap,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.level_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_norm,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_orthogonal,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_inward,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contMDiff_inducedNormalValue_joint,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormal,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormal_eq_of_innerCollar,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.contMDiff_inducedNormal_joint,
      ``ExtendibilityPaper.Geometry.hasFDerivWithinAt_inverse_of_continuous,
      ``ExtendibilityPaper.Geometry.contDiffOn_inverse_of_continuous,
      ``ExtendibilityPaper.Geometry.contDiffOn_inverse_of_bijective_fderivWithin,
      ``ExtendibilityPaper.Geometry.halfSpaceDilation,
      ``ExtendibilityPaper.Geometry.halfSpaceDilation_zero,
      ``ExtendibilityPaper.Geometry.collarParameterDilation,
      ``ExtendibilityPaper.Geometry.collarParameterDilation_depth,
      ``ExtendibilityPaper.Geometry.collarParameterDilation_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_map,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_mfderiv,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_boundaryDerivative,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarityNormal,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarityNormal_derivative,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_curvatureBound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_normalTube,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.similarity_normalTube_injOn,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.similarityChart_source,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.similarityChart_target,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.similarity,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.similarity_chart_apply,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.similarity_chart_target,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.IsTame.similarity,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_normal_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_similarity,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleDepthHomeomorph,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_val,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_symm_val,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_original,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_outer,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_image_visibleRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_image_witnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_image_selectedWitnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.extendedMap_similarity,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_image,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_range,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_visible_image,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_witness_image,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_selectedWitness_image,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_witness_subset,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.similarity_completedMap_selectedWitness_subset,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.dilationAt,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.dilationAt_one,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_dilation,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.dilationPath,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.dilationPath_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.dilationPath_normal,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.le_amplifyFactor_mul,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyTo,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyTo_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyTo_normal,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_restrictScale,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_amplifyTo,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_amplified_family,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyTo_restrictScale_eq_dilationAt,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyPathMiddle,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyPathMiddle_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyPath,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.joined_of_restrictScale_joined,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.ambientShape_boundaryDerivative,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.continuous_ambientShape,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_curvatureBound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_inducedNormal_curvatureBound,
      ``ExtendibilityPaper.Geometry.OutwardNormalFamily.covector_inverse_neg_operatorNormal,
      ``ExtendibilityPaper.Geometry.OutwardNormalFamily.covector_inverse_neg_operatorNormal_pos,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_inverse_depth,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_inverse_depth_pos,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_inverse_ray_depth,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_inverse_ray_depth_pos,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_homeomorph_extension_with_error,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.inverse_ray_norm_bound,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.inverse_ray_depth_pos,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.inverse_ray_depth_nonneg,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_local_homeomorph_extension,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_inward_error,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_local_inward_cone_inverse,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_local_inward_ray_lift,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_local_inward_cone_inverse_of_derivative,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.uniqueDiffOn_halfSpace,
      ``ExtendibilityPaper.Geometry.HalfSpaceLocalInverse.exists_halfSpace_inward_inverse,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.shrink_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.shrink_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.shrink_symm_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.shrink_symm_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_symm_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.contDiff_isotopy_symm,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.contDiff_isotopy,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_zero,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.one_le_expansion,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.expansion_le,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.eventuallyEq_core,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.eventuallyEq_exterior,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_image_ball,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_eqOn_outside,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_boundaryDerivative_of_eventuallyEq,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcomposeNormal,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcomposeNormal_derivative,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_curvatureBound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_curvatureBound_of_one_le,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_apply,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_symm_apply,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_fst,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_symm_fst,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_of_mem,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_of_not_mem,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_depth,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_symm_depth,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_boundary,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_symm_boundary,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_preimage_depth_lt,
      ``ExtendibilityPaper.Geometry.collarParameterPiecewiseDilation_symm_preimage_depth_lt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.localDilationChart_source,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.localDilationChart_source_of_depth,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.localDilation,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.localDilation_chart_apply,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.localExpansion,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.localDilation_isTame,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confined_localFormula,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confined_collarFormula,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedDilationAt,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedDilationAt_normal,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedDilationAt_fixed,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedDilationAt_zero,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_confinedDilation,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.confinedDilationPath,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.confinedDilationAt,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.confinedDilationAt_map,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.confinedDilationAt_normal,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.confinedDilationAt_zero,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.confinedDilationAt_closedCollar,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.continuous_confinedDilation,
      ``ExtendibilityPaper.Geometry.TameRelative.Region.confinedDilationPath] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
