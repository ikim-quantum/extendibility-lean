import ExtendibilityPaper.Geometry.SmoothDiskReadoutAllOuterTerminalPaths
import ExtendibilityPaper.Geometry.TameRelativeReferenceRebase
import ExtendibilityPaper.Geometry.SmoothRoundifiableReferenceRebase
import ExtendibilityPaper.Geometry.SmoothDiskReadoutReferenceRoundPath
import ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath
import ExtendibilityPaper.Geometry.RoundTerminalPath
import ExtendibilityPaper.Geometry.SmoothDiskReadoutTerminalPaths
import ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph
import ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleRoundRelativePath
import ExtendibilityPaper.Geometry.SmoothDiskReadoutRoundRelativePath
import ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization
import ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyTransfer
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyContainment
import ExtendibilityPaper.Geometry.ConfinedRoundTerminalEnlargement
import ExtendibilityPaper.Geometry.SmoothRoundifiableRelativePath
import ExtendibilityPaper.Geometry.SmoothLevelRoundSublevel
import ExtendibilityPaper.Geometry.SmoothDiffeomorphRoundTerminalRelativePath
import ExtendibilityPaper.Geometry.SmoothDiffeomorphRestoredRelativePathOuter
import ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBallOuter
import ExtendibilityPaper.Geometry.SmoothDiffeomorphRestoredRelativePath
import ExtendibilityPaper.Geometry.SmoothHoledBallConfinedPlacement
import ExtendibilityPaper.Geometry.SmoothDiffeomorphInitialRestoredRelativePath
import ExtendibilityPaper.Geometry.SmoothDiskLargeOuterRelativeShrink
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleCommonOuterShrink
import ExtendibilityPaper.Geometry.RoundAnnulusRelativeWidthPath
import ExtendibilityPaper.Geometry.RoundHoledBallReparametrization
import ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedRelativePath
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallReference
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHoleRelativeShrink
import ExtendibilityPaper.Geometry.SmoothDiskThinHoleRelativeShrink
import ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBallPath
import ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall
import ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity
import ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel
import ExtendibilityPaper.Geometry.SmoothLevelFamilyNormal
import ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation
import ExtendibilityPaper.Geometry.SmoothLevelFamilyTubeLocal
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelCurvature
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallTameness
import ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallFixedSource
import ExtendibilityPaper.Geometry.SmoothHoledBallRelativeReferenceExistence
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallPath
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallRelativePath

/-! # Audit of MovingHoledBall

For a smooth regular compact hole and an actual jointly smooth ambient
motion fixing the exterior of an enclosing ball, compactness and local
inverse-function arguments construct a common positive normal-tube radius
and curvature bound. Reparametrization onto the original source gives an
actual continuous tame family, then a relative Path from the original region
to its moved image. The reference and its embedded full closed outer collar
are constructed, not assumed. The radius depends on the hole and motion.
In addition, a confined dilation now constructs a family at ANY prescribed
positive tame radius after choosing a distant fixed outer sphere. Actual Point and relative Region paths use the unchanged original source.
Their constructed reference has the entire closed outer collar of the requested
depth, and that collar stays fixed pointwise. The original endpoint corrections are now constructed and joined whenever
the actual endpoint level tubes and curvature satisfy the requested radius. Thin regular holes in a
fixed hemisphere neighborhood now also have actual relative shrinking paths;
those qualitative shrinking lemmas alone do not identify the final hole.
Actual supported roundification now gives round-terminal relative paths for
the literal readouts at the host dimension-only radius Q. Genuine source and
boundary coordinates identify the terminal Point with the native annulus. The prescribed-radius construction now
chooses one amplification and a threshold before ALL larger outer radii,
so finitely many such families may use the same distant outer sphere.
-/

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_all_outer_readout_roundTerminalPaths,

      ``ExtendibilityPaper.Geometry.TameRelative.Reference.eq_of_base_eq,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.eq_of_base_map_eq,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.collar_region_eq_of_base_map_eq,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.exists_path_of_base_map_eq,
      ``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.HasPrescribedRelativePaths.for_inclusion_reference,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReferenceCommonScale_roundPaths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReferenceCommonScale_roundPaths,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.exists_width_path,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.exists_terminal_path,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.nativeRegion,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.nativeRegion_val,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.continuous_nativeRegion,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.nativeRegion_terminal,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.exists_native_terminal_path,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.initial_collar_image,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.exists_native_terminal_path_of_round_endpoint,
      ``ExtendibilityPaper.Geometry.RoundTerminalPath.nonempty_of_round_endpoint,
      ``ExtendibilityPaper.Geometry.RoundTerminalPath.initial_collar_image,
      ``ExtendibilityPaper.Geometry.RoundTerminalPath.initial_map,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReferenceCommonScale_terminalPaths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReferenceCommonScale_terminalPaths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_readout_roundTerminalPaths,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.image_strict_hole,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.image_hole_level,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.image_source,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.image_boundary,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.boundaryReparametrization,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.source_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.boundary_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph.reparametrized_immersion,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.baseRadius_pos,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.enlargedRadius_pos,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.hole_subset_ball,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.hole_subset_enlarged_ball,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.boundaryReparametrization,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.source_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.boundary_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.reparametrized_immersion,

      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpper_roundRelativePaths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLower_roundRelativePaths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadout_roundRelativePaths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadout_roundRelativePaths,
      ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.strict_sublevel_eq,
      ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.hole_subset_ball,
      ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.source_eq_round_source,
      ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.level_eq_round_level,
      ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.boundaryReparametrization,
      ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.source_val,
      ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.boundary_val,
      ``ExtendibilityPaper.Geometry.SmoothRoundHoleReparametrization.outer_preimage,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization.boundaryReparametrization,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization.source_physical,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization.boundary_physical,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization.outer_preimage,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization.boundary_outer_val,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization.point_eq,

      ``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.Roundifiable,
      ``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.of_image,
      ``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.Roundifiable.exists_support_cover,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_image_closedBall,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.isotopy_one_image_ball,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.contDiff_enlargeTerminalFamily,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.contDiff_enlargeTerminalFamily_symm,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.enlargeTerminalFamily_zero,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.enlargeTerminalFamily_fixed,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.enlargeTerminalFamily_image_closedBall,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.enlargeTerminalFamily_image_ball,
      ``ExtendibilityPaper.Geometry.ConfinedDilation.exists_prescribed_round_terminal,
      ``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.Roundifiable.exists_prescribed_radius,
      ``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.exists_prescribed_relative_path_all_outer,

      ``ExtendibilityPaper.Geometry.SmoothLevel.roundSublevel_level,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_roundSublevel,
      ``ExtendibilityPaper.Geometry.SmoothLevel.roundSublevel_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothLevel.fderiv_normal_roundSublevel_tangent,
      ``ExtendibilityPaper.Geometry.SmoothLevel.roundSublevel_curvature,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_round_terminal_relative_path_all_outer,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_fixedSource_amplified_path_all_outer,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_initial_restored_relative_path_all_outer,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_restored_relative_path_all_outer,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_fixedSource_amplification_all_outer,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_restored_relative_path,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.point_confinedCollarPlacement,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.isClopen_movingBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_initial_restored_relative_path,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_thinHole_relative_shrink_largeOuter,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHoles_relative_shrink_commonOuter,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.interpolatedWidth_bounds,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.contDiff_interpolatedWidth,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.contMDiff_physicalMap_width_family,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.widthPoint,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.widthPoint_map,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.continuous_widthPoint,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.widthPoint_zero,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.exists_relative_width_family,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.exists_relative_width_path,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.contDiff_holeFunction,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.hole_subset_ball,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.hole_regular,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.sublevel_eq_shell,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.sourceHomeomorph_symm_eq,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.sourceDiffeomorph,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.sourceDiffeomorph_apply_val,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.boundary_radius,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.boundaryDiffeomorph,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.boundaryDiffeomorph_apply_val,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.boundaryReparametrization,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.boundaryReparametrization_source_val,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.physicalMap_sourceDiffeomorph_symm,
      ``ExtendibilityPaper.Geometry.RoundHoledBallReparametrization.boundaryDiffeomorph_outer_preimage,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.sourceReparametrization_preimage_outerBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_reference_on_original,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_reference_at_radius,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_amplified_relative_path,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_fixedSource_amplification,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphAmplifiedHoledBall.exists_fixedSource_amplified_path,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_thinHole_relative_shrink,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.HasRelativeShrink,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHole_subset_three_halves,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHole_subset_three_halves,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleUpperHole_relative_shrink,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleLowerHole_relative_shrink,
      ``ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity.exists_uniform_strip,
      ``ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity.exists_uniform_strip_le,
      ``ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity.totalMap_injOn_zero,
      ``ExtendibilityPaper.Geometry.CompactFamilyTubeInjectivity.exists_uniform_slice_strip,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.function,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.function_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.sublevel_eq_image,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.strictSublevel_eq_image,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.level_eq_image,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.contDiff_joint,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.contDiff_function,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.fderiv_function,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.fderiv_ne_zero_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.norm_fderiv_pos_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.norm_fderiv_pos_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.regular_level,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.locus_eq_image,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.isCompact_locus,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.norm_scalarGradient,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.spatialDerivative_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.contDiff_spatialDerivative,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.contDiff_scalarGradient,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.contDiffAt_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.isOpen_regular,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.contDiffOn_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.contDiffAt_normalDerivative,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.continuousAt_normalDerivative,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.continuousOn_normalDerivative,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.exists_pos_bound_normalDerivative,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.exists_pos_bound_fderiv_normal,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.ball_mem_iff_of_fixed,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.image_ball_of_fixed,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.movingSet,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.movingSet_eq_iUnion,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.isCompact_movingSet,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.movingSet_subset_ball,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.exists_margin_of_isCompact,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.exists_uniform_margin,
      ``ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation.exists_uniform_image_margin,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.augmentedMap,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.augmentedMap_zero,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.spatialDerivative_eq,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.augmentedDerivative,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.augmentedDerivative_apply,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.contDiffAt_augmentedMap,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.hasFDerivAt_augmentedMap_zero,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.augmentedDerivative_injective,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.exists_injOn_open_augmentedMap,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.tube,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.tube_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.sourceMap_injective,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.continuous_sourceMap,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.augmentedMap_sourceMap,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.levelEquiv,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.continuousAt_total_tube,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.exists_injOn_nhds_total_tube,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.exists_uniform_tube,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.exists_uniform_currentLevel_normalMap,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingLevelTube.exists_uniform_currentLevel_normalMap_le,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.exists_uniform_normalDerivative_bound,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.exists_uniform_curvatureRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.exists_uniform_curvatureRadius_le,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.isCompact_initialHole,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.isCompact_initialLevel,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.hole_subset_ball,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.level_regular,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_uniform_level_separation,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_uniform_tame_radius,
      ``ExtendibilityPaper.Geometry.SmoothLevel.contMDiffWithinAt_level_of_ambient_coe,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.sublevelDiffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.levelDiffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.sublevelDiffeomorph_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.sublevelDiffeomorph_symm_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.levelDiffeomorph_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.levelDiffeomorph_symm_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.inclusion_commute,
      ``ExtendibilityPaper.Geometry.SmoothSublevelAmbientDiffeomorph.boundaryReparametrization,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_map,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_boundaryMap,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_mfderiv,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_range,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_boundaryMap_range,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.contMDiff_postcompose_family,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.contMDiff_postcompose_boundary_family,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.isTame_immersedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.familyImmersion_map,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.familyImmersion_boundary,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.sourceReparametrization,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.sourceReparametrization_immersedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_uniform_fixedSource_tame_radius,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.isCompact_innerLevel,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.exists_normal_geometry_lt,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.exists_relativeReference_lt,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_continuous_fixedSource_family,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_fixedSource_tame_path,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_continuous_relative_family,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_relative_tame_path] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
