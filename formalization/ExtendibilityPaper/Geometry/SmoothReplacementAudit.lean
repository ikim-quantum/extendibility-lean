import ExtendibilityPaper.Geometry.NearIdentityGraphNormalFrame
import ExtendibilityPaper.Geometry.CodimensionOneNormalFrame
import ExtendibilityPaper.Geometry.SmoothGraphLensData
import ExtendibilityPaper.Geometry.SmoothedBaseBoundaryReach
import ExtendibilityPaper.Geometry.SmoothedGraphEquatorReach
import ExtendibilityPaper.Geometry.ThickenedGraphLensTopology
import ExtendibilityPaper.Geometry.SmoothedRoundedLensNonempty
import ExtendibilityPaper.Geometry.SmoothedRoundedLensTopology
import ExtendibilityPaper.Geometry.SmoothedRoundedLensReach
import ExtendibilityPaper.Geometry.SmoothedRoundedLensShape
import ExtendibilityPaper.Geometry.SmoothedRoundedLensManifold
import ExtendibilityPaper.Geometry.SmoothedRoundedLensComparison
import ExtendibilityPaper.Geometry.SmoothedRoundedLensCollar
import ExtendibilityPaper.Geometry.StandardRoundedCylinder
import ExtendibilityPaper.Geometry.ConvexRadialBoundary
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiffeomorph
import ExtendibilityPaper.Geometry.RawDiskReparametrization
import ExtendibilityPaper.Geometry.RoundedLensBoundaryComparison
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDisk
import ExtendibilityPaper.Geometry.RoundedLensSphereComparison
import ExtendibilityPaper.Geometry.SmoothedReplacementConstants
import ExtendibilityPaper.Geometry.CanonicalSphereSplit
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiskReach
import ExtendibilityPaper.Geometry.RecipeRoundedLensData
import ExtendibilityPaper.Geometry.RecipeRoundedLensOriented
import ExtendibilityPaper.Geometry.SmoothReplacementScales
import ExtendibilityPaper.Geometry.NormalizedReplacementComparison
import ExtendibilityPaper.Geometry.RecipeRawGraphLens
import ExtendibilityPaper.Geometry.SmoothDiskRecipeBoundary
import ExtendibilityPaper.Geometry.PhysicalSmoothReplacement
import ExtendibilityPaper.Geometry.RawRecipeSmoothScaleReduction

/-! # Audit of the constructed smooth-replacement ingredients

These declarations prove the radial extension, actual graph coordinates,
global ordering, quantitative mollification, base-boundary and equator reach,
and the actual rounded lens, its regular boundary, closed-ball topology and reach used by
manuscript `prop:smooth-replacement`. One actual normalized smooth disk now
satisfies all four exact configuration inclusions, with dimension-only
constants, a closed-ball C and open-ball support. Exact physical rescaling
identifies all four regions of the original standard recipe. A capped
intermediate thickness covers the entire concrete recipe class, and an
actual geometric scale reduction has a final-thickness-only threshold.
The linking-number form of the configurations is proved in
`Geometry/SmoothDiskLinking.lean` and `Geometry/HalfLipschitzPairLinking.lean`.
The topology of BC and CD is proved in
`SectionSeven/SmoothReplacementReadoutTopology.lean`: their closures are closed
balls and their interiors are open balls. None of these geometric results
assert the large-smooth quantum recovery.
-/

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.unitDiskExtension_lipschitz,
      ``ExtendibilityPaper.Geometry.diskSheet_image_eq_graph,
      ``ExtendibilityPaper.Geometry.diskSheetBaseHomeomorph_image_ball_eq,
      ``ExtendibilityPaper.Geometry.diskSheetGraphHeight_eq_outside,
      ``ExtendibilityPaper.Geometry.diskSheetGraphHeight_order_of_sphere_injective,
      ``ExtendibilityPaper.Geometry.dimensionMollification_spec,
      ``ExtendibilityPaper.Geometry.smoothNearIdentityAtScale_spec,
      ``ExtendibilityPaper.Geometry.smoothedSheetHeight_boundary_gap,
      ``ExtendibilityPaper.Geometry.thickenedSmoothedGraph_vertical_gap,
      ``ExtendibilityPaper.Geometry.nearIdentity_sphere_unique_nearest,
      ``ExtendibilityPaper.Geometry.smoothedSheetBase_unique_nearest,
      ``ExtendibilityPaper.Geometry.smoothedEquator_unique_nearest,
      ``ExtendibilityPaper.Geometry.exists_codimensionOne_normalFrame,
      ``ExtendibilityPaper.Geometry.normalSheet_image_eq_graph,
      ``ExtendibilityPaper.Geometry.thickenedSmoothedGraphClosedBallHomeomorph,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensFunction_level_regular,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_level_nonempty,
      ``ExtendibilityPaper.Geometry.smoothedEquator_subset_roundedLens_level,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensClosedBallHomeomorph,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_scaled_unique_nearest,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_normal_shape_bound,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.immersion,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.normal,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_subset_cthickening_raw,
      ``ExtendibilityPaper.Geometry.raw_tightened_point_mem_smoothedRoundedLens,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.isTame,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.scaled_collarRadius_le,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinder_radial_pos,
      ``ExtendibilityPaper.Geometry.ConvexRadialBoundary.contDiffOn_radius_of_convex,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensAmbientDiffeomorph_image,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensAmbientDiffeomorph_equator_image,
      ``ExtendibilityPaper.Geometry.rawDiskReparametrizationHomotopy,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_upper_boundary_near_sheet,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLens_lower_boundary_near_sheet,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.diskEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.diskEmbedding_equator,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.diskEmbedding_isTameBoundary,
      ``ExtendibilityPaper.Geometry.roundedLensSphereComparison_spec,
      ``ExtendibilityPaper.Geometry.smoothedReplacementConstant_pos,
      ``ExtendibilityPaper.Geometry.smoothedReplacement_surface_hasReach,
      ``ExtendibilityPaper.Geometry.smoothedReplacement_equator_hasReach,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.replacementDiskEmbedding_tame_and_reach,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_roundedLensData,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_orderedRoundedLensData,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.replacement_spec,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.rawPatches_union,
      ``ExtendibilityPaper.Geometry.rawGraphInterior_closure,
      ``ExtendibilityPaper.Geometry.rawGraphInterior_frontier,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.normalizedChart_interior,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.normalizedChart_closedLens,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_input_subset,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_discardedSide_subset,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_core_subset,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_support_subset,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_ball_topology,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_stronger,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.replacement_configuration_spec,
      ``ExtendibilityPaper.Geometry.exists_uniform_normalized_replacement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_output_eq_closure_sdiff_frontier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperComplement_eq_outerShell_union_closure_output,
      ``ExtendibilityPaper.Geometry.unitInterval_lowerReadout,
      ``ExtendibilityPaper.Geometry.unitInterval_upperReadout,
      ``ExtendibilityPaper.Geometry.PhysicalSmoothReplacement.diskEmbedding_isTameBoundary,
      ``ExtendibilityPaper.Geometry.PhysicalSmoothReplacement.diskEmbedding_equator_hasReach,
      ``ExtendibilityPaper.Geometry.PhysicalSmoothReplacement.boundary_error,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_orderedIsometricRoundedLensData,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateInterior_physical,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateConfiguration_support,
      ``ExtendibilityPaper.Geometry.exists_uniform_rawRecipe_smoothReplacement,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.withThickness_configuration_stronger,
      ``ExtendibilityPaper.Geometry.exists_uniform_fullWindow_rawRecipe_replacement,
      ``ExtendibilityPaper.Geometry.exists_uniform_rawRecipe_smooth_scale_reduction,
      ``ExtendibilityPaper.Geometry.rawRecipeSmoothThreshold_le_of_ratio] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
