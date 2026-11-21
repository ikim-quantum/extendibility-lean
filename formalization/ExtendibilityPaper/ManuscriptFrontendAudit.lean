import ExtendibilityPaper.MainManuscriptFrontend
import ExtendibilityPaper.MainManuscriptLargeScale
import ExtendibilityPaper.ManuscriptNonVacuity

/-!
# Manuscript frontend audit

Checks that the manuscript-definition restatements and the linking-degree
interior comparisons exist and depend only on the standard axioms. The
linking interior is taken for an arbitrary `SphereDegree`, an interface with
homotopy invariance, degree zero for constants and nonzero degree for
homeomorphisms, all satisfied by the Brouwer degree.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ManuscriptNonVacuity.zeroState_manuscriptMicroExtendible,
      ``ExtendibilityPaper.ManuscriptNonVacuity.zeroState_manuscriptReferenceExtendible,
      ``ExtendibilityPaper.ManuscriptNonVacuity.zeroState_manuscriptFiniteExtendible,
      ``ExtendibilityPaper.recoveryFor_pureState,
      ``ExtendibilityPaper.locallyRecoverable_pureState,
      ``ExtendibilityPaper.productState_extendible,
      ``ExtendibilityPaper.zeroState_microExtendible,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource.zeroState_isExtendible,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource.zeroState_isReferenceExtendible,
      ``ExtendibilityPaper.Geometry.MicroRecipe.SphereDegree.nullhomotopyIndicator,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.exists_homeomorph_homotopic_gaussMap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.gaussMap_core,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.image_lowerHemisphere,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.image_upperHemisphere,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.interior_eq_homotopyInterior,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.interior_eq_linkingInterior,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.mem_interior_iff_not_nullhomotopic,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.mem_interior_iff_not_nullhomotopic_of_not_mem_boundary,
      ``ExtendibilityPaper.Geometry.MicroRecipe.exists_reparam_homeo,
      ``ExtendibilityPaper.Geometry.MicroRecipe.gaussMap_homotopic_of_family,
      ``ExtendibilityPaper.Geometry.MicroRecipe.gaussMap_nullhomotopic_of_unbounded_component,
      ``ExtendibilityPaper.Geometry.MicroRecipe.homeo_not_nullhomotopic,
      ``ExtendibilityPaper.Geometry.MicroRecipe.homotopyInterior_comp_homeo,
      ``ExtendibilityPaper.Geometry.MicroRecipe.linkingInterior_eq_homotopyInterior_of_dichotomy,
      ``ExtendibilityPaper.Geometry.MicroRecipe.manuscriptConfigurations_eq,
      ``ExtendibilityPaper.Geometry.MicroRecipe.manuscriptPairConfiguration_eq,
      ``ExtendibilityPaper.Geometry.MicroRecipe.range_gluedDiskSphereMap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_gaussBoundary_homotopic_homeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.gaussBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.gaussBoundary_nullhomotopic_of_not_mem_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interior_image_eq_homotopyInterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interior_image_eq_linkingInterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.manuscriptSmoothConfiguration,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.manuscriptSmoothConfiguration_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.mem_configuration_C_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.mem_interior_image_iff_not_nullhomotopic,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.not_nullhomotopic_gaussBoundary_of_mem_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskGauss.directionHomeo,
      ``ExtendibilityPaper.Geometry.SmoothDiskGauss.gaussMap_homotopic,
      ``ExtendibilityPaper.Geometry.SmoothDiskGauss.sphereParam,
      ``ExtendibilityPaper.ManuscriptFrontend.buffered_isomorphism_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.family_isomorphism_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.finiteSource_isExtendible_standard_of_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.global_state_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.isReferenceExtendible_standard_of_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.main_isomorphism_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.protected_transport_buffered_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.protected_transport_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.relative_buffered_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.relative_finite_source_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.relative_isomorphism_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.relative_global_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.relative_smoothFamily_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.round_ball_raw_unique_on_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.round_ball_unique_zero_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.round_ball_unique_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.round_ball_unique_on_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.smoothFamily_isomorphism_manuscript,
      ``ExtendibilityPaper.ManuscriptFrontend.standardScheduled_subset_manuscript,
      ``ExtendibilityPaper.ManuscriptLargeScale.catalog_transport,
      ``ExtendibilityPaper.ManuscriptLargeScale.catalog_exterior_transport,
      ``ExtendibilityPaper.ManuscriptLargeScale.exists_catalog_recovery_guard,
      ``ExtendibilityPaper.ManuscriptLargeScale.exists_catalog_recovery_guard_with_exterior,
      ``ExtendibilityPaper.ManuscriptLargeScale.exists_manuscript_recovery_guard,
      ``ExtendibilityPaper.ManuscriptLargeScale.exists_manuscript_recovery_guard_with_exterior,
      ``ExtendibilityPaper.ManuscriptLargeScale.exists_uniform_tame_smooth_recovery,
      ``ExtendibilityPaper.ManuscriptLargeScale.larger_micro_all_dimensions,
      ``ExtendibilityPaper.ManuscriptLargeScale.larger_micro_ratio_bound,
      ``ExtendibilityPaper.ManuscriptLargeScale.larger_micro_thickness,
      ``ExtendibilityPaper.ManuscriptLargeScale.manuscriptFiniteExtendible_iff,
      ``ExtendibilityPaper.ManuscriptLargeScale.manuscriptMicroExtendible_iff,
      ``ExtendibilityPaper.ManuscriptLargeScale.uniform_tame_smooth_recovery] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
