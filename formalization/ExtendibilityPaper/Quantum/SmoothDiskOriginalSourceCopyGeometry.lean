import ExtendibilityPaper.Quantum.SmoothDiskCompletedSourceCopies
import ExtendibilityPaper.Quantum.SelectedOriginalSubsource
import ExtendibilityPaper.Quantum.MicroRecipeAmbient
import ExtendibilityPaper.Quantum.SourceSubannulusCopyGeometry

/-! Concrete source embeddings of the full completed readouts into the genuine
working completion of the compatible host. No quantum state is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry
open Geometry Geometry.SmoothDiskEmbedding Geometry.WorkingCollar TameStateFamily ImmersedConstraints SmoothDiskCompletedSource SmoothDiskCompletedSourceCopies
universe u
variable {d : ℕ} [NeZero d] (H : AmbientSpinSystem.{0,u} (Ambient d))
  (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b) (hbQ : b<regularCompatibleTameRadius d a)
include ha haR in
private theorem half_bound : a≤R/2 := by linarith
include ha hbQ in
omit [NeZero d] in
private theorem readout_width : b<a/512 := by
  have hh := regularCompatibleTameRadius_le_scale d a
  have hp := regularCompatibleTameRadius_pos d ha
  linarith
local notation "ha₂" => half_bound ha haR
local notation "hbr" => readout_width ha hbQ
local notation "host" => F.regularCompatibleHostPoint i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
local notation "eU" => completedUpperSourceEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ
local notation "eD" => completedLowerSourceEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ
local notation "pU" => F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin
local notation "pD" => F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin

/-- The actual completed upper inclusion sends every original source
point into the original host, including the outer boundary. -/
theorem completedUpper_visible :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
    (eU).map '' visibleRegion (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b ⊆ visibleRegion (F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).boundary b := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  rw [mem_visibleRegion]
  change radialBallDepth F.outerBallCenter (L+0)
    ((pU).completedMap b (original (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b x))=0
  rw [(pU).completedMap_original]
  have hx : dist x.val F.outerBallCenter≤L :=
    (F.smoothedUpperReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover x).property.1
  change min 0 (L+0-dist x.val F.outerBallCenter)=0
  exact min_eq_left (by linarith)

def originalUpperEmbedding :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
    SourceEmbedding (originalSource H (pU)) (originalSource H (host)) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  exact SelectedOriginalSubsource.embedding (eU) (completedUpper_visible H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ)

/-- The actual completed lower inclusion sends every original source
point into the original host, including the outer boundary. -/
theorem completedLower_visible :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
    (eD).map '' visibleRegion (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b ⊆ visibleRegion (F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).boundary b := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  rw [mem_visibleRegion]
  change radialBallDepth F.outerBallCenter (L+0)
    ((pD).completedMap b (original (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b x))=0
  rw [(pD).completedMap_original]
  have hx : dist x.val F.outerBallCenter≤L :=
    (F.smoothedLowerReadoutHomeomorph i htame hΓ ha haR hL hdepth hcover x).property.1
  change min 0 (L+0-dist x.val F.outerBallCenter)=0
  exact min_eq_left (by linarith)

def originalLowerEmbedding :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
    SourceEmbedding (originalSource H (pD)) (originalSource H (host)) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  exact SelectedOriginalSubsource.embedding (eD) (completedLower_visible H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ)

local notation "oU" => originalUpperEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ
local notation "oD" => originalLowerEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ
/-- Literal site copies in the actual completed host. The only finite-window
hypothesis locates its sites in the chosen outer ball. -/
def copyGeometry (hq : Bornology.IsBounded (F.configuration i a).support)
    (W : Finset H.Site) (hW : ∀j∈W, H.position j∈closedBall F.outerBallCenter L) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
    SourceFiniteRecovery.CopyGeometry H (originalSource H host)
      ((F.configuration i a).ambientConfiguration H hq) W := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  have hX : (F.configuration i a).support⊆closedBall F.outerBallCenter L := by
    simpa only [add_zero] using
      F.configuration_support_subset_regularCompatibleOuterBall i ha hcover hmargin (b:=0) le_rfl
  have hU : ∀j∈(W\((F.configuration i a).ambientConfiguration H hq).support) ∪
      (((F.configuration i a).ambientConfiguration H hq).B ∪ ((F.configuration i a).ambientConfiguration H hq).C),
      H.position j∈(originalSource H (pU)).map '' univ := by
    intro j hj
    have hj' : H.position j∈(closedBall F.outerBallCenter L\(F.configuration i a).support) ∪
        (F.configuration i a).B ∪ (F.configuration i a).C := by
      simp only [Finset.mem_union,Finset.mem_sdiff,Geometry.MicroRecipe.Configuration.ambientConfiguration_support,
        H.mem_regionSites,Geometry.MicroRecipe.Configuration.mem_ambientConfiguration_B,
        Geometry.MicroRecipe.Configuration.mem_ambientConfiguration_C] at hj
      rcases hj with hj | hj | hj
      · exact Or.inl (Or.inl ⟨hW j hj.1,hj.2⟩)
      · exact Or.inl (Or.inr hj)
      · exact Or.inr hj
    have hz := F.lower_readout_subset_smoothed i (closedBall F.outerBallCenter L) ha hX hj'
    rw [image_univ]
    change H.position j∈range (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).map
    rw [F.smoothedUpperReadoutImmersion_range i htame hΓ ha haR hL hdepth hcover]
    exact hz
  have hD : ∀j∈(W\((F.configuration i a).ambientConfiguration H hq).support) ∪
      (((F.configuration i a).ambientConfiguration H hq).C ∪ ((F.configuration i a).ambientConfiguration H hq).D),
      H.position j∈(originalSource H (pD)).map '' univ := by
    intro j hj
    have hj' : H.position j∈(closedBall F.outerBallCenter L\(F.configuration i a).support) ∪
        (F.configuration i a).D ∪ (F.configuration i a).C := by
      simp only [Finset.mem_union,Finset.mem_sdiff,Geometry.MicroRecipe.Configuration.ambientConfiguration_support,
        H.mem_regionSites,Geometry.MicroRecipe.Configuration.mem_ambientConfiguration_D,
        Geometry.MicroRecipe.Configuration.mem_ambientConfiguration_C] at hj
      rcases hj with hj | hj | hj
      · exact Or.inl (Or.inl ⟨hW j hj.1,hj.2⟩)
      · exact Or.inr hj
      · exact Or.inl (Or.inr hj)
    have hz := F.upper_readout_subset_smoothed i (closedBall F.outerBallCenter L) ha hX hj'
    rw [image_univ]
    change H.position j∈range (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).map
    rw [F.smoothedLowerReadoutImmersion_range i htame hΓ ha haR hL hdepth hcover]
    exact hz
  apply SourceSubannulusCopyGeometry.ofEmbeddings (oU) (oD)
    (show Function.Injective (originalSource H (pU)).map from Subtype.val_injective)
    (show Function.Injective (originalSource H (pD)).map from Subtype.val_injective)
    _ W hU hD
  · intro j hj u v hu hv
    apply congrArg (fun z : Completion (F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).boundary b=>z.val.1)
    apply completed_sources_eq_on_G H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ
      (original (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b u) (original (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b v)
    · rw [(pU).completedMap_original,(pD).completedMap_original]
      exact hu.trans hv.symm
    · rw [(pU).completedMap_original]
      rw [show (pU).f.map u=H.position j from hu]
      simp only [Finset.mem_sdiff,Geometry.MicroRecipe.Configuration.ambientConfiguration_support,H.mem_regionSites] at hj
      exact ⟨(closedBall_subset_closedBall (by linarith)) (hW j hj.1),hj.2⟩
  · intro j hj u v hu hv he
    apply completed_sources_ne_on_C H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ
      (original (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b u) (original (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b v)
    · rw [(pU).completedMap_original,(pD).completedMap_original]
      exact hu.trans hv.symm
    · rw [(pU).completedMap_original]
      rw [show (pU).f.map u=H.position j from hu]
      exact (Geometry.MicroRecipe.Configuration.mem_ambientConfiguration_C _ H hq j).mp hj
    · calc
        (eU).map (original (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b u)=
            original (F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).boundary b ((oU).map u) :=
          (SelectedOriginalSubsource.original_originalMap (eU) (completedUpper_visible H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ) u).symm
        _ = original (F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).boundary b ((oD).map v) := congrArg _ he
        _ = (eD).map (original (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b v) :=
          SelectedOriginalSubsource.original_originalMap (eD) (completedLower_visible H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ) v

/-- The left copy uses the actual original readout domain. -/
theorem copyGeometry_leftDomain (hq : Bornology.IsBounded (F.configuration i a).support)
    (W : Finset H.Site) (hW : ∀j∈W,H.position j∈closedBall F.outerBallCenter L) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
    (copyGeometry H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ hq W hW).leftDomain=(originalSource H (pU)).map '' univ := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  rfl

/-- Pointwise identification with the actual selected original-source inclusion. -/
theorem copyGeometry_left_copy (hq : Bornology.IsBounded (F.configuration i a).support)
    (W : Finset H.Site) (hW : ∀j∈W,H.position j∈closedBall F.outerBallCenter L) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
    ∀ (x : F.SmoothedUpperReadoutSource i a ha L)
      (y : (copyGeometry H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ hq W hW).leftDomain),
      (pU).f.map x=y.val →
      (oU).map x=(copyGeometry H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ hq W hW).leftMap y := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  intro x y hx
  exact SourceSubannulusCopyGeometry.copyMap_eq_of_physical (oU)
    (show Function.Injective (originalSource H (pU)).map from Subtype.val_injective) x y hx

/-- The right copy uses the actual original readout domain. -/
theorem copyGeometry_rightDomain (hq : Bornology.IsBounded (F.configuration i a).support)
    (W : Finset H.Site) (hW : ∀j∈W,H.position j∈closedBall F.outerBallCenter L) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
    (copyGeometry H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ hq W hW).rightDomain=(originalSource H (pD)).map '' univ := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  rfl

/-- Pointwise identification with the actual selected original-source inclusion. -/
theorem copyGeometry_right_copy (hq : Bornology.IsBounded (F.configuration i a).support)
    (W : Finset H.Site) (hW : ∀j∈W,H.position j∈closedBall F.outerBallCenter L) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
    letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
    ∀ (x : F.SmoothedLowerReadoutSource i a ha L)
      (y : (copyGeometry H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ hq W hW).rightDomain),
      (pD).f.map x=y.val →
      (oD).map x=(copyGeometry H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ hq W hW).rightMap y := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadout_boundary_isManifold i htame hΓ ha haR hL hdepth hcover
  letI := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  intro x y hx
  exact SourceSubannulusCopyGeometry.copyMap_eq_of_physical (oD)
    (show Function.Injective (originalSource H (pD)).map from Subtype.val_injective) x y hx

end ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.completedUpper_visible,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.completedLower_visible,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.originalUpperEmbedding,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.originalLowerEmbedding,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.copyGeometry,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.copyGeometry_leftDomain,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.copyGeometry_rightDomain,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.copyGeometry_left_copy,
      ``ExtendibilityPaper.SmoothDiskOriginalSourceCopyGeometry.copyGeometry_right_copy] do
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
