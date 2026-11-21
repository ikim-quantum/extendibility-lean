import ExtendibilityPaper.Quantum.SmoothDiskCompletedSourceCopies
import ExtendibilityPaper.Quantum.MicroRecipeAmbient
import ExtendibilityPaper.Quantum.SourceSubannulusCopyGeometry

/-! Concrete source embeddings of the full completed readouts into the genuine
working completion of the compatible host. No quantum state is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SmoothDiskSourceCopyGeometry
open Geometry Geometry.SmoothDiskEmbedding TameStateFamily ImmersedConstraints SmoothDiskCompletedSource SmoothDiskCompletedSourceCopies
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
    SourceFiniteRecovery.CopyGeometry H (workingSource H host b hb hbQ)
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
      H.position j∈(workingSource H (pU) b hb hbr).map '' univ := by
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
    change H.position j∈range ((pU).completedMap b)
    rw [F.smoothedUpperReadoutPoint_completedMap_range i htame hΓ ha haR hL hdepth hcover hmargin hb hbr]
    exact self_subset_cthickening _ hz
  have hD : ∀j∈(W\((F.configuration i a).ambientConfiguration H hq).support) ∪
      (((F.configuration i a).ambientConfiguration H hq).C ∪ ((F.configuration i a).ambientConfiguration H hq).D),
      H.position j∈(workingSource H (pD) b hb hbr).map '' univ := by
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
    change H.position j∈range ((pD).completedMap b)
    rw [F.smoothedLowerReadoutPoint_completedMap_range i htame hΓ ha haR hL hdepth hcover hmargin hb hbr]
    exact self_subset_cthickening _ hz
  apply SourceSubannulusCopyGeometry.ofEmbeddings (eU) (eD)
    (F.smoothedUpperReadoutPoint_completedMap_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover hmargin hb hbr).injective
    (F.smoothedLowerReadoutPoint_completedMap_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover hmargin hb hbr).injective
    _ W hU hD
  · intro j hj u v hu hv
    apply completed_sources_eq_on_G H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ u v (hu.trans hv.symm)
    change (pU).completedMap b u=H.position j at hu
    rw [hu]
    simp only [Finset.mem_sdiff,Geometry.MicroRecipe.Configuration.ambientConfiguration_support,H.mem_regionSites] at hj
    exact ⟨(closedBall_subset_closedBall (by linarith)) (hW j hj.1),hj.2⟩
  · intro j hj u v hu hv
    apply completed_sources_ne_on_C H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ u v (hu.trans hv.symm)
    change (pU).completedMap b u=H.position j at hu
    rw [hu]
    exact (Geometry.MicroRecipe.Configuration.mem_ambientConfiguration_C _ H hq j).mp hj

end ExtendibilityPaper.SmoothDiskSourceCopyGeometry
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.SmoothDiskSourceCopyGeometry.copyGeometry
  unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
  for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
