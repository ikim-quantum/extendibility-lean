import ExtendibilityPaper.Geometry.SmoothDiskNativeHostPathExistence
import ExtendibilityPaper.Geometry.TameRelativePathWorkingScale
import ExtendibilityPaper.MainReadoutAllOuterRecovery
import ExtendibilityPaper.MainLargeSmoothScales
import ExtendibilityPaper.Quantum.SmoothDiskGoodTripleRecovery

/-! # One finite guard for a tame embedded-disk recipe

The actual host deformation and both readout recoveries are constructed
from the boundary and equator hypotheses. One enclosing window and data
guard are fixed before either microscopic radius, the spin system, or the
finite density. Recovery concerns the original full configuration marginal.
The disk interior is defined as the interior of the embedded disk image.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open MicroRecipe TameRelative TameParameterSpace WorkingCollar
universe u
variable {d : ℕ} [NeZero d]
variable (F : SmoothDiskEmbedding d) (i : Fin d) {R a : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4)

include htame hΓ ha haR in
/-- A single geometric guard suffices at every later allowed microscopic
scale, for every finite source density satisfying microscopic extendibility.
No recovery channel, deformation, or endpoint embedding is assumed. -/
theorem exists_recovery_guard :
    ∃ G : ℝ, 0<G ∧ ∃ hsupport : (F.configuration i a).support⊆closedBall 0 G,
      ∀ (r : ℝ) (_hr : 0<r)
        (_hscale : r≤(MainScales.constants d).macroscopic*regularCompatibleTameRadius d a)
        (micro : ℝ) (_hmicro : 0<micro)
        (_hsmall : micro≤(MainScales.constants d).microscopic*r)
        (H : AmbientSpinSystem.{0,u} (Ambient d))
        (U : Set (Ambient d)) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
        FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r) →
        ((F.configuration i a).ambientConfiguration H
          (hU.subset (hsupport.trans hguard))).Extendible H.siteBasis
          (FiniteSource.reference hU σ (F.configuration i a) (hsupport.trans hguard)) := by
  have ha₂ : a≤R/2 := by linarith
  obtain ⟨depth,hmargin,hhost⟩ := F.exists_nativeHostEmbeddedPath i htame hΓ ha ha₂
  have hdepth : 0≤depth := by linarith
  obtain ⟨T,_hT,hreadout⟩ :=
    F.exists_all_outer_guarded_readout_recovery.{u,u} i htame hΓ ha haR depth hdepth hmargin
  obtain ⟨L,hL,hTL,hcover,hpath⟩ := hhost T
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.compactSpace_regularCompatibleHost i (isCompact_closedBall F.outerBallCenter (L+0)) ha
  obtain ⟨v,γ,_hfixed,hemb,hX,GH,hGH,hbuffer⟩ := hpath
  obtain ⟨GY,_hL',hGY,_hdepthL,_hcover',hwindow,hrecover⟩ := hreadout L hTL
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
  let G := max GH GY
  have hGHG : closedBall (0 : Ambient d) GH⊆closedBall 0 G :=
    closedBall_subset_closedBall (le_max_left _ _)
  have hGYG : closedBall (0 : Ambient d) GY⊆closedBall 0 G :=
    closedBall_subset_closedBall (le_max_right _ _)
  have hsupport := (SmoothDiskGoodTripleRecovery.support_subset_window F i ha hcover hmargin).trans
    (hwindow.trans hGYG)
  refine ⟨G,hGH.trans_le (le_max_left _ _),hsupport,?_⟩
  intro r hr hscale micro hmicro hsmall H U hU hguard σ hσ
  have hhostU : ∀t,(γ t).val.HasDataBuffer U (regularCompatibleTameRadius d a/2) :=
    fun t => (hbuffer t).mono (hGHG.trans hguard)
  let FX := F.regularCompatibleHostReference i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  obtain ⟨hbase,qX,δ,_hq,_hδ,_hinj,hW,hWV⟩ :=
    FX.exists_workingScalePath γ hhostU hr
      (MainScales.constants_transport_bound hr hscale) hemb (hX _ le_rfl)
  obtain ⟨hrecU,hrecD⟩ := hrecover H U hU σ r hr hscale micro hmicro hsmall
    (hGYG.trans hguard) hσ
  exact SmoothDiskGoodTripleRecovery.extendible_of_annulus_path H F i htame hΓ ha haR
    hL hdepth hcover hmargin hr hscale hU σ (hwindow.trans (hGYG.trans hguard))
    hmicro hsmall (hσ.ofFiniteState (regularCompatibleTameRadius d a))
    hbase qX δ hW hWV hrecU hrecD

include htame hΓ ha in
/-- The finite-guard theorem in the summary's dimension-only thickness and
reach scales. The guard still precedes both microscopic radii and all data. -/
theorem exists_recovery_guard_at_scales
    (hreach : MainLargeSmoothScales.reachMultiplier d*a≤R) :
    ∃ G : ℝ, 0<G ∧ ∃ hsupport : (F.configuration i a).support⊆closedBall 0 G,
      ∀ (r micro : ℝ) (_hr : 0<r) (_hmicro : 0<micro)
        (_hsmall : micro≤MainLargeSmoothScales.microscopic d*r)
        (_hthick : MainLargeSmoothScales.thicknessMultiplier d*r≤a)
        (H : AmbientSpinSystem.{0,u} (Ambient d))
        (U : Set (Ambient d)) (hU : Bornology.IsBounded U)
        (hguard : closedBall 0 G⊆U) (σ : H.RegionState U hU),
        FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r) →
        ((F.configuration i a).ambientConfiguration H
          (hU.subset (hsupport.trans hguard))).Extendible H.siteBasis
          (FiniteSource.reference hU σ (F.configuration i a) (hsupport.trans hguard)) := by
  obtain ⟨G,hG,hsupport,hrec⟩ := F.exists_recovery_guard i htame hΓ ha
    (MainLargeSmoothScales.thickness_le_quarter hreach)
  refine ⟨G,hG,hsupport,?_⟩
  intro r micro hr hmicro hsmall hthick
  exact hrec r hr (MainLargeSmoothScales.macroscopic_bound hr hthick) micro hmicro hsmall

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_recovery_guard,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_recovery_guard_at_scales] do
    unless (←getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
