import ExtendibilityPaper.Quantum.SourceGoodTripleAnnulusRecovery
import ExtendibilityPaper.Quantum.SmoothDiskGoodTripleReadoutGeometry

/-! # Recovery for the literal smoothed-disk good triple

The host and both readouts are the actual native constructions. Source
embeddings, complete fixed collars, physical window bounds, copy maps and
all label coverage are derived. The remaining inputs are the actual
buffered host path and the two readout recovery theorems.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SmoothDiskGoodTripleRecovery
open Geometry Geometry.SmoothDiskEmbedding Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints FiniteSystem
universe u
variable {d : ℕ} [NeZero d] (H : AmbientSpinSystem.{0,u} (Ambient d))
  (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth r micro : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/4)
  (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hr : 0<r)
  (hscale : r≤(MainScales.constants d).macroscopic*regularCompatibleTameRadius d a)

include ha haR in
private theorem half_bound : a≤R/2 := by linarith

include ha hcover hmargin in
theorem support_subset_window :
    (F.configuration i a).support ⊆ closedBall F.outerBallCenter L := by
  simpa only [add_zero] using
    F.configuration_support_subset_regularCompatibleOuterBall i ha hcover hmargin (b:=0) le_rfl

include ha hcover hmargin in
theorem supportBounded : Bornology.IsBounded (F.configuration i a).support :=
  isBounded_closedBall.subset (support_subset_window F i ha hcover hmargin)

local notation "ha₂" => half_bound ha haR
local notation "Q" => regularCompatibleTameRadius d a
local notation "hw" => MainScales.constants_working_width_lt hr hscale
local notation "hrQ" => MainScales.constants_reference_le_data hr hscale
local notation "FX" => F.regularCompatibleHostReference i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
local notation "FU" => F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
local notation "FD" => F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
local notation "hq" => supportBounded F i ha hcover hmargin
local notation "cfg" => Geometry.MicroRecipe.Configuration.ambientConfiguration (F.configuration i a) H hq
variable {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
  (hVU : closedBall F.outerBallCenter L⊆U)
  (hmicro : 0<micro)
  (hsmall : micro≤(MainScales.constants d).microscopic*r)
  (hdata : Geometry.MicroRecipe.Admission.IsReferenceExtendible
    (BallDataOn.ofFiniteState (R:=regularCompatibleTameRadius d a) hU σ)
    (Geometry.MicroRecipe.standardScheduledConfigurations d micro r))

set_option maxHeartbeats 1000000 in
include htame hΓ haR hL hdepth hr hscale hmicro hsmall hdata in
/-- Extendibility of the unchanged original finite reference, with all
geometric good-triple inputs instantiated by the smoothed disk. -/
theorem extendible_of_annulus_path :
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
    ∀ (hbuffer : (Region.basePoint (FX)).val.HasDataBuffer U (8*r))
      (qX : BufferedRegion (FX) (8*r) U)
      (γ : Path (⟨Region.basePoint (FX),hbuffer⟩ : BufferedRegion (FX) (8*r) U) qX),
      InjOn (workingSource H qX.val.val (8*r) (by positivity) hw).map
        (selectedWitnessRegion (FX).base.f.boundary (8*r)
          (F.regularCompatibleHostOuterComponent i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) (2*r)) →
      (workingSource H qX.val.val (8*r) (by positivity) hw).map ''
        selectedWitnessRegion (FX).base.f.boundary (8*r)
          (F.regularCompatibleHostOuterComponent i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) (2*r)
          ⊆ closedBall F.outerBallCenter L →
      TameRelativeStateFamily.HasFixedCollarRecovery.{u,u} (FU)
        (BallDataOn.ofFiniteState (R:=regularCompatibleTameRadius d a) hU σ) hr hw hrQ →
      TameRelativeStateFamily.HasFixedCollarRecovery.{u,u} (FD)
        (BallDataOn.ofFiniteState (R:=regularCompatibleTameRadius d a) hU σ) hr hw hrQ →
      (cfg).Extendible H.siteBasis
        ((cfg).reference H.siteBasis
          ((F.configuration i a).ambientConfiguration_support_subset H hq hU
            ((support_subset_window F i ha hcover hmargin).trans hVU)) σ) := by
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
  intro hbuffer qX γ hW hWV hrecU hrecD
  let hV := isBounded_closedBall (x:=F.outerBallCenter) (r:=L)
  let W := H.regionSites (closedBall F.outerBallCenter L) hV
  have hlabels : ∀j∈W,H.position j∈closedBall F.outerBallCenter L := by
    intro j hj
    exact (H.mem_regionSites _ hV j).mp hj
  let g := SmoothDiskOriginalSourceCopyGeometry.copyGeometry H F i htame hΓ ha haR
    hL hdepth hcover hmargin (by positivity : 0≤8*r) hw hq W hlabels
  let EU := SmoothDiskGoodTripleReadoutGeometry.upperGeometry H F i htame hΓ ha haR
    hL hdepth hcover hmargin hr hscale
  let ED := SmoothDiskGoodTripleReadoutGeometry.lowerGeometry H F i htame hΓ ha haR
    hL hdepth hcover hmargin hr hscale
  have hs : (cfg).support⊆W :=
    (F.configuration i a).ambientConfiguration_support_subset H hq hV
      (support_subset_window F i ha hcover hmargin)
  apply SourceGoodTripleRecovery.extendible_of_annulus_path H (FX) (FU) (FD) hr
    hU σ hV hVU hmicro hsmall hscale hdata γ hW hWV EU ED hrecU hrecD
    (cfg) g hs
  · intro j hj
    change H.position j∈(originalSource H
      (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin)).map '' univ
    rw [←SmoothDiskOriginalSourceCopyGeometry.copyGeometry_leftDomain H F i htame hΓ ha haR
      hL hdepth hcover hmargin (by positivity : 0≤8*r) hw hq W hlabels]
    exact g.left j hj
  · intro j hj
    change H.position j∈(originalSource H
      (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin)).map '' univ
    rw [←SmoothDiskOriginalSourceCopyGeometry.copyGeometry_rightDomain H F i htame hΓ ha haR
      hL hdepth hcover hmargin (by positivity : 0≤8*r) hw hq W hlabels]
    exact g.right j hj
  · intro j x hx
    exact SmoothDiskOriginalSourceCopyGeometry.copyGeometry_left_copy H F i htame hΓ ha haR
      hL hdepth hcover hmargin (by positivity : 0≤8*r) hw hq W hlabels
      x ⟨H.position j.val,g.left j.val j.property⟩ hx
  · intro j x hx
    exact SmoothDiskOriginalSourceCopyGeometry.copyGeometry_right_copy H F i htame hΓ ha haR
      hL hdepth hcover hmargin (by positivity : 0≤8*r) hw hq W hlabels
      x ⟨H.position j.val,g.right j.val j.property⟩ hx


set_option maxHeartbeats 1000000 in
include htame hΓ haR hL hdepth hr hscale hmicro hsmall hdata in
/-- The actual recovery channel has precisely the original configuration's
input and output factors and the original larger-domain reference density. -/
theorem exists_recovery_of_annulus_path :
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
    ∀ (hbuffer : (Region.basePoint (FX)).val.HasDataBuffer U (8*r))
      (qX : BufferedRegion (FX) (8*r) U)
      (γ : Path (⟨Region.basePoint (FX),hbuffer⟩ : BufferedRegion (FX) (8*r) U) qX),
      InjOn (workingSource H qX.val.val (8*r) (by positivity) hw).map
        (selectedWitnessRegion (FX).base.f.boundary (8*r)
          (F.regularCompatibleHostOuterComponent i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) (2*r)) →
      (workingSource H qX.val.val (8*r) (by positivity) hw).map ''
        selectedWitnessRegion (FX).base.f.boundary (8*r)
          (F.regularCompatibleHostOuterComponent i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl) (2*r)
          ⊆ closedBall F.outerBallCenter L →
      TameRelativeStateFamily.HasFixedCollarRecovery.{u,u} (FU)
        (BallDataOn.ofFiniteState (R:=regularCompatibleTameRadius d a) hU σ) hr hw hrQ →
      TameRelativeStateFamily.HasFixedCollarRecovery.{u,u} (FD)
        (BallDataOn.ofFiniteState (R:=regularCompatibleTameRadius d a) hU σ) hr hw hrQ →
      ∃ Φ : QChannel (Basis H.siteBasis (cfg).input) (Basis H.siteBasis (cfg).output),
        RecoveryFor
          ((cfg).reference H.siteBasis
            ((F.configuration i a).ambientConfiguration_support_subset H hq hU
              ((support_subset_window F i ha hcover hmargin).trans hVU)) σ)
          ((cfg).inputReadout H.siteBasis) ((cfg).outputReadout H.siteBasis) Φ := by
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
  exact extendible_of_annulus_path H F i htame hΓ ha haR hL hdepth hcover hmargin
    hr hscale hU σ hVU hmicro hsmall hdata

end ExtendibilityPaper.SmoothDiskGoodTripleRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SmoothDiskGoodTripleRecovery.support_subset_window,
      ``ExtendibilityPaper.SmoothDiskGoodTripleRecovery.supportBounded,
      ``ExtendibilityPaper.SmoothDiskGoodTripleRecovery.extendible_of_annulus_path,
      ``ExtendibilityPaper.SmoothDiskGoodTripleRecovery.exists_recovery_of_annulus_path] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
