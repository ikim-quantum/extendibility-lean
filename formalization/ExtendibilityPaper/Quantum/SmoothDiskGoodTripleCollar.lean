import ExtendibilityPaper.Quantum.SmoothDiskOriginalSourceCopyGeometry
import ExtendibilityPaper.Quantum.PhysicalFixedCollarSubsource
import ExtendibilityPaper.Geometry.SmoothDiskReadoutReferenceScale
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostReference

/-! Exact occurrence identities for the full closed common-scale collars of
both actual smoothed readouts inside the original compatible host. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SmoothDiskGoodTripleCollar
open Geometry Geometry.SmoothDiskEmbedding Geometry.WorkingCollar Geometry.TameRelative
open TameStateFamily ImmersedConstraints SmoothDiskCompletedSource SmoothDiskOriginalSourceCopyGeometry
universe u

private theorem image_eq_of_physical_image {X Y Z : Type*} (f : X → Y) (g : Y → Z)
    (S : Set X) (T : Set Y) (W : Set Z) (hg : InjOn g (g ⁻¹' W))
    (hS : (g ∘ f) '' S = W) (hT : g '' T = W) : f '' S = T := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have hw : g (f x) ∈ W := hS ▸ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := hT.symm ▸ hw
    exact hg (hT ▸ ⟨y,hy,rfl⟩) hw he ▸ hy
  · intro y hy
    have hw : g y ∈ W := hT ▸ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,he⟩ := hS.symm ▸ hw
    exact ⟨x,hx,hg (hS ▸ ⟨x,hx,rfl⟩) hw he⟩

variable {d : ℕ} [NeZero d] (H : AmbientSpinSystem.{0,u} (Ambient d))
  (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b) (hbQ : b<regularCompatibleTameRadius d a)
include ha haR in
private theorem half_bound : a≤R/2 := by linarith
local notation "ha₂" => half_bound ha haR
local notation "Q" => regularCompatibleTameRadius d a
local notation "host" => F.regularCompatibleHostPoint i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
local notation "FX" => F.regularCompatibleHostReference i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+0)) a ha
local notation "shell" => Set.ofPred (fun x : Ambient d => L-Q≤dist x F.outerBallCenter ∧ dist x F.outerBallCenter≤L)

include ha hcover hmargin in
private theorem shell_subset_exterior : shell ⊆ F.imageᶜ := by
  intro x hx hxi
  have hh := hcover (self_subset_thickening (by positivity : 0<2*a) F.image hxi)
  change dist x F.outerBallCenter<L-depth at hh
  have hQ := regularCompatibleTameRadius_le_scale d a
  linarith [hx.1]

include hcover hmargin in
private theorem physical_injOn_shell : InjOn P (P ⁻¹' shell) := by
  exact DoubledCompactSource.physical_injOn_window
    (fun x hx => ⟨hx.1,fun hi => shell_subset_exterior F ha hcover hmargin hx.2 (interior_subset hi)⟩)

/-- The actual upper readout selects precisely the original host's complete
closed fixed collar, including its maximum-depth endpoint. -/
theorem upper_hostCollar :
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
    let FY := F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
    PhysicalFixedCollarSubsource.hostCollar (ha:=hb) (haR:=hbQ) FY (Region.basePoint FY)
      (completedUpperSourceEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ) =
      original (host).f.boundary b '' (FX).collar.region := by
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
  let FY := F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
  let e := completedUpperSourceEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ
  have hv := completedUpper_visible H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ
  let o := SelectedOriginalSubsource.embedding e hv
  have hreg : (Region.collar FY (Region.basePoint FY)).region = FY.collar.region := by
    exact congrArg ClosedFixedNormalCollar.region (Subsingleton.elim _ _)
  have hsource : (P ∘ o.map) '' FY.collar.region = shell := by
    have he : P ∘ o.map = (fun x : F.SmoothedUpperReadoutSource i a ha L => x.val) := by
      funext x
      exact o.physical x
    rw [he]
    exact F.smoothedUpperReadoutReferenceCommonScale_region_image i htame hΓ ha haR hL hdepth hcover hmargin
  have htarget : P '' (FX).collar.region = shell := by
    refine (F.regularCompatibleHostReference_region_image
      i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).trans ?_
    ext x
    simp only [add_zero]
  have ho : o.map '' FY.collar.region = (FX).collar.region :=
    image_eq_of_physical_image o.map P _ _ shell
      (physical_injOn_shell F i ha hcover hmargin) hsource htarget
  change e.map '' (original _ b '' (Region.collar FY (Region.basePoint FY)).region) = _
  rw [hreg,←ho,image_image,image_image]
  congr 1
  funext x
  exact (SelectedOriginalSubsource.original_originalMap e hv x).symm

/-- The actual lower readout selects precisely the original host's complete
closed fixed collar, including its maximum-depth endpoint. -/
theorem lower_hostCollar :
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
    let FY := F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
    PhysicalFixedCollarSubsource.hostCollar (ha:=hb) (haR:=hbQ) FY (Region.basePoint FY)
      (completedLowerSourceEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ) =
      original (host).f.boundary b '' (FX).collar.region := by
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
  let FY := F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin
  let e := completedLowerSourceEmbedding H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ
  have hv := completedLower_visible H F i htame hΓ ha haR hL hdepth hcover hmargin hb hbQ
  let o := SelectedOriginalSubsource.embedding e hv
  have hreg : (Region.collar FY (Region.basePoint FY)).region = FY.collar.region := by
    exact congrArg ClosedFixedNormalCollar.region (Subsingleton.elim _ _)
  have hsource : (P ∘ o.map) '' FY.collar.region = shell := by
    have he : P ∘ o.map = (fun x : F.SmoothedLowerReadoutSource i a ha L => x.val) := by
      funext x
      exact o.physical x
    rw [he]
    exact F.smoothedLowerReadoutReferenceCommonScale_region_image i htame hΓ ha haR hL hdepth hcover hmargin
  have htarget : P '' (FX).collar.region = shell := by
    refine (F.regularCompatibleHostReference_region_image
      i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl).trans ?_
    ext x
    simp only [add_zero]
  have ho : o.map '' FY.collar.region = (FX).collar.region :=
    image_eq_of_physical_image o.map P _ _ shell
      (physical_injOn_shell F i ha hcover hmargin) hsource htarget
  change e.map '' (original _ b '' (Region.collar FY (Region.basePoint FY)).region) = _
  rw [hreg,←ho,image_image,image_image]
  congr 1
  funext x
  exact (SelectedOriginalSubsource.original_originalMap e hv x).symm

end ExtendibilityPaper.SmoothDiskGoodTripleCollar
open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.SmoothDiskGoodTripleCollar.upper_hostCollar,
    ``ExtendibilityPaper.SmoothDiskGoodTripleCollar.lower_hostCollar] do
    unless (← getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
