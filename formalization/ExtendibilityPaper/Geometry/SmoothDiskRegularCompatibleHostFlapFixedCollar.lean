import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostFlapDeformation
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostReference

/-!
# The actual flap deformation fixes the whole closed reference collar

The reference collar has its full proved dimension-dependent radius,
including the endpoint. Its exact spherical-shell image lies outside the
original disk, where every constructed flap motion is the identity.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "I" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb
local notation "ref" => F.regularCompatibleHostReference i htame hΓ ha haR hL hcover hmargin hb

/-- The full closed reference collar lies in the fixed exterior, including
the source points at the maximum collar depth. -/
theorem regularCompatibleHostReference_region_exterior :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (ref).collar.region⊆{x : H | P x∉F.image} := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  intro x hx hK
  have hs : L+b-regularCompatibleTameRadius d a≤dist (P x) F.outerBallCenter := by
    have hh : P x∈P '' (ref).collar.region := ⟨x,hx,rfl⟩
    rw [F.regularCompatibleHostReference_region_image i htame hΓ ha haR hL hcover hmargin hb] at hh
    exact hh.1
  have hd := hcover (self_subset_thickening (by positivity : 0<2*a) F.image hK)
  change dist (P x) F.outerBallCenter<L-depth at hd
  have hr := regularCompatibleTameRadius_le_scale d a
  linarith

/-- The actual regular deformation fixes the entire original closed
reference collar and starts at the identical original immersion. -/
theorem exists_regularCompatibleHostFlapDeformation_fixedCollar :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ∃ g : ℝ → ImmersedRegion d H N,
      (∀ t, (g t).boundary=(I).boundary) ∧
      ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ×H => (g z.1).map z.2) ∧
      g 0=I ∧ IsClosedEmbedding (g 1).map ∧
      ∀ t, EqOn (g t).map (I).map (ref).collar.region := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  obtain ⟨g,hboundary,hsmooth,hzero,hend,hfixed⟩ :=
    F.exists_regularCompatibleHostFlapDeformation i htame hΓ ha haR hL hcover hmargin hb
  exact ⟨g,hboundary,hsmooth,hzero,hend,fun t x hx =>
    hfixed t x (F.regularCompatibleHostReference_region_exterior i htame hΓ ha haR hL hcover hmargin hb hx)⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostReference_region_exterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHostFlapDeformation_fixedCollar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
