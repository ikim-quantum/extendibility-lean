import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleSeparatedFlaps
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostMotion

/-!
# A constructed regular deformation of the original host to an embedding

Finite interior bump motions separate the actual filled flaps. Their smooth
descent retains the original source and boundary at every time, starts at
the original immersion, fixes the exterior of the disk, and ends at an
embedded region. This does not yet identify the terminal hole as a ball.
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

/-- The raw geometric hypotheses construct a regular smooth deformation
with the original source, its full boundary parametrization, and an embedded
endpoint. Every occurrence outside the original disk is fixed throughout. -/
theorem exists_regularCompatibleHostFlapDeformation :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ∃ g : ℝ → ImmersedRegion d H N,
      (∀ t, (g t).boundary=(I).boundary) ∧
      ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ×H => (g z.1).map z.2) ∧
      g 0=I ∧
      IsClosedEmbedding (g 1).map ∧
      ∀ t x, P x∉F.image → (g t).map x=P x := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  have hne := F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb
  obtain ⟨p,q,hps,hqs,hzero,hfix,hend⟩ :=
    F.exists_regularCompatibleSeparatedFlapMotions i ha
      (closedBall F.outerBallCenter (L+b)) (isCompact_closedBall _ _) hne
  have hp : ∀ t x, x∉F.image → p t x=x :=
    fun t x hx => (hfix t x (fun hi => hx (interior_subset hi))).1
  have hq : ∀ t x, x∉F.image → q t x=x :=
    fun t x hx => (hfix t x (fun hi => hx (interior_subset hi))).2
  let g := F.regularCompatibleHostMotionImmersion i ha htame hΓ haR hL hcover hmargin hb p q hp hq hps hqs
  refine ⟨g,fun _ => rfl,?_,?_,hend,?_⟩
  · exact F.contMDiff_regularCompatibleHostMotion i ha htame hΓ haR hL hcover hmargin hb p q hp hq hps hqs
  · exact F.regularCompatibleHostMotionImmersion_zero i ha htame hΓ haR hL hcover hmargin hb p q hp hq hps hqs hzero
  · exact F.regularCompatibleHostMotion_fixed i ha _ isClosed_closedBall hne p q hp hq

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHostFlapDeformation do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Actual host flap deformation depends on forbidden axiom {ax}"
