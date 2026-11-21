import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleAmbientReparametrization
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostConfinedPlacement
import ExtendibilityPaper.Geometry.TameOuterEnlargement
import ExtendibilityPaper.Geometry.TamePointReparametrization

/-! The complementary enlargement gives an actual source and boundary
equivalence between the native base host and the native host at radius sL.
Pulling the enlarged native tame point back is exactly the point used by the
confined path. The original disk and its duplicated source labels are retained.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth A s : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hA : 0<A) (hs : 1≤s) (hAL : 2*A≤L)
  (hcore : thickening (2*a) F.image⊆closedBall F.outerBallCenter A)

include hL hcover hs in
theorem regularCompatibleHostEnlargedCover :
    thickening (2*a) F.image⊆ball F.outerBallCenter (s*L-depth) :=
  hcover.trans (ball_subset_ball (by nlinarith))

local notation "hSL" => mul_pos (zero_lt_one.trans_le hs) hL
local notation "cover₁" => F.regularCompatibleHostEnlargedCover hL hcover hs
local notation "I₀" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
local notation "I₁" => F.regularCompatibleHostImmersion i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
local notation "p₀" => F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
local notation "p₁" => F.regularCompatibleHostPoint i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
local notation "K" => F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
local notation "J" => ConfinedOuterEnlargement.enlargement F.outerBallCenter hA hs

/-- Literal native source/boundary identification for the constructed J. -/
def regularCompatibleHostOuterEnlargementReparametrization :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
    SmoothBoundaryReparametrization (I₀).boundary (I₁).boundary :=
  F.regularCompatibleHostAmbientReparametrization i ha htame hΓ haR hL hSL
    hcover hmargin le_rfl cover₁ hmargin le_rfl J
    (fun _ hx => ConfinedOuterEnlargement.enlargement_core _ hA hs (hcore hx))
    (by simpa only [add_zero] using
      ConfinedOuterEnlargement.enlargement_image_closedBall F.outerBallCenter hA hs hAL)

local notation "e" => F.regularCompatibleHostOuterEnlargementReparametrization i htame hΓ ha haR
  hL hcover hmargin hA hs hAL hcore

/-- The source formula is the actual ambient complementary enlargement. -/
theorem regularCompatibleHostOuterEnlargementReparametrization_physical
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
    (I₁).map ((e).source x)=J ((I₀).map x) :=
  F.regularCompatibleHostAmbientReparametrization_source_physical i ha htame hΓ haR hL hSL
    hcover hmargin le_rfl cover₁ hmargin le_rfl J
    (fun _ hx => ConfinedOuterEnlargement.enlargement_core _ hA hs (hcore hx))
    (by simpa only [add_zero] using
      ConfinedOuterEnlargement.enlargement_image_closedBall F.outerBallCenter hA hs hAL) x

/-- The Q-tame native host at sL is exactly the enlarged starting point of
the confined path when expressed on the original source. -/
theorem regularCompatibleHostOuterEnlargementReparametrization_point
    (hplace :
      letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
      letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
      (p₀).ConfinedCollarPlacement (K)ᶜ F.outerBallCenter A 1) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
    (e).point (p₁)=(p₀).outerEnlargementAt (K)ᶜ F.outerBallCenter hA hs hplace
      (F.isClopen_regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl).compl := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  apply TameParameterSpace.Point.eq_of_map_eq
  intro x
  exact F.regularCompatibleHostOuterEnlargementReparametrization_physical i htame hΓ ha haR
    hL hcover hmargin hA hs hAL hcore x

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostEnlargedCover,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterEnlargementReparametrization,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterEnlargementReparametrization_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterEnlargementReparametrization_point] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
