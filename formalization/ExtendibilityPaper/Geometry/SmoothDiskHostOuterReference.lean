import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOuterEnlargement
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostReference
import ExtendibilityPaper.Geometry.TameReferenceReparametrization
import ExtendibilityPaper.Geometry.TameRelativeReferenceRebase
import ExtendibilityPaper.Geometry.TameOuterEnlargementFixed

/-! Exact outer labels and full reference collars under the native host enlargement. -/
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

local notation "hSL" => mul_pos (zero_lt_one.trans_le hs) hL
local notation "cover₁" => F.regularCompatibleHostEnlargedCover hL hcover hs
local notation "I₀" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
local notation "I₁" => F.regularCompatibleHostImmersion i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
local notation "p₀" => F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
local notation "p₁" => F.regularCompatibleHostPoint i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
local notation "K" => F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
local notation "J" => ConfinedOuterEnlargement.enlargement F.outerBallCenter hA hs

local notation "e" => F.regularCompatibleHostOuterEnlargementReparametrization i htame hΓ ha haR
  hL hcover hmargin hA hs hAL hcore

local notation "K₁" => F.regularCompatibleHostOuterComponent i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl

theorem regularCompatibleHostOuterEnlargement_outer_preimage :
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  (e).boundary ⁻¹' (K₁) = K := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  ext n
  change dist ((I₁).boundaryMap ((e).boundary n)) F.outerBallCenter=s*L+0 ↔
    dist ((I₀).boundaryMap n) F.outerBallCenter=L+0
  have hh : (I₁).boundaryMap ((e).boundary n)=J ((I₀).boundaryMap n) :=
    F.regularCompatibleHostOuterEnlargementReparametrization_physical i htame hΓ ha haR
      hL hcover hmargin hA hs hAL hcore n.val
  rw [hh]
  simpa only [mem_sphere,add_zero] using ConfinedOuterEnlargement.enlargement_mem_sphere_iff F.outerBallCenter hA hs hAL ((I₀).boundaryMap n)

local notation "ref₀" => F.regularCompatibleHostReference i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
local notation "ref₁" => F.regularCompatibleHostReference i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
local notation "hK" => F.isClopen_regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl

/-- The pullback of the native enlarged reference, on literally the old outer labels. -/
def regularCompatibleHostOuterPullbackReference :
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  TameRelative.Reference (I₀).boundary (regularCompatibleTameRadius d a) K := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (s*L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  exact ((e).reference ref₁).restrictFixed
    (F.regularCompatibleHostOuterEnlargement_outer_preimage i htame hΓ ha haR hL hcover hmargin hA hs hAL hcore).symm.subset hK

/-- Canonical closed-collar uniqueness identifies the whole references, not
merely their visible physical maps or a strict part of their collar. -/
theorem regularCompatibleHostOuterPullbackReference_eq
    (hplace :
      letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
      letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
      letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
      letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
      (p₀).ConfinedCollarPlacement (K)ᶜ F.outerBallCenter A 1) :
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (s*L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  F.regularCompatibleHostOuterPullbackReference i htame hΓ ha haR hL hcover hmargin hA hs hAL hcore =
    (ref₀).outerEnlargementFixed F.outerBallCenter hA hs hplace := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (s*L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  apply TameRelative.Reference.eq_of_base_eq
  exact F.regularCompatibleHostOuterEnlargementReparametrization_point i htame hΓ ha haR hL hcover hmargin hA hs hAL hcore hplace

/-- Literal source parameters of the entire closed Q-collar, including Q. -/
theorem regularCompatibleHostOuterPullbackReference_collar_map
    (hplace :
      letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
      letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
      letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
      letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
      (p₀).ConfinedCollarPlacement (K)ᶜ F.outerBallCenter A 1) :
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (s*L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  ∀ z : K × Icc (0:ℝ) (regularCompatibleTameRadius d a),
    (F.regularCompatibleHostOuterPullbackReference i htame hΓ ha haR hL hcover hmargin hA hs hAL hcore).collar.map z =
      (ref₀).collar.map (z.1,divideClosedDepth s hs z.2) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (s*L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  intro z
  rw [F.regularCompatibleHostOuterPullbackReference_eq i htame hΓ ha haR hL hcover hmargin hA hs hAL hcore hplace]
  exact TameRelative.Reference.outerEnlargementFixed_collar_map _ _ _ _ _ z

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterPullbackReference_collar_map,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterEnlargement_outer_preimage,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterPullbackReference,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterPullbackReference_eq] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
