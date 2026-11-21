import ExtendibilityPaper.Geometry.SmoothDiskNativeHostEmbeddedPath

/-! The actual native enlarged host receives the already constructed old-source
path using the proved full-reference identity. All physical source copies,
selected witness images and data guards are retained. -/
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

local notation "ref₀" => F.regularCompatibleHostReference i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
local notation "ref₁" => F.regularCompatibleHostReference i htame hΓ ha haR hSL cover₁ hmargin (b:=0) le_rfl
local notation "hK" => F.isClopen_regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl


open TameRelative TameParameterSpace WorkingCollar

/-- Concrete native-host adapter, with no reparametrization or reference
identity supplied by the caller. -/
theorem regularCompatibleHost_native_embedded_path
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
  let G := (ref₀).outerEnlargementFixed F.outerBallCenter hA hs hplace
  ∀ q : Region G, ∀ γ : Path (Region.basePoint G) q,
    (∀t, EqOn (γ t).val.f.map G.base.f.map G.collar.region) →
    ∀ width w : ℝ, IsClosedEmbedding (q.val.completedMap width) →
    ∀ Ω U : Set (Ambient d),
      (q.val.completedMap width '' selectedWitnessRegion (I₀).boundary width K w ⊆ Ω) →
      (∀t, (γ t).val.HasDataBuffer U width) →
    ∃ q' : Region (ref₁), ∃ γ' : Path (Region.basePoint (ref₁)) q',
      q'.val=(e).symm.point q.val ∧
      (∀t, (γ' t).val=(e).symm.point (γ t).val) ∧
      (∀t, EqOn (γ' t).val.f.map (ref₁).base.f.map (ref₁).collar.region) ∧
      IsClosedEmbedding (q'.val.completedMap width) ∧
      q'.val.completedMap width '' selectedWitnessRegion (I₁).boundary width K₁ w ⊆ Ω ∧
      (∀t, (γ' t).val.HasDataBuffer U width) := by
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
  dsimp only
  intro q γ hfixed width w hemb Ω U hΩ hU
  let he := F.regularCompatibleHostOuterEnlargement_outer_preimage i htame hΓ ha haR
    hL hcover hmargin hA hs hAL hcore
  have hG : (ref₀).outerEnlargementFixed F.outerBallCenter hA hs hplace =
      (e).nativePullbackReference (ref₁) he hK :=
    (F.regularCompatibleHostOuterPullbackReference_eq i htame hΓ ha haR hL hcover
      hmargin hA hs hAL hcore hplace).symm
  obtain ⟨q',γ',hq',hγ',hf,hemb',hΩ'⟩ := (e).exists_native_path_of_reference_eq
    (ref₁) he hK _ hG γ hfixed width w hemb Ω hΩ
  refine ⟨q',γ',hq',hγ',hf,hemb',hΩ',?_⟩
  intro t
  have hh : ((e).symm.point (γ t).val).HasDataBuffer U width := by
    intro z
    rw [← completedMap_completionHomeomorph (e).symm width (γ t).val z]
    exact hU t (completionHomeomorph (e).symm width z)
  exact (hγ' t).symm ▸ hh

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_native_embedded_path
  unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
  for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
