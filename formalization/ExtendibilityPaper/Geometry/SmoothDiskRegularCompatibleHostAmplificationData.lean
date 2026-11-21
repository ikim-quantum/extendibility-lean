import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostConfinedPlacement
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostFlapTameFamily

/-! The base host and its core are chosen before deriving the positive radius
of its actual deformation. Only afterwards is an amplification chosen to meet
the prescribed tame scale and any later outer-radius threshold. This is the
order needed in the final paragraph of manuscript `lem:standard-unit-witness`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameParameterSpace
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2)
local notation "Q" => regularCompatibleTameRadius d a

/-- All geometric data precede the later requested enclosing radius. No
uniform-in-enclosure radius for the unamplified family is assumed. -/
theorem exists_regularCompatibleHostAmplificationData :
    ∃ A : ℝ, ∃ _hA : 0<A, ∃ L : ℝ, ∃ hL : 0<L, ∃ depth : ℝ,
    ∃ hmargin : a/256≤depth,
    ∃ hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth),
      cthickening (2*a) F.image⊆ball F.outerBallCenter (A-Q) ∧
      L-depth+Q<A ∧ 2*A<L-Q ∧
      letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
      letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
      letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
      letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
      letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha) :=
        F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
      let p₀ := F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
      let ref := F.regularCompatibleHostReference i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
      p₀.ConfinedCollarPlacement
        (F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl)ᶜ
        F.outerBallCenter A 1 ∧
      ∃ ε : ℝ, ∃ hε : 0<ε, ∃ hεQ : ε≤Q,
        ∃ p : unitInterval → Point p₀.f.boundary ε,
          Continuous p ∧ p 0=p₀.restrictScale hε hεQ ∧
          IsClosedEmbedding (p 1).f.map ∧
          IsClosedEmbedding ((p 1).completedMap (ε/2)) ∧
          (∀ t, EqOn (p t).f.map p₀.f.map ref.collar.region) ∧
          ∀ Lmin : ℝ, ∃ s : ℝ, 1≤s ∧ Q≤s*ε ∧ Lmin≤s*L := by
  obtain ⟨A,hA,L,hL,depth,hmargin,hclosed,hcover,hcore,hgap⟩ :=
    F.exists_regularCompatibleHostBasePlacement ha
  refine ⟨A,hA,L,hL,depth,hmargin,hcover,hclosed,hcore,hgap,?_⟩
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  constructor
  · exact F.regularCompatibleHostPoint_confinedCollarPlacement i htame hΓ ha haR hL hcover hmargin
      (b:=0) (s:=1) le_rfl hcore (by simpa only [one_mul,add_zero] using hgap)
  · obtain ⟨ε,hε,hεQ,p,hp,hzero,hend,hcompleted,hfixed⟩ :=
      F.exists_regularCompatibleHostFlapTameFamily i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
    refine ⟨ε,hε,hεQ,p,hp,hzero,hend,hcompleted,hfixed,?_⟩
    intro Lmin
    let s := max 1 (max (Q/ε) (Lmin/L))
    have hQ : Q/ε≤s := (le_max_left _ _).trans (le_max_right _ _)
    have hmin : Lmin/L≤s := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨s,le_max_left _ _,(div_le_iff₀ hε).mp hQ,(div_le_iff₀ hL).mp hmin⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHostAmplificationData
  unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
  for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
