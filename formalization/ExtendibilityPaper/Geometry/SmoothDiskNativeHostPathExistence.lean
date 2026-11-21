import ExtendibilityPaper.Geometry.SmoothDiskHostOuterEmbeddedPath
import ExtendibilityPaper.Geometry.SmoothDiskNativeHostEmbeddedPathConcrete
import ExtendibilityPaper.Geometry.SmoothDiskHostEndpointWitness

/-! A constructed native host path for arbitrarily distant enclosing balls.
The depth and base motions are chosen before the later radius threshold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open TameRelative TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2)
local notation "Q" => regularCompatibleTameRadius d a

/-- Actual native-host relative paths, with the depth fixed before requesting
an arbitrarily large enclosing radius. The terminal selected witness uses
that same enclosing ball; its purifier need not be extended to a data guard. -/
theorem exists_nativeHostEmbeddedPath :
  ∃ depth : ℝ, ∃ hmargin : a/256≤depth,
  ∀ Lmin : ℝ, ∃ L : ℝ, ∃ hL : 0<L, Lmin≤L ∧
  ∃ hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth),
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  let ref := F.regularCompatibleHostReference i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  let K := F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  ∃ v : Region ref, ∃ γ : Path (Region.basePoint ref) v,
    (∀t, EqOn (γ t).val.f.map ref.base.f.map ref.collar.region) ∧
    IsClosedEmbedding (v.val.completedMap (Q/2)) ∧
    (∀w≤Q/2, v.val.completedMap (Q/2) '' selectedWitnessRegion ref.base.f.boundary (Q/2) K w
      ⊆ closedBall F.outerBallCenter L) ∧
    ∃ G>0, ∀t, (γ t).val.HasDataBuffer (closedBall 0 G) (Q/2) := by
  have hQ := regularCompatibleTameRadius_pos d ha
  obtain ⟨A,hA,L,hL,depth,hmargin,hclosed,hcover,hcore,hgap⟩ :=
    F.exists_regularCompatibleHostBasePlacement ha
  have hAL : 2*A≤L := by linarith
  have hcore' : thickening (2*a) F.image⊆closedBall F.outerBallCenter A := by
    intro x hx
    have hh := mem_ball.mp (hclosed (thickening_subset_cthickening (2*a) F.image hx))
    exact mem_closedBall.mpr (by linarith)
  have hne := F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin (b:=0) le_rfl
  obtain ⟨p,q,hps,hqs,hzero,hfix,hend⟩ := F.exists_regularCompatibleSeparatedFlapMotions i ha
    (closedBall F.outerBallCenter (L+0)) (isCompact_closedBall _ _) hne
  have hp : ∀t x,x∉F.image→p t x=x := fun t x hx =>
    (hfix t x (fun hi => hx (interior_subset hi))).1
  have hq : ∀t x,x∉F.image→q t x=x := fun t x hx =>
    (hfix t x (fun hi => hx (interior_subset hi))).2
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  obtain ⟨hplace,ε,hε,hεQ,_,family,_,hf,_,_,_,hpath⟩ :=
    F.exists_regularCompatibleHostMotion_outerEmbeddedPath i htame hΓ ha haR hL hcover hmargin
      (b:=0) le_rfl p q hp hq hps hqs hzero hend hA hcore
      (by simpa only [add_zero] using hgap) Q hQ
  refine ⟨depth,hmargin,?_⟩
  intro Lmin
  let s := max 1 (max (Q/ε) (Lmin/L))
  have hs : 1≤s := le_max_left _ _
  have hspos : 0<s := zero_lt_one.trans_le hs
  have hQε : Q≤s*ε := (div_le_iff₀ hε).mp
    ((le_max_left _ _).trans (le_max_right _ _))
  have hmin : Lmin≤s*L := (div_le_iff₀ hL).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  have hSL : 0<s*L := mul_pos hspos hL
  have hcover₁ := F.regularCompatibleHostEnlargedCover hL hcover hs
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hSL hcover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hSL hcover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hSL hcover₁ hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hSL hcover₁ hmargin (b:=0) le_rfl
  letI : CompactSpace (F.RegularCompatibleHost i (closedBall F.outerBallCenter (s*L+0)) a ha) :=
    F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  obtain ⟨v,γ,hv,_,hfixed,hemb,G,hG,hbuffer⟩ := hpath s hs hQε
  have hwidth : Q/2≤s*(depth+0) := by
    have hQsmall := regularCompatibleTameRadius_le_scale d a
    have hεdepth : ε≤depth := by linarith
    have hmul := mul_le_mul_of_nonneg_left hεdepth hspos.le
    nlinarith
  have hmap : ∀x,(family 1).f.map x=F.regularCompatibleHostMotion i ha
      (closedBall F.outerBallCenter (L+0)) p q 1 x := by
    intro x
    rw [hf 1]
    rfl
  have hXamp := F.regularCompatibleHostMotion_point_selected_enclosure i htame hΓ ha haR
    hL hcover hmargin (b:=0) le_rfl p q hp hq 1 (family 1) hmap s hspos
    (Q/2) (Q/2) hwidth
  have hX : v.val.completedMap (Q/2) '' selectedWitnessRegion
      (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl).boundary
      (Q/2) (F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl)
      (Q/2) ⊆ closedBall F.outerBallCenter (s*L) := by
    rw [hv]
    rintro y ⟨z,hz,rfl⟩
    have hh := hXamp ⟨z,hz,rfl⟩
    change (Point.similarity (F.outerBallCenter-s•F.outerBallCenter) s hspos
      (LinearIsometryEquiv.refl ℝ (Ambient d)) (family 1)).completedMap (Q/2) z ∈
      closedBall F.outerBallCenter (s*L)
    simpa only [add_zero] using hh
  obtain ⟨v',γ',_,_,hfixed',hemb',hX',hbuffer'⟩ :=
    F.regularCompatibleHost_native_embedded_path i htame hΓ ha haR hL hcover hmargin
      hA hs hAL hcore' hplace v γ hfixed (Q/2) (Q/2) hemb
      (closedBall F.outerBallCenter (s*L)) (closedBall 0 G) hX hbuffer
  refine ⟨s*L,hSL,hmin,hcover₁,v',γ',hfixed',hemb',?_,G,hG,hbuffer'⟩
  intro w hw
  exact (image_mono (selectedWitnessRegion_mono_width _ _ _ hw)).trans hX'

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_nativeHostEmbeddedPath
  unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
  for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
