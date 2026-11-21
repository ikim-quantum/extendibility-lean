import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOuterNormal
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostBoundaryPieces
import ExtendibilityPaper.Geometry.DoubledSourcePhysicalWindow

/-! The intrinsic outer boundary is the literal physical outer sphere.
All other boundary occurrences lie strictly in the buffered interior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "σ" => F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb

def regularCompatibleHostOuterComponent : Set N := {n | dist (P n.val) F.outerBallCenter=L+b}

theorem regularCompatibleHostBoundary_nonouter_lt (n : N)
    (hn : n∉F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin hb) :
    dist (P n.val) F.outerBallCenter<L-depth := by
  have hT : 0<L+b := by linarith
  by_cases hh : 0≤n.val.val.2
  · have hz := F.regularCompatibleHostBoundary_left_zero_of_nonneg i htame hΓ ha haR hL hcover hmargin hb n hh
    change P n.val∈{z | SmoothHoledBall.definingFunction
      (F.regularCompatibleUpperFunction i (a/4) (by positivity)) (a/4) F.outerBallCenter (L+b) z=0} at hz
    rw [SmoothHoledBall.zero_level_eq hT] at hz
    rcases hz with hz | hz
    · exact F.regularCompatibleUpperHole_subset_outerBall i ha hcover hz.le
    · exact False.elim (hn hz)
  · have hz := F.regularCompatibleHostBoundary_right_zero_of_nonpos i htame hΓ ha haR hL hcover hmargin hb n (le_of_not_ge hh)
    change P n.val∈{z | SmoothHoledBall.definingFunction
      (F.regularCompatibleLowerFunction i (a/4) (by positivity)) (a/4) F.outerBallCenter (L+b) z=0} at hz
    rw [SmoothHoledBall.zero_level_eq hT] at hz
    rcases hz with hz | hz
    · exact F.regularCompatibleLowerHole_subset_outerBall i ha hcover hz.le
    · exact False.elim (hn hz)

theorem regularCompatibleHostOuterComponent_eq_open :
    F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin hb=
      {n:N | L-depth<dist (P n.val) F.outerBallCenter} := by
  ext n
  constructor
  · intro hn
    change dist (P n.val) F.outerBallCenter=L+b at hn
    change L-depth<dist (P n.val) F.outerBallCenter
    rw [hn]
    linarith
  · intro hn
    by_contra hnot
    have hh := F.regularCompatibleHostBoundary_nonouter_lt i htame hΓ ha haR hL hcover hmargin hb n hnot
    exact (not_lt_of_ge hh.le) hn

theorem isClopen_regularCompatibleHostOuterComponent :
    IsClopen (F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin hb) := by
  have hp : Continuous (fun n:N => dist (P n.val) F.outerBallCenter) :=
    ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).dist continuous_const
  constructor
  · exact isClosed_eq hp continuous_const
  · rw [F.regularCompatibleHostOuterComponent_eq_open i htame hΓ ha haR hL hcover hmargin hb]
    exact isOpen_lt continuous_const hp

theorem regularCompatibleHostOuterBoundary_range :
    range σ=F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin hb := by
  have hcov : thickening (2*a) F.image⊆ball F.outerBallCenter (L+b) :=
    hcover.trans (ball_subset_ball (by linarith))
  have hsphere := F.sphere_subset_regularCompatibleSharedRegion i ha hcov
  ext n
  constructor
  · rintro ⟨z,rfl⟩
    exact z.property
  · intro hn
    let z : sphere F.outerBallCenter (L+b) := ⟨P n.val,hn⟩
    refine ⟨z,?_⟩
    apply Subtype.ext
    apply DoubledCompactSource.physical_injOn_window (W:=sphere F.outerBallCenter (L+b))
      (fun x hx => hsphere hx.2)
    · exact z.property
    · exact hn
    · rfl

theorem regularCompatibleHostOuterComponent_physical_injOn :
    InjOn (fun n:N => P n.val)
      (F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin hb) := by
  intro n hn m hm he
  rw [←F.regularCompatibleHostOuterBoundary_range i htame hΓ ha haR hL hcover hmargin hb] at hn hm
  obtain ⟨z,rfl⟩ := hn
  obtain ⟨w,rfl⟩ := hm
  exact congrArg σ (Subtype.ext he)

theorem regularCompatibleHostOuterComponent_normal (n:N)
    (hn:n∈F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin hb) :
    F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb n=
      (L+b)⁻¹ • (P n.val-F.outerBallCenter) := by
  rw [←F.regularCompatibleHostOuterBoundary_range i htame hΓ ha haR hL hcover hmargin hb] at hn
  obtain ⟨z,rfl⟩ := hn
  exact F.regularCompatibleHostOuterBoundary_normal i htame hΓ ha haR hL hcover hmargin hb z

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterComponent,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_nonouter_lt,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterComponent_eq_open,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isClopen_regularCompatibleHostOuterComponent,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterBoundary_range,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterComponent_physical_injOn,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterComponent_normal] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
