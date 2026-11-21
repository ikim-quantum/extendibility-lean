import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOuterBoundary
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostNormal
import ExtendibilityPaper.Geometry.WorkingCollar

/-! The canonical shared outer sphere has the actual radial normal of the
constructed host. Its attached completion collar therefore has the literal
outward radial physical map. No global physical injectivity is required.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

theorem regularCompatibleHostOuterBoundary_normal
    (z : sphere F.outerBallCenter (L+b)) :
    F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb
      (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z) =
        (L+b)⁻¹ • (z.val-F.outerBallCenter) := by
  have hcover' : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L+b) :=
    hcover.trans (ball_subset_ball (by linarith))
  have he : z.val∉F.image := by
    intro hz
    have hh := hcover' (self_subset_thickening (by positivity : 0<2*a) F.image hz)
    exact (ne_of_lt hh) z.property
  rw [F.regularCompatibleHostNormalValue_eq_common i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z) he]
  exact SmoothHoledBall.normal_outer (F.contDiff_regularCompatibleHostCommonFunction i a ha)
    (by linarith : 0<L+b) (F.regularCompatibleCommonHole_subset_outerBall i ha hcover') z.property

theorem regularCompatibleHostOuterBoundary_unitNormal
    (z : sphere F.outerBallCenter (L+b)) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostUnitNormal i htame hΓ ha haR hL hcover hmargin hb).map
      (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z) =
        (L+b)⁻¹ • (z.val-F.outerBallCenter) :=
  F.regularCompatibleHostOuterBoundary_normal i htame hΓ ha haR hL hcover hmargin hb z

/-- The completed outer strip uses the same physical radial extension as
the larger enclosing ball. This only describes the outer component. -/
theorem regularCompatibleHostOuterBoundary_extendedMap {w : ℝ}
    (z : sphere F.outerBallCenter (L+b)) (t : Icc (-w) 0) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    let f := F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb
    let ν := F.regularCompatibleHostUnitNormal i htame hΓ ha haR hL hcover hmargin hb
    WorkingCollar.extendedMap f ν w (WorkingCollar.outer f.boundary w
      (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z,t)) =
      z.val-t.val • ((L+b)⁻¹ • (z.val-F.outerBallCenter)) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  dsimp only
  rw [WorkingCollar.extendedMap_outer,
    F.regularCompatibleHostOuterBoundary_unitNormal i htame hΓ ha haR hL hcover hmargin hb z]
  rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterBoundary_normal,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterBoundary_unitNormal,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterBoundary_extendedMap] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
