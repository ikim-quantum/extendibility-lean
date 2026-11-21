import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostNormal
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleCommonTameness
import ExtendibilityPaper.Geometry.SmoothHoledBallLocalCurvatureTransfer

/-!
# Curvature of the actual regular compatible host

Each boundary occurrence has an actual fixed local product model. The
previously proved common, upper and lower hole bounds transfer along the
host physical parametrization. Enlarging the outer sphere by b also
enlarges its separation depth by b, so the tame radius is unchanged.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

include hcover in
/-- The same actual outer cover has depth depth+b in the enlarged outer ball. -/
theorem regularCompatibleHost_buffered_cover :
    thickening (2*a) F.image⊆ball F.outerBallCenter ((L+b)-(depth+b)) := by
  simpa only [add_sub_add_right_eq_sub] using hcover

include hmargin hb in
theorem regularCompatibleHost_buffered_margin : a/256≤depth+b := by linarith

include ha hcover hmargin hb in
theorem regularCompatibleHost_tameRadius_le_outerRadius :
    regularCompatibleTameRadius d a≤L+b := by
  have hh := F.regularCompatibleTameRadius_le_outerRadius ha hcover hmargin
  linarith

include htame hΓ haR hcover hmargin hb in
/-- Every selected host function is an actual holed-ball defining function
whose analytic bounds have been proved at the common tame radius. -/
theorem regularCompatibleHostLocalFunction_curvature_model
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha) :
    ∃ g : Ambient d → ℝ,
      F.regularCompatibleHostLocalFunction i ha (L+b) x =
        SmoothHoledBall.definingFunction g (a/4) F.outerBallCenter (L+b) ∧
      ContDiff ℝ ∞ g ∧
      {z | g z≤a/4}⊆ball F.outerBallCenter (L+b) ∧
      (∀ z : {z : Ambient d | g z=a/4}, 0<‖fderiv ℝ g z.val‖) ∧
      (∀ z : Ambient d, g z=a/4 →
        regularCompatibleTameRadius d a*‖fderiv ℝ (SmoothLevel.normal g) z‖≤1) := by
  classical
  have hcov := F.regularCompatibleHost_buffered_cover (b := b) hcover
  have hmar := regularCompatibleHost_buffered_margin hmargin hb
  unfold regularCompatibleHostLocalFunction
  split
  · refine ⟨F.regularCompatibleCommonFunction i (a/4) (by positivity),rfl,
      F.contDiff_regularCompatibleCommonFunction i (a/4) (by positivity),?_,
      F.regularCompatibleCommonHoled_innerRegular i htame hΓ ha haR,
      F.regularCompatibleCommon_tameCurvatureBound i htame hΓ ha haR⟩
    exact F.regularCompatibleCommonHole_subset_unbufferedBall i ha hcov hmar
  · split
    · exact ⟨F.regularCompatibleUpperFunction i (a/4) (by positivity),rfl,
        F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity),
        F.regularCompatibleUpperHole_subset_unbufferedBall i ha hcov hmar,
        F.regularCompatibleUpperHoled_innerRegular i htame hΓ ha haR,
        F.regularCompatibleUpper_tameCurvatureBound i htame hΓ ha haR⟩
    · exact ⟨F.regularCompatibleLowerFunction i (a/4) (by positivity),rfl,
        F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity),
        F.regularCompatibleLowerHole_subset_unbufferedBall i ha hcov hmar,
        F.regularCompatibleLowerHoled_innerRegular i htame hΓ ha haR,
        F.regularCompatibleLower_tameCurvatureBound i htame hΓ ha haR⟩

/-- The actual host normal satisfies the full tangent curvature inequality;
no local model, compatibility or curvature certificate is assumed. -/
theorem regularCompatibleHost_curvatureBound :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).CurvatureBound
      (F.regularCompatibleHostUnitNormal i htame hΓ ha haR hL hcover hmargin hb)
      (regularCompatibleTameRadius d a) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  intro x v
  have hzero := F.regularCompatibleHostBoundary_eventually_localFunction_zero i
    htame hΓ ha haR hL hcover hmargin hb x
  have hN := F.regularCompatibleHostNormalValue_eventuallyEq_local i
    htame hΓ ha haR hL hcover hmargin hb x
  obtain ⟨g,hmodel,hg,hhole,hreg,hbound⟩ :=
    F.regularCompatibleHostLocalFunction_curvature_model i htame hΓ ha haR hcover hmargin hb x.val
  rw [hmodel] at hzero hN
  have hH := (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).boundaryMap.contMDiff.contMDiffAt (x := x)
  exact SmoothHoledBall.local_normal_curvature_le hg (by linarith) hhole hreg
    hH hzero hN (regularCompatibleTameRadius_pos d ha).le
    (F.regularCompatibleHost_tameRadius_le_outerRadius ha hcover hmargin hb) hbound v

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_buffered_cover,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_buffered_margin,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_tameRadius_le_outerRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostLocalFunction_curvature_model,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_curvatureBound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
