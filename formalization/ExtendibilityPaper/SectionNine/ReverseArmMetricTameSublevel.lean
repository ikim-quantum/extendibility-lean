import ExtendibilityPaper.SectionNine.ReverseArmMetricTameLevel
import ExtendibilityPaper.Geometry.SmoothSublevelFrontier

/-! # Tameness of every disk parametrizing the rounded metric sublevel

The rounded metric level function is continuous and its gradient on the
zero level is at least `a/2`, so the frontier of its zero sublevel is its
zero level. A smooth disk whose image is the sublevel therefore has the
level as boundary sphere, and is tame at the radius of the level. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 80000
open Set Function Metric Topology Filter
open scoped ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricLevel
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothLevel RoundBall
  ReverseCompletedArmTameness ReverseArmHeightWall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The rounded metric level function is continuous on the whole space. -/
theorem metricLevel_continuous (η a c : ℝ) : Continuous (metricLevel F i η a c) := by
  have hU : Continuous (patchWall (F.upperPatch i) c) := by
    unfold patchWall
    exact ((continuous_infDist_pt _).pow 2).sub continuous_const
  have hV : Continuous (patchWall (range F.boundaryMap) a) := by
    unfold patchWall
    exact ((continuous_infDist_pt _).pow 2).sub continuous_const
  exact (smoothMaximum_contDiff η).continuous.comp (hU.prodMk hV)

/-- On its zero level the rounded metric level function has gradient at
least `a/2`. -/
theorem metricLevel_norm_fderiv_ge {R a η : ℝ} (htame : F.IsTameBoundary R)
    (hΓ : HasReach (F.equator i) R) (ha : 0 < a) (h8 : 8*a ≤ R) (hη : 0 < η)
    (hηa : η ≤ a^2/128) (x : Ambient d) (hx : metricLevel F i η a (3/2*a) x = 0) :
    a/2 ≤ ‖fderiv ℝ (metricLevel F i η a (3/2*a)) x‖ := by
  have hR : 0 < R := by linarith
  have hrb : HasReach (range F.boundaryMap) R := by
    rw [F.boundaryMap_range_eq_frontier]
    exact F.frontier_hasReach htame
  have hc : (0:ℝ) ≤ 3/2*a := by positivity
  have h := max_le_smoothMaximum hη (patchWall (F.upperPatch i) (3/2*a) x)
    (patchWall (range F.boundaryMap) a x)
  have hx' : smoothMaximum η (patchWall (F.upperPatch i) (3/2*a) x)
      (patchWall (range F.boundaryMap) a x) = 0 := hx
  rw [hx'] at h
  have hdu : infDist x (F.upperPatch i) ≤ 3/2*a :=
    (patchWall_nonpos_iff hc x).mp ((le_max_left _ _).trans h)
  have hdb : infDist x (range F.boundaryMap) ≤ a :=
    (patchWall_nonpos_iff ha.le x).mp ((le_max_right _ _).trans h)
  have hxx : x ∈ closedBall x a := mem_closedBall_self ha.le
  have dU := (patchWall_ball_control (F.isCompact_upperPatch i) (upperPatch_nonempty F i)
    (F.upperPatch_hasReach i htame hΓ) hR (3/2*a) hdu (by linarith : 3/2*a + a ≤ R/2) hxx hxx).1
  have dV := (patchWall_ball_control F.isCompact_boundary
    (ReverseArmPhysicalDefiners.boundary_nonempty F) hrb hR a hdb
    (by linarith : a + a ≤ R/2) hxx hxx).1
  obtain ⟨u,hu,h1,h2⟩ := metricLevel_ascent F i htame hΓ ha h8 hη hηa x hx
  exact roundedMax_gradient_lower_at hη dU dV hu h1 h2

/-- Every smooth disk whose image is the rounded metric sublevel over the
upper patch is tame at a radius proportional to `a`. -/
theorem metricLevel_isTameBoundary_of_image {R a η : ℝ} (htame : F.IsTameBoundary R)
    (hΓ : HasReach (F.equator i) R) (ha : 0 < a) (h8 : 8*a ≤ R) (hη : 0 < η)
    (hηa : η ≤ a^2/128) (G : SmoothDiskEmbedding d)
    (himg : G.image = {x | metricLevel F i η a (3/2*a) x ≤ 0}) :
    G.IsTameBoundary (a/(8*(2 + 2*(smoothMaximumDerivativeConstant : ℝ)*(6*a)^2/η))) := by
  apply metricLevel_isTameBoundary F i htame hΓ ha h8 hη hηa G
  rw [G.boundaryMap_range_eq_frontier, himg]
  apply frontier_closedSublevel (metricLevel_continuous F i η a (3/2*a))
  intro x hx h0
  have hg := metricLevel_norm_fderiv_ge F i htame hΓ ha h8 hη hηa x hx
  rw [h0, norm_zero] at hg
  linarith

end ExtendibilityPaper.SectionNine.ReverseArmMetricLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.metricLevel_norm_fderiv_ge,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.metricLevel_isTameBoundary_of_image] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.metricLevel_isTameBoundary_of_image
