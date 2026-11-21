import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import ExtendibilityPaper.SectionNine.BridgeSpineAngularMark

/-! Extend a boundary isotopy of a capped end across its disk. The
extension acts in product coordinates throughout the attaching collar. -/
noncomputable section
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

private def collarTime (r : ℝ) := Real.smoothTransition (4*r-2)

private def radialMotion (P : ℝ → SphereMark d) (x : Ambient d) :=
  radialMark (P (collarTime ‖x‖)) x

private theorem radialMotion_fixed (P : ℝ → SphereMark d) (start : ∀ n, P 0 n=n)
    {x : Ambient d} (hx : ‖x‖≤1/2) : radialMotion P x=x := by
  simp only [radialMotion,collarTime,Real.smoothTransition.zero_of_nonpos (by linarith : 4*‖x‖-2 ≤ 0),
    radialMark,start,radial_unitDirection]

private theorem radialMotion_smooth (P : ℝ → SphereMark d)
    (smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d-1))) (𝓡 (d-1)) ∞
      (fun z : ℝ × RoundBall.Boundary d => P z.1 z.2)) (start : ∀ n, P 0 n=n) :
    ContDiff ℝ ∞ (radialMotion P) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x=0
  · subst x
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:Ambient d) (by norm_num : 0<(1:ℝ)/2)] with y hy
    exact radialMotion_fixed P start (mem_ball_zero_iff.mp hy).le
  have clock : ContDiff ℝ ∞ collarTime :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have time := (clock.contDiffAt.comp x (contDiffAt_norm ℝ h)).contMDiffAt
  apply contMDiffAt_iff_contDiffAt.mp
  exact (contDiffAt_norm ℝ h).contMDiffAt.smul ((RoundBall.contMDiff_boundary_coe d).contMDiffAt.comp _
    (smooth.contMDiffAt.comp x (time.prodMk (smooth_unitDirection h))))

/-- A smooth sphere isotopy starting from the identity extends across the
entire capped end, preserving each radial level. The center half-ball is
fixed and the outer quarter-shell carries exactly the specified terminal
sphere map on every radial slice. -/
theorem extend_cap_boundary_motion (P : ℝ → SphereMark d)
    (smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d-1))) (𝓡 (d-1)) ∞
      (fun z : ℝ × RoundBall.Boundary d => P z.1 z.2))
    (inverse : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d-1))) (𝓡 (d-1)) ∞
      (fun z : ℝ × RoundBall.Boundary d => (P z.1).symm z.2))
    (start : ∀ n, P 0 n=n) :
    ∃ A : Ambient d ≃ₘ[ℝ] Ambient d, (∀ x, ‖A x‖=‖x‖) ∧
      EqOn A id (closedBall 0 (1/2)) ∧
      ∀ (n : RoundBall.Boundary d) {r : ℝ}, 3/4 ≤ r → A (r • n.val)=r • (P 1 n : Ambient d) := by
  let Q (t : ℝ) := (P t).symm
  have startQ (n : RoundBall.Boundary d) : Q 0 n=n :=
    (P 0).injective (((P 0).apply_symm_apply n).trans (start n).symm)
  have cancel (L : ℝ → SphereMark d) (x : Ambient d) :
      radialMotion (fun t => (L t).symm) (radialMotion L x)=x := by
    simp only [radialMotion,norm_radialMark,radialMark_inverse]
  let A : Ambient d ≃ₘ[ℝ] Ambient d := {
    toFun := radialMotion P
    invFun := radialMotion Q
    left_inv := cancel P
    right_inv := cancel Q
    contMDiff_toFun := (radialMotion_smooth P smooth start).contMDiff
    contMDiff_invFun := (radialMotion_smooth Q inverse startQ).contMDiff }
  refine ⟨A,fun x => norm_radialMark _ _,fun x hx => radialMotion_fixed P start (mem_closedBall_zero_iff.mp hx),?_⟩
  intro n r hr
  have pos : 0<r := by linarith
  have nr : ‖r • n.val‖=r := by rw [norm_smul,Real.norm_of_nonneg pos.le,mem_sphere_zero_iff_norm.mp n.property,mul_one]
  change radialMark (P (collarTime ‖r • n.val‖)) (r • n.val)=_
  rw [nr,collarTime,Real.smoothTransition.one_of_one_le (by linarith : 1≤4*r-2),radialMark_on_sphere _ _ pos]
end ExtendibilityPaper.SectionNine.BridgeSpine
