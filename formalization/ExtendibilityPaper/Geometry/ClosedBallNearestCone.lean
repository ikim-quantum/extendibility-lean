import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# The necessary nearest-point cone for a parametrized closed ball

Distance minimization on the actual closed-ball image implies the radial
Karush–Kuhn–Tucker condition in parameter coordinates. The first step only
uses a within derivative; neither injectivity nor a prescribed normal cone
is assumed. In particular, the pulled-back residual vanishes at interior
points and is outward radial at boundary points.
-/

noncomputable section
open Set Metric Topology Filter
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every positive tangent direction of a convex parameter ball pairs
nonpositively with the pullback of a genuine nearest-point residual. -/
theorem nearest_closedBall_inner_nonpos {ψ : E → F} {A : E →L[ℝ] F}
    {v u : E} {z : F} (hv : v ∈ closedBall (0:E) 1)
    (hψ : HasFDerivWithinAt ψ A (closedBall (0:E) 1) v)
    (hmin : ∀ y ∈ closedBall (0:E) 1, dist z (ψ v) ≤ dist z (ψ y))
    (hu : u ∈ closedBall (0:E) 1) :
    ⟪z-ψ v,A (u-v)⟫_ℝ ≤ 0 := by
  have hm : IsLocalMinOn (fun y => ‖z-ψ y‖^2) (closedBall (0:E) 1) v := by
    apply IsMinOn.isLocalMinOn
    intro y hy
    change ‖z-ψ v‖^2 ≤ ‖z-ψ y‖^2
    simpa only [dist_eq_norm] using
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hmin y hy)
  have hD := (hasStrictFDerivAt_norm_sq (z-ψ v)).hasFDerivAt.comp_hasFDerivWithinAt v
    ((hasFDerivWithinAt_const z v (closedBall (0:E) 1)).sub hψ)
  have hdir : u-v ∈ posTangentConeAt (closedBall (0:E) 1) v :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_closedBall (0:E) 1).segment_subset hv hu)
  have hh := hm.hasFDerivWithinAt_nonneg hD hdir
  simp only [ContinuousLinearMap.comp_apply, zero_sub, neg_apply,
    two_smul, add_apply, innerSL_apply_apply, inner_neg_right] at hh
  linarith

/-- The polar of the unit ball at a point is its outward radial half-line;
at every interior point it consists only of zero. -/
theorem exists_nonneg_smul_of_closedBall_polar {v w : E}
    (hv : v ∈ closedBall (0:E) 1)
    (hpolar : ∀ u ∈ closedBall (0:E) 1, ⟪w,u-v⟫_ℝ ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ w=c • v ∧ c*(1-‖v‖)=0 := by
  have hvnorm : ‖v‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hv
  by_cases hw : w=0
  · exact ⟨0,le_rfl,by simp [hw],by simp⟩
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu : ‖w‖⁻¹ • w ∈ closedBall (0:E) 1 := by
    simp [mem_closedBall,dist_zero_right,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le),inv_mul_cancel₀ hwpos.ne']
  have hh := hpolar _ hu
  have hi : ⟪w,‖w‖⁻¹ • w⟫_ℝ=‖w‖ := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  rw [inner_sub_right,hi] at hh
  have hcs := real_inner_le_norm w v
  have hvone : ‖v‖=1 := by nlinarith
  have heq : ⟪w,v⟫_ℝ=‖w‖*‖v‖ := by nlinarith
  have hvec := (inner_eq_norm_mul_iff_real.mp heq)
  rw [hvone,one_smul] at hvec
  exact ⟨‖w‖,hwpos.le,hvec,by rw [hvone]; ring⟩

variable [CompleteSpace E] [CompleteSpace F]

/-- The adjoint derivative pulls an actual nearest-point residual back to
an outward radial vector, with complementary slackness on the closed ball. -/
theorem nearest_closedBall_adjoint_cone {ψ : E → F} {A : E →L[ℝ] F}
    {v : E} {z : F} (hv : v ∈ closedBall (0:E) 1)
    (hψ : HasFDerivWithinAt ψ A (closedBall (0:E) 1) v)
    (hmin : ∀ y ∈ closedBall (0:E) 1, dist z (ψ v) ≤ dist z (ψ y)) :
    ∃ c : ℝ, 0 ≤ c ∧ A.adjoint (z-ψ v)=c • v ∧ c*(1-‖v‖)=0 := by
  apply exists_nonneg_smul_of_closedBall_polar hv
  intro u hu
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact nearest_closedBall_inner_nonpos hv hψ hmin hu

/-- Literal derivative version: smoothness at the minimizing parameter
supplies the derivative; no derivative or geometric cone is postulated. -/
theorem nearest_closedBall_fderiv_adjoint_cone {ψ : E → F} {v : E} {z : F}
    (hv : v ∈ closedBall (0:E) 1) (hψ : DifferentiableAt ℝ ψ v)
    (hmin : ∀ y ∈ closedBall (0:E) 1, dist z (ψ v) ≤ dist z (ψ y)) :
    ∃ c : ℝ, 0 ≤ c ∧ (fderiv ℝ ψ v).adjoint (z-ψ v)=c • v ∧
      c*(1-‖v‖)=0 :=
  nearest_closedBall_adjoint_cone hv hψ.hasFDerivAt.hasFDerivWithinAt hmin

/-- The same statement with nearest-point minimality on the literal image
of the closed ball, rather than on its chosen parameters. -/
theorem nearest_image_closedBall_fderiv_adjoint_cone {ψ : E → F} {v : E} {z : F}
    (hv : v ∈ closedBall (0:E) 1) (hψ : DifferentiableAt ℝ ψ v)
    (hmin : ∀ y ∈ ψ '' closedBall (0:E) 1, dist z (ψ v) ≤ dist z y) :
    ∃ c : ℝ, 0 ≤ c ∧ (fderiv ℝ ψ v).adjoint (z-ψ v)=c • v ∧
      c*(1-‖v‖)=0 :=
  nearest_closedBall_fderiv_adjoint_cone hv hψ
    (fun y hy => hmin (ψ y) ⟨y,hy,rfl⟩)

/-- Interior minimizers have zero pulled-back residual. -/
theorem nearest_ball_fderiv_adjoint_eq_zero {ψ : E → F} {v : E} {z : F}
    (hv : v ∈ ball (0:E) 1) (hψ : DifferentiableAt ℝ ψ v)
    (hmin : ∀ y ∈ closedBall (0:E) 1, dist z (ψ v) ≤ dist z (ψ y)) :
    (fderiv ℝ ψ v).adjoint (z-ψ v)=0 := by
  obtain ⟨c,_hc,heq,hcomp⟩ :=
    nearest_closedBall_fderiv_adjoint_cone (ball_subset_closedBall hv) hψ hmin
  have hvnorm : ‖v‖<1 := by simpa only [mem_ball,dist_zero_right] using hv
  have hc : c=0 := (mul_eq_zero.mp hcomp).resolve_right (sub_pos.mpr hvnorm).ne'
  simpa only [hc,zero_smul] using heq

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.nearest_closedBall_inner_nonpos,
      ``ExtendibilityPaper.Geometry.exists_nonneg_smul_of_closedBall_polar,
      ``ExtendibilityPaper.Geometry.nearest_closedBall_adjoint_cone,
      ``ExtendibilityPaper.Geometry.nearest_closedBall_fderiv_adjoint_cone,
      ``ExtendibilityPaper.Geometry.nearest_image_closedBall_fderiv_adjoint_cone,
      ``ExtendibilityPaper.Geometry.nearest_ball_fderiv_adjoint_eq_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
