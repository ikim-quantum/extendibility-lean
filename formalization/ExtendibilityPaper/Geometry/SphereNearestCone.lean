import ExtendibilityPaper.Geometry.ClosedBallNearestCone
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The actual nearest residual on a parametrized sphere

The equality constraint allows a signed radial multiplier. This supplies
the missing second normal direction for an actual equator; it does not
postulate any nearest-point normal representation.
-/

noncomputable section
open Set Metric Topology
open scoped InnerProductSpace ContDiff

namespace ExtendibilityPaper.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Squared-distance minimization on the literal sphere forces the adjoint
residual to be radial, with an arbitrary real multiplier. -/
theorem nearest_sphere_fderiv_adjoint_cone {ψ : E → F} {v : E} {z : F}
    (hv : ‖v‖ = 1) (hψ : ContDiffAt ℝ 1 ψ v)
    (hmin : ∀ y ∈ sphere (0 : E) 1, dist z (ψ v) ≤ dist z (ψ y)) :
    ∃ c : ℝ, (fderiv ℝ ψ v).adjoint (z-ψ v) = c • v := by
  let A := fderiv ℝ ψ v
  let w := z-ψ v
  have hm : IsLocalMinOn (fun y => ‖z-ψ y‖^2) {y : E | ‖y‖^2 = ‖v‖^2} v := by
    apply IsMinOn.isLocalMinOn
    intro y hy
    have hy1 : ‖y‖ = 1 := by
      change ‖y‖^2 = ‖v‖^2 at hy
      rw [hv] at hy
      nlinarith [norm_nonneg y]
    change ‖z-ψ v‖^2 ≤ ‖z-ψ y‖^2
    simpa only [dist_eq_norm] using (sq_le_sq₀ dist_nonneg dist_nonneg).mpr
      (hmin y (mem_sphere_zero_iff_norm.mpr hy1))
  have hD := (hasStrictFDerivAt_norm_sq w).comp v
    ((hasStrictFDerivAt_const z v).sub (hψ.hasStrictFDerivAt (by norm_num)))
  have hm' : IsLocalExtrOn (fun y => ‖z-ψ y‖^2) {y : E | ‖y‖^2 = ‖v‖^2} v := Or.inl hm
  obtain ⟨α,β,hne,he⟩ := hm'.exists_multipliers_of_hasStrictFDerivAt_1d
    (hasStrictFDerivAt_norm_sq v) hD
  have heval (u : E) : 2*α*⟪v,u⟫_ℝ-2*β*⟪w,A u⟫_ℝ = 0 := by
    have hh := congrArg (fun D : E →L[ℝ] ℝ => D u) he
    simp only [two_smul,add_apply,smul_apply,ContinuousLinearMap.comp_apply,zero_apply,zero_sub,
      neg_apply,innerSL_apply_apply,inner_neg_right,smul_eq_mul] at hh
    dsimp only [A,w] at *
    linarith
  have hβ : β ≠ 0 := by
    intro hzero
    have hα := heval v
    rw [hzero,real_inner_self_eq_norm_sq,hv] at hα
    have hα0 : α = 0 := by linarith
    exact hne (by simp [hα0,hzero])
  refine ⟨α/β,?_⟩
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_smul_left]
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hβ).mpr
  have hu := heval u
  change ⟪w,A u⟫_ℝ * β = α * ⟪v,u⟫_ℝ
  nlinarith

theorem nearest_image_sphere_fderiv_adjoint_cone {ψ : E → F} {v : E} {z : F}
    (hv : ‖v‖ = 1) (hψ : ContDiffAt ℝ 1 ψ v)
    (hmin : ∀ y ∈ ψ '' sphere (0 : E) 1, dist z (ψ v) ≤ dist z y) :
    ∃ c : ℝ, (fderiv ℝ ψ v).adjoint (z-ψ v) = c • v :=
  nearest_sphere_fderiv_adjoint_cone hv hψ
    (fun y hy => hmin (ψ y) ⟨y,hy,rfl⟩)

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.nearest_sphere_fderiv_adjoint_cone,
      ``ExtendibilityPaper.Geometry.nearest_image_sphere_fderiv_adjoint_cone] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
