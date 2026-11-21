import ExtendibilityPaper.Geometry.RawFamilyNormal

/-!
# Strict source-depth sign of actual inward normal rays

In the fixed reference collar, the inverse differential sends the new
immersion's inward unit normal to a vector with strictly positive depth.
The exact depth is the norm of the inverse-dual depth covector. This is the
transversality input for local half-space inverse coverage, not an assumed
normal-ray lift or an assumed collar for the new immersion.
-/

noncomputable section
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

namespace OutwardNormalFamily
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Inverse depth of the inward normalized conormal, with its exact scale. -/
theorem covector_inverse_neg_operatorNormal (A : V ≃L[ℝ] E) (ℓ : V →L[ℝ] ℝ)
    {v₀ : V} (hℓ : ℓ v₀ = 1) :
    ℓ (A.symm (-operatorNormal ℓ A.toContinuousLinearMap)) = ‖dualConormal A ℓ‖ := by
  have hn := norm_ne_zero_iff.mpr (dualConormal_ne_zero A ℓ hℓ)
  have hi := dualConormal_inner A ℓ (A.symm (-operatorNormal ℓ A.toContinuousLinearMap))
  rw [A.apply_symm_apply] at hi
  rw [← hi, operatorNormal_equiv, neg_neg, real_inner_smul_right,
    real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem covector_inverse_neg_operatorNormal_pos (A : V ≃L[ℝ] E) (ℓ : V →L[ℝ] ℝ)
    {v₀ : V} (hℓ : ℓ v₀ = 1) :
    0 < ℓ (A.symm (-operatorNormal ℓ A.toContinuousLinearMap)) := by
  rw [covector_inverse_neg_operatorNormal A ℓ hℓ]
  exact norm_pos_iff.mpr (dualConormal_ne_zero A ℓ hℓ)

end OutwardNormalFamily

namespace ImmersedRegion.InnerNormalCollar
open OutwardNormalFamily
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

theorem inducedNormalValue_inverse_depth (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (x : N) :
    depthCovector d ((u.referenceDifferentialEquiv hR g x).symm
      (-u.inducedNormalValue hR g x)) =
      ‖dualConormal (u.referenceDifferentialEquiv hR g x) (depthCovector d)‖ := by
  simpa only [operatorNormal_equiv, inducedNormalValue] using
    covector_inverse_neg_operatorNormal (u.referenceDifferentialEquiv hR g x)
      (depthCovector d) (v₀ := inwardVector d) (by rfl)

theorem inducedNormalValue_inverse_depth_pos (u : f.InnerNormalCollar normal R)
    (hR : 0 < R) (g : ImmersedRegion d M N) (x : N) :
    0 < depthCovector d ((u.referenceDifferentialEquiv hR g x).symm
      (-u.inducedNormalValue hR g x)) := by
  rw [u.inducedNormalValue_inverse_depth hR g x]
  exact norm_pos_iff.mpr (dualConormal_ne_zero _ _ (v₀ := inwardVector d) (by rfl))

/-- Every positive displacement along the actual inward normal has positive
linearized source depth. -/
theorem inducedNormalValue_inverse_ray_depth (u : f.InnerNormalCollar normal R)
    (hR : 0 < R) (g : ImmersedRegion d M N) (x : N) (t : ℝ) :
    depthCovector d ((u.referenceDifferentialEquiv hR g x).symm
      (t • (-u.inducedNormalValue hR g x))) =
      t * ‖dualConormal (u.referenceDifferentialEquiv hR g x) (depthCovector d)‖ := by
  rw [map_smul, map_smul, smul_eq_mul, u.inducedNormalValue_inverse_depth hR g x]

theorem inducedNormalValue_inverse_ray_depth_pos (u : f.InnerNormalCollar normal R)
    (hR : 0 < R) (g : ImmersedRegion d M N) (x : N) {t : ℝ} (ht : 0 < t) :
    0 < depthCovector d ((u.referenceDifferentialEquiv hR g x).symm
      (t • (-u.inducedNormalValue hR g x))) := by
  rw [u.inducedNormalValue_inverse_ray_depth hR g x t]
  exact mul_pos ht (norm_pos_iff.mpr
    (dualConormal_ne_zero _ _ (v₀ := inwardVector d) (by rfl)))

end ImmersedRegion.InnerNormalCollar
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.OutwardNormalFamily.covector_inverse_neg_operatorNormal,
      ``ExtendibilityPaper.Geometry.OutwardNormalFamily.covector_inverse_neg_operatorNormal_pos,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_inverse_depth,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_inverse_depth_pos,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_inverse_ray_depth,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.inducedNormalValue_inverse_ray_depth_pos] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
