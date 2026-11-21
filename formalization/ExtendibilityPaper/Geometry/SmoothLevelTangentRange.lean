import ExtendibilityPaper.Geometry.SmoothLevelHypersurface

/-!
# The exact tangent space of the constructed regular level

The inclusion differential fills the whole normal hyperplane. In particular
every ambient vector annihilated by the scalar derivative is represented by
an actual manifold tangent vector. This permits intrinsic shape estimates
to be used in ambient inverse-function arguments.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {d : ℕ} {f : Ambient d → ℝ} {a : ℝ}
  (hf : ContDiff ℝ ∞ f)
  (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)

theorem range_level_coe_derivative (x : {z : Ambient d | f z = a}) :
    letI := levelChartedSpace hf hreg
    LinearMap.range (mfderiv (𝓡 (d-1)) (𝓡 d)
      (fun z : {z : Ambient d | f z = a} => z.val) x).toLinearMap =
      normalHyperplane (normal f x.val) := by
  let := levelChartedSpace hf hreg
  let A : TangentSpace (𝓡 (d-1)) x →L[ℝ] Ambient d :=
    mfderiv (𝓡 (d-1)) (𝓡 d) (fun z : {z : Ambient d | f z = a} => z.val) x
  change LinearMap.range A.toLinearMap = _
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro v ⟨u,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    exact level_normal_orthogonal hf hreg x u
  · have hAi : Function.Injective A.toLinearMap := mfderiv_level_coe_injective hf hreg x
    rw [LinearMap.finrank_range_of_inj hAi,
      finrank_normalHyperplane _ (norm_normal f (hreg x))]
    simpa only [finrank_euclideanSpace_fin] using
      (tangentSpaceCastModel (𝓡 (d-1)) x).toLinearEquiv.finrank_eq

theorem exists_tangent_of_fderiv_eq_zero (x : {z : Ambient d | f z = a})
    (u : Ambient d) (hu : fderiv ℝ f x.val u = 0) :
    letI := levelChartedSpace hf hreg
    ∃ v : TangentSpace (𝓡 (d-1)) x,
      mfderiv (𝓡 (d-1)) (𝓡 d) (fun z : {z : Ambient d | f z = a} => z.val) x v = u := by
  let := levelChartedSpace hf hreg
  have hm : u ∈ normalHyperplane (normal f x.val) := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [real_inner_comm]
    exact normal_orthogonal f x.val hu
  rw [← range_level_coe_derivative hf hreg x] at hm
  exact hm

/-- A manifold curvature estimate controls every ambient tangent vector,
without imposing any bound on the normal-direction derivative of the field. -/
theorem ambient_shape_bound_of_intrinsic (x : {z : Ambient d | f z = a}) (r : ℝ)
    (hshape : letI := levelChartedSpace hf hreg
      ∀ v : TangentSpace (𝓡 (d-1)) x,
        r * @norm (Ambient d) _ (mfderiv (𝓡 (d-1)) (𝓡 d)
          (fun z : {z : Ambient d | f z = a} => normal f z.val) x v) ≤
        @norm (Ambient d) _ (mfderiv (𝓡 (d-1)) (𝓡 d)
          (fun z : {z : Ambient d | f z = a} => z.val) x v))
    (u : Ambient d) (hu : fderiv ℝ f x.val u = 0) :
    r * ‖fderiv ℝ (normal f) x.val u‖ ≤ ‖u‖ := by
  let := levelChartedSpace hf hreg
  obtain ⟨v,hv⟩ := exists_tangent_of_fderiv_eq_zero hf hreg x u hu
  have hh := hshape v
  rw [mfderiv_level_normal hf hreg] at hh
  change r * ‖fderiv ℝ (normal f) x.val
    (mfderiv (𝓡 (d-1)) (𝓡 d) (fun z : {z : Ambient d | f z = a} => z.val) x v)‖ ≤ _ at hh
  rw [hv] at hh
  exact hh

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevel.range_level_coe_derivative,
      ``ExtendibilityPaper.Geometry.SmoothLevel.exists_tangent_of_fderiv_eq_zero,
      ``ExtendibilityPaper.Geometry.SmoothLevel.ambient_shape_bound_of_intrinsic] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
