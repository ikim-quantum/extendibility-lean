import ExtendibilityPaper.Geometry.SmallPerturbation
import ExtendibilityPaper.Geometry.NormalizedConvolutionLipschitz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Diffeomorph

/-! # Smooth global near-identity approximation

We convolve the deviation from the identity. This requires no vanishing
first moment of the kernel and retains the exact Lipschitz constant.
Global inverses are constructed, and their smoothness follows from the
inverse function theorem applied to the actual invertible derivatives.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology MeasureTheory
open scoped NNReal ContDiff Manifold
namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The constructed global homeomorphism underlying a small perturbation. -/
def perturbationHomeomorph (g : E → E) {c : ℝ≥0} (hc : c < 1)
    (h : LipschitzWith c (fun x => g x-x)) : E ≃ₜ E := by
  let e := Equiv.ofBijective g (perturbation_bijective g hc h)
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · change Continuous g
    have heq : g = fun x => (g x-x)+x := by funext x; abel
    rw [heq]
    exact h.continuous.add continuous_id
  · apply LipschitzWith.continuous (K := ⟨(1-(c:ℝ))⁻¹,by exact inv_nonneg.mpr (sub_nonneg.mpr (show (c:ℝ) ≤ 1 from hc.le))⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e.symm x) (e.symm y) ≤ (1-(c:ℝ))⁻¹ * dist x y
    have hx : g (e.symm x) = x := e.apply_symm_apply x
    have hy : g (e.symm y) = y := e.apply_symm_apply y
    simpa only [hx,hy] using perturbation_inverse_bound g hc h (e.symm x) (e.symm y)

omit [NormedSpace ℝ E] in
@[simp] theorem perturbationHomeomorph_apply (g : E → E) {c : ℝ≥0} (hc : c < 1)
    (h : LipschitzWith c (fun x => g x-x)) (x : E) :
    perturbationHomeomorph g hc h x = g x := rfl

/-- The actual derivative is itself a small linear perturbation of identity. -/
theorem perturbation_fderiv_bijective {g : E → E} {c : ℝ≥0} (hc : c < 1)
    (h : LipschitzWith c (fun x => g x-x)) {x : E} (hg : DifferentiableAt ℝ g x) :
    Function.Bijective (fderiv ℝ g x) := by
  have hn := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h
  change ‖fderiv ℝ (g-id) x‖ ≤ (c:ℝ) at hn
  rw [fderiv_sub hg differentiableAt_id, fderiv_id] at hn
  apply perturbation_bijective (fderiv ℝ g x) hc
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have hb := (fderiv ℝ g x-ContinuousLinearMap.id ℝ E).le_opNorm (y-z)
  have hb' := mul_le_mul_of_nonneg_right hn (norm_nonneg (y-z))
  simpa only [dist_eq_norm,sub_apply,ContinuousLinearMap.id_apply,
    map_sub] using hb.trans hb'

/-- No inverse-derivative certificate is assumed: it is built from the bound. -/
def perturbationDerivativeEquiv {g : E → E} {c : ℝ≥0} (hc : c < 1)
    (h : LipschitzWith c (fun x => g x-x)) {x : E} (hg : DifferentiableAt ℝ g x) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective (fderiv ℝ g x).toLinearMap
    (perturbation_fderiv_bijective hc h hg)).toContinuousLinearEquivOfContinuous
      (fderiv ℝ g x).continuous

/-- Infinite smoothness of the constructed global inverse. -/
theorem perturbationHomeomorph_contDiff_symm {g : E → E} {c : ℝ≥0} (hc : c < 1)
    (h : LipschitzWith c (fun x => g x-x)) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (perturbationHomeomorph g hc h).symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let e := perturbationHomeomorph g hc h
  let D := perturbationDerivativeEquiv hc h (hg.differentiable (by simp) (e.symm y))
  apply e.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := D) (by trivial)
  · exact (hg.differentiable (by simp) (e.symm y)).hasFDerivAt
  · exact hg.contDiffAt

/-- A smooth perturbation is an actual global smooth diffeomorphism. -/
def perturbationDiffeomorph (g : E → E) {c : ℝ≥0} (hc : c < 1)
    (h : LipschitzWith c (fun x => g x-x)) (hg : ContDiff ℝ ∞ g) :
    Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞ where
  toEquiv := (perturbationHomeomorph g hc h).toEquiv
  contMDiff_toFun := hg.contMDiff
  contMDiff_invFun := (perturbationHomeomorph_contDiff_symm hc h hg).contMDiff

section Convolution
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Concrete smoothing of the deviation, leaving the identity term exact. -/
def smoothNearIdentity (φ : ContDiffBump (0 : E)) (g : E → E) : E → E :=
  fun x => x + normalizedConvolution φ (fun y => g y-y) x

omit [CompleteSpace E] in
theorem smoothNearIdentity_contDiff (φ : ContDiffBump (0 : E)) {g : E → E} {c : ℝ≥0}
    (h : LipschitzWith c (fun x => g x-x)) : ContDiff ℝ ∞ (smoothNearIdentity φ g) :=
  contDiff_id.add (normalizedConvolution_contDiff φ h.continuous.locallyIntegrable)

omit [CompleteSpace E] in
theorem smoothNearIdentity_lipschitz_deviation (φ : ContDiffBump (0 : E))
    {g : E → E} {c : ℝ≥0} (h : LipschitzWith c (fun x => g x-x)) :
    LipschitzWith c (fun x => smoothNearIdentity φ g x-x) := by
  simpa only [smoothNearIdentity,add_sub_cancel_left] using normalizedConvolution_lipschitz φ h

theorem smoothNearIdentity_error (φ : ContDiffBump (0 : E)) {g : E → E} {c : ℝ≥0}
    (h : LipschitzWith c (fun x => g x-x)) (x : E) :
    dist (smoothNearIdentity φ g x) (g x) ≤ (c:ℝ)*φ.rOut := by
  have he : dist (smoothNearIdentity φ g x) (g x) =
      dist (normalizedConvolution φ (fun y => g y-y) x) (g x-x) := by
    simp only [smoothNearIdentity,dist_eq_norm]
    congr 1
    abel
  rw [he]
  exact dist_normalizedConvolution_le φ h x

/-- The concrete smoothed map, bundled with its proved smooth global inverse. -/
def smoothNearIdentityDiffeomorph (φ : ContDiffBump (0 : E)) (g : E → E)
    {c : ℝ≥0} (hc : c < 1) (h : LipschitzWith c (fun x => g x-x)) :
    Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞ :=
  perturbationDiffeomorph (smoothNearIdentity φ g) hc
    (smoothNearIdentity_lipschitz_deviation φ h) (smoothNearIdentity_contDiff φ h)

@[simp] theorem smoothNearIdentityDiffeomorph_apply (φ : ContDiffBump (0 : E)) (g : E → E)
    {c : ℝ≥0} (hc : c < 1) (h : LipschitzWith c (fun x => g x-x)) (x : E) :
    smoothNearIdentityDiffeomorph φ g hc h x = smoothNearIdentity φ g x := rfl

/-- Explicit derivative invertibility of the actual convolved map. -/
theorem smoothNearIdentity_fderiv_bijective (φ : ContDiffBump (0 : E))
    {g : E → E} {c : ℝ≥0} (hc : c < 1)
    (h : LipschitzWith c (fun x => g x-x)) (x : E) :
    Function.Bijective (fderiv ℝ (smoothNearIdentity φ g) x) :=
  perturbation_fderiv_bijective hc (smoothNearIdentity_lipschitz_deviation φ h)
    ((smoothNearIdentity_contDiff φ h).differentiable (by simp) x)

/-- All analytic conclusions for this single explicit approximation. -/
theorem smoothNearIdentity_spec (φ : ContDiffBump (0 : E))
    {g : E → E} {c : ℝ≥0} (hc : c < 1)
    (h : LipschitzWith c (fun x => g x-x)) :
    ContDiff ℝ ∞ (smoothNearIdentity φ g) ∧
      LipschitzWith c (fun x => smoothNearIdentity φ g x-x) ∧
      (∀ x, dist (smoothNearIdentity φ g x) (g x) ≤ (c:ℝ)*φ.rOut) ∧
      (∀ x, Function.Bijective (fderiv ℝ (smoothNearIdentity φ g) x)) ∧
      ContDiff ℝ ∞ (smoothNearIdentityDiffeomorph φ g hc h).symm := by
  refine ⟨smoothNearIdentity_contDiff φ h,smoothNearIdentity_lipschitz_deviation φ h,
    smoothNearIdentity_error φ h,smoothNearIdentity_fderiv_bijective φ hc h,?_⟩
  exact perturbationHomeomorph_contDiff_symm hc
    (smoothNearIdentity_lipschitz_deviation φ h) (smoothNearIdentity_contDiff φ h)

end Convolution
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.perturbationHomeomorph,
      ``ExtendibilityPaper.Geometry.perturbation_fderiv_bijective,
      ``ExtendibilityPaper.Geometry.perturbationDerivativeEquiv,
      ``ExtendibilityPaper.Geometry.perturbationHomeomorph_contDiff_symm,
      ``ExtendibilityPaper.Geometry.perturbationDiffeomorph,
      ``ExtendibilityPaper.Geometry.smoothNearIdentityDiffeomorph,
      ``ExtendibilityPaper.Geometry.smoothNearIdentity_spec] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
