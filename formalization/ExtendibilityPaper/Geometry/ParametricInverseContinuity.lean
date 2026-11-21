import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-! Continuity of actual parameter-dependent inverses follows from a common
inverse estimate. Independently chosen auxiliary extensions do not have to
vary continuously. The parameter is an arbitrary topological space, so the
statement applies unchanged at boundaries and corners of parameter domains. -/

open Set Filter Topology
open scoped NNReal

namespace ExtendibilityPaper.Geometry

/-- A selected solution of a continuous family of equations is continuous
when the source-variable inverse estimate is uniform nearby. -/
theorem continuousWithinAt_inverse_of_uniform_estimate
    {P X Y : Type*} [TopologicalSpace P] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (G : P → X → Y) (J : P → X) (y : P → Y)
    {T : Set P} {p : P} {S : Set X} (K : ℝ)
    (hJp : J p ∈ S) (hJ : ∀ᶠ q in 𝓝[T] p, J q ∈ S)
    (hbound : ∀ᶠ q in 𝓝[T] p, ∀ x ∈ S, ∀ z ∈ S,
      dist x z ≤ K * dist (G q x) (G q z))
    (hGp : ContinuousWithinAt (fun q => G q (J p)) T p)
    (hy : ContinuousWithinAt y T p)
    (hright : ∀ᶠ q in 𝓝[T] p, G q (J q) = y q)
    (hrightp : G p (J p) = y p) : ContinuousWithinAt J T p := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun q => K * dist (y q) (G q (J p))) (𝓝[T] p) (𝓝 0) := by
    simpa only [hrightp, dist_self, mul_zero] using
      (tendsto_const_nhds.mul (hy.dist hGp))
  apply squeeze_zero' (Eventually.of_forall fun q => dist_nonneg) ?_ hlim
  filter_upwards [hJ, hbound, hright] with q hq hqbound hqright
  simpa only [hqright] using hqbound (J q) hq (J p) hJp

/-- A common approximation to one invertible linear map supplies the
uniform inverse estimate, without an inverse continuity hypothesis. -/
theorem continuousWithinAt_inverse_of_approximatesLinearOn
    {P E F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : P → E → F) (J : P → E) (y : P → F)
    {T : Set P} {p : P} {S : Set E} (A : E ≃L[ℝ] F) {c : ℝ≥0}
    (hc : Subsingleton E ∨ c < ‖A.symm.toContinuousLinearMap‖₊⁻¹)
    (hJp : J p ∈ S) (hJ : ∀ᶠ q in 𝓝[T] p, J q ∈ S)
    (hG : ∀ᶠ q in 𝓝[T] p, ApproximatesLinearOn (G q) A.toContinuousLinearMap S c)
    (hGp : ContinuousWithinAt (fun q => G q (J p)) T p)
    (hy : ContinuousWithinAt y T p)
    (hright : ∀ᶠ q in 𝓝[T] p, G q (J q) = y q)
    (hrightp : G p (J p) = y p) : ContinuousWithinAt J T p := by
  apply continuousWithinAt_inverse_of_uniform_estimate G J y
    ((‖A.symm.toContinuousLinearMap‖₊⁻¹ - c)⁻¹ : ℝ≥0) hJp hJ ?_ hGp hy hright hrightp
  filter_upwards [hG] with q hq x hx z hz
  exact (hq.antilipschitz hc).le_mul_dist ⟨x, hx⟩ ⟨z, hz⟩

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.continuousWithinAt_inverse_of_uniform_estimate,
      ``ExtendibilityPaper.Geometry.continuousWithinAt_inverse_of_approximatesLinearOn] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
