import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Inverse distance bounds imply invertible derivatives

A local lower distance estimate passes to the actual derivative by the
rescaled directional limit. In equal finite dimensions the resulting
injective derivative is a continuous linear equivalence. The inverse
function theorem then gives open local inverse neighborhoods, rather than
assuming their existence.
-/

noncomputable section

open Set Filter Topology
open scoped Topology ContDiff

namespace ExtendibilityPaper.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An eventual radial inverse distance estimate passes to the derivative
with exactly the same constant. Only differentiability at the basepoint is
needed; no finite-dimensional or smoothness assumption is used here. -/
theorem norm_le_mul_norm_derivative_of_inverse_bound
    {G : E → F} {A : E →L[ℝ] F} {x : E} {L : ℝ}
    (hG : HasFDerivAt G A x)
    (hinverse : ∀ᶠ z in 𝓝 x, dist z x ≤ L * dist (G z) (G x)) (v : E) :
    ‖v‖ ≤ L * ‖A v‖ := by
  have hpath : Tendsto (fun t : ℝ => x + t⁻¹ • v) atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds.add ((tendsto_inv_atTop_zero :
        Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 (0 : ℝ))).smul_const v))
  have hlim : Tendsto (fun t : ℝ => L * ‖t • (G (x + t⁻¹ • v) - G x)‖)
      atTop (𝓝 (L * ‖A v‖)) :=
    (hG.lim v tendsto_norm_atTop_atTop).norm.const_mul L
  apply ge_of_tendsto hlim
  filter_upwards [hpath.eventually hinverse, eventually_gt_atTop (0 : ℝ)] with t ht htpos
  have htne : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr htpos.ne'
  have hdist : ‖t⁻¹ • v‖ ≤ L * ‖G (x + t⁻¹ • v) - G x‖ := by
    simpa only [dist_eq_norm, add_sub_cancel_left] using ht
  calc
    ‖v‖ = ‖t‖ * ‖t⁻¹ • v‖ := by
      rw [norm_smul, norm_inv, ← mul_assoc, mul_inv_cancel₀ htne, one_mul]
    _ ≤ ‖t‖ * (L * ‖G (x + t⁻¹ • v) - G x‖) :=
      mul_le_mul_of_nonneg_left hdist (norm_nonneg t)
    _ = L * ‖t • (G (x + t⁻¹ • v) - G x)‖ := by
      rw [norm_smul]
      ring

/-- The derivative is injective whenever a radial inverse distance bound
holds near the point. -/
theorem derivative_injective_of_inverse_bound
    {G : E → F} {A : E →L[ℝ] F} {x : E} {L : ℝ}
    (hG : HasFDerivAt G A x)
    (hinverse : ∀ᶠ z in 𝓝 x, dist z x ≤ L * dist (G z) (G x)) :
    Function.Injective A := by
  intro v w hvw
  have h := norm_le_mul_norm_derivative_of_inverse_bound hG hinverse (v - w)
  rw [map_sub, hvw, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- A lower distance bound on a neighborhood forces injectivity of the actual
Fréchet derivative. -/
theorem fderiv_injective_of_inverse_bound_at
    {G : E → F} {x : E} {U : Set E} {L : ℝ}
    (hG : DifferentiableAt ℝ G x) (hU : U ∈ 𝓝 x)
    (hinverse : ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ L * dist (G a) (G b)) :
    Function.Injective (fderiv ℝ G x) := by
  apply derivative_injective_of_inverse_bound hG.hasFDerivAt
  filter_upwards [hU] with z hz
  exact hinverse z hz x (mem_of_mem_nhds hU)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- In equal finite dimensions the lower distance bound supplies an actual
smooth local inverse via the inverse function theorem. -/
theorem exists_smooth_localInverse_of_inverse_bound
    {G : E → F} {x : E} {U : Set E} {L : ℝ}
    (hG : ContDiffAt ℝ ∞ G x) (hU : U ∈ 𝓝 x)
    (hinverse : ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ L * dist (G a) (G b))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ e : OpenPartialHomeomorph E F,
      (e : E → F) = G ∧ x ∈ e.source ∧ ContDiffAt ℝ ∞ e.symm (G x) := by
  let A := fderiv ℝ G x
  have hA : Function.Injective A :=
    fderiv_injective_of_inverse_bound_at (hG.differentiableAt (by simp)) hU hinverse
  let equiv := (A.toLinearMap.linearEquivOfInjective hA hdim).toContinuousLinearEquiv
  have hderiv : HasFDerivAt G equiv.toContinuousLinearMap x := by
    convert (hG.differentiableAt (by simp)).hasFDerivAt using 1
    ext v
    rfl
  refine ⟨hG.toOpenPartialHomeomorph G hderiv (by simp), rfl,
    hG.mem_toOpenPartialHomeomorph_source hderiv (by simp), ?_⟩
  exact hG.to_localInverse hderiv (by simp)

/-- A smooth map on an open set with a lower distance bound is a local
homeomorphism throughout that set, when source and target dimensions agree. -/
theorem isLocalHomeomorphOn_of_contDiffOn_of_inverse_bound
    {G : E → F} {U : Set E} {L : ℝ}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hinverse : ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ L * dist (G a) (G b))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    IsLocalHomeomorphOn G U := by
  intro x hx
  obtain ⟨e, he, hx, _⟩ := exists_smooth_localInverse_of_inverse_bound
    ((hG x hx).contDiffAt (hU.mem_nhds hx)) (hU.mem_nhds hx) hinverse hdim
  exact ⟨e, hx, he.symm⟩

end ExtendibilityPaper.Geometry
