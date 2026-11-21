import ExtendibilityPaper.Geometry.NormalOffset
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Quantitative tangential projection

A tangent vector orthogonal to a moving normal loses at most the change in
normal times its length when projected onto a fixed tangent hyperplane.
The resulting lower bound proves injectivity of the projected boundary
derivative; no chart existence or uniform chart radius is assumed.
-/

noncomputable section
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

section Linear

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]

/-- Ambient-valued projection perpendicular to a unit normal. -/
def horizontalProjection (n₀ : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ n₀).smulRight n₀

@[simp]
theorem horizontalProjection_apply (n₀ v : E) :
    horizontalProjection n₀ v = v - (inner ℝ n₀ v) • n₀ := rfl

/-- The fixed tangent hyperplane, as an actual submodule. -/
def normalHyperplane (n₀ : E) : Submodule ℝ E := (ℝ ∙ n₀)ᗮ

theorem horizontalProjection_mem (n₀ : E) (hn₀ : ‖n₀‖ = 1) (v : E) :
    horizontalProjection n₀ v ∈ normalHyperplane n₀ := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  simp [horizontalProjection_apply, inner_sub_right, inner_smul_right,
    hn₀]

/-- Projection with codomain the fixed tangent hyperplane. -/
def projectionToHyperplane (n₀ : E) (hn₀ : ‖n₀‖ = 1) : E →L[ℝ] normalHyperplane n₀ :=
  (horizontalProjection n₀).codRestrict (normalHyperplane n₀)
    (horizontalProjection_mem n₀ hn₀)

@[simp]
theorem coe_projectionToHyperplane (n₀ : E) (hn₀ : ‖n₀‖ = 1) (v : E) :
    (projectionToHyperplane n₀ hn₀ v : E) = horizontalProjection n₀ v := rfl

/-- Orthogonality to the moving normal controls the fixed-normal component. -/
theorem abs_inner_le_normal_variation {n n₀ v : E} {η : ℝ}
    (hv : inner ℝ n v = 0) (hn : ‖n - n₀‖ ≤ η) :
    |inner ℝ n₀ v| ≤ η * ‖v‖ := by
  have he : inner ℝ n₀ v = inner ℝ (n₀ - n) v := by
    rw [inner_sub_left, hv, sub_zero]
  rw [he]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (by simpa only [norm_sub_rev] using hn) (norm_nonneg v))

/-- Quantitative lower bound for tangent projection. Only the fixed normal
must have unit length; the moving normal supplies the orthogonality relation. -/
theorem horizontalProjection_lower_bound {n n₀ v : E} {η : ℝ}
    (hn₀ : ‖n₀‖ = 1) (hv : inner ℝ n v = 0) (hn : ‖n - n₀‖ ≤ η) :
    (1 - η) * ‖v‖ ≤ ‖horizontalProjection n₀ v‖ := by
  have hi := abs_inner_le_normal_variation hv hn
  have hnorm : ‖(inner ℝ n₀ v) • n₀‖ ≤ η * ‖v‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, hn₀, mul_one] using hi
  have htriangle : ‖v‖ ≤ ‖horizontalProjection n₀ v‖ + ‖(inner ℝ n₀ v) • n₀‖ := by
    calc
      ‖v‖ = ‖horizontalProjection n₀ v + (inner ℝ n₀ v) • n₀‖ := by
        rw [horizontalProjection_apply, sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  nlinarith

/-- In the half-normal-variation regime, tangent projection has inverse norm
at most two on its image. -/
theorem norm_le_two_mul_horizontalProjection {n n₀ v : E}
    (hn₀ : ‖n₀‖ = 1) (hv : inner ℝ n v = 0) (hn : ‖n - n₀‖ ≤ 1 / 2) :
    ‖v‖ ≤ 2 * ‖horizontalProjection n₀ v‖ := by
  have h := horizontalProjection_lower_bound hn₀ hv hn
  nlinarith

/-- Projection onto a sufficiently close fixed normal preserves injectivity
of every injective tangent-valued continuous linear map. -/
theorem horizontalProjection_comp_injective (A : V →L[ℝ] E)
    (hA : Function.Injective A) {n n₀ : E} (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ v, inner ℝ n (A v) = 0) (hn : ‖n - n₀‖ < 1) :
    Function.Injective ((horizontalProjection n₀).comp A) := by
  intro v w hvw
  have hz : horizontalProjection n₀ (A (v - w)) = 0 := by
    change ((horizontalProjection n₀).comp A) (v - w) = 0
    rw [map_sub, hvw, sub_self]
  have h := horizontalProjection_lower_bound hn₀ (horth (v - w)) (le_refl ‖n - n₀‖)
  rw [hz, norm_zero] at h
  have hnorm : ‖A (v - w)‖ = 0 := by
    have hnonneg := norm_nonneg (A (v - w))
    nlinarith
  apply hA
  have he := norm_eq_zero.mp hnorm
  simpa only [map_sub, sub_eq_zero] using he

/-- The injective projected derivative lands in the actual fixed tangent
hyperplane, suitable for a chart constructed by the inverse function theorem. -/
theorem projectionToHyperplane_comp_injective (A : V →L[ℝ] E)
    (hA : Function.Injective A) {n n₀ : E} (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ v, inner ℝ n (A v) = 0) (hn : ‖n - n₀‖ < 1) :
    Function.Injective ((projectionToHyperplane n₀ hn₀).comp A) := by
  intro v w hvw
  apply horizontalProjection_comp_injective A hA hn₀ horth hn
  exact congrArg Subtype.val hvw

end Linear

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

namespace ImmersedRegion

/-- The actual boundary map projected into the tangent hyperplane at `y`. -/
def projectedBoundary (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N) :
    N → normalHyperplane (normal.map y) :=
  (projectionToHyperplane (normal.map y) (normal.norm_one y)) ∘ f.boundaryMap

/-- The projected derivative, in the fixed hyperplane's canonical tangent coordinates. -/
abbrev projectedBoundaryDerivative (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) :
    TangentSpace (𝓡 (d - 1)) x →L[ℝ] normalHyperplane (normal.map y) :=
  mfderiv (𝓡 (d - 1)) (modelWithCornersSelf ℝ (normalHyperplane (normal.map y)))
    (f.projectedBoundary normal y) x

/-- Chain-rule computation of the projected boundary derivative. -/
theorem projectedBoundary_mfderiv (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) :
    mfderiv (𝓡 (d - 1)) (modelWithCornersSelf ℝ (normalHyperplane (normal.map y)))
      (f.projectedBoundary normal y) x =
      (projectionToHyperplane (normal.map y) (normal.norm_one y)).comp
        (f.boundaryDerivative x) := by
  rw [projectedBoundary, mfderiv_comp x
    (projectionToHyperplane (normal.map y) (normal.norm_one y)).mdifferentiableAt
    (f.boundaryMap.contMDiff.mdifferentiableAt (by simp))]
  rw [(projectionToHyperplane (normal.map y) (normal.norm_one y)).hasMFDerivAt.mfderiv]
  rfl

/-- Nearby normals make the derivative of the actual projected boundary
injective. This is the differential input to constructing a local graph chart. -/
theorem projectedBoundary_differential_injective (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) (hclose : ‖normal.map x - normal.map y‖ < 1) :
    Function.Injective
      (mfderiv (𝓡 (d - 1)) (modelWithCornersSelf ℝ (normalHyperplane (normal.map y)))
        (f.projectedBoundary normal y) x) := by
  rw [projectedBoundary_mfderiv]
  apply projectionToHyperplane_comp_injective (f.boundaryDerivative x)
    (f.boundaryDerivative_injective x) (normal.norm_one y) _ hclose
  intro v
  simpa only [real_inner_comm] using normal.orthogonal x v

/-- A uniform factor-two inverse estimate for the actual projected boundary
derivative in the half-normal-variation regime. -/
theorem boundaryDerivative_norm_le_two_mul_projected
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y x : N)
    (hclose : ‖normal.map x - normal.map y‖ ≤ 1 / 2)
    (v : TangentSpace (𝓡 (d - 1)) x) :
    ‖f.boundaryDerivative x v‖ ≤ 2 *
      ‖f.projectedBoundaryDerivative normal y x v‖ := by
  have he : f.projectedBoundaryDerivative normal y x =
      (projectionToHyperplane (normal.map y) (normal.norm_one y)).comp
        (f.boundaryDerivative x) := f.projectedBoundary_mfderiv normal y x
  rw [he]
  exact norm_le_two_mul_horizontalProjection (normal.norm_one y)
    (by simpa only [real_inner_comm] using normal.orthogonal x v) hclose

end ImmersedRegion
end ExtendibilityPaper.Geometry
