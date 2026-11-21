import ExtendibilityPaper.Geometry.NormalOffset
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Curvature of actual parallel hypersurfaces

The same unit normal is orthogonal to every normal-offset tangent space.
At signed offset `t` the curvature radius is at least `R - |t|`; in
particular, offsets of size at most `R / 2` have curvature at most `2 / R`.
These are local differential statements and assert no global embedding.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N}

/-- The actual offset derivative, with the canonical ambient tangent space
written explicitly so its Euclidean norm and inner product are available. -/
abbrev normalOffsetDerivative (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (t : ℝ) (x : N) : TangentSpace (𝓡 (d - 1)) x →L[ℝ] Ambient d :=
  mfderiv (𝓡 (d - 1)) (𝓡 d) (f.normalOffset normal t) x

theorem normalOffsetDerivative_eq (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (t : ℝ) (x : N) :
    f.normalOffsetDerivative normal t x = f.boundaryDerivative x + t • normal.derivative x :=
  f.normalOffset_mfderiv normal t x

/-- Differentiating the unit-length identity on the actual source manifold
makes its normal derivative tangent to the unit sphere. -/
theorem UnitNormal.derivative_orthogonal (normal : f.UnitNormal) (x : N)
    (v : TangentSpace (𝓡 (d - 1)) x) :
    inner ℝ (normal.map x) (normal.derivative x v) = 0 := by
  have hn := (normal.map.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have hs := (hasStrictFDerivAt_norm_sq (normal.map x)).hasFDerivAt.hasMFDerivAt.comp x hn
  have he : (fun z : N => ‖normal.map z‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext z
    rw [normal.norm_one z]
    norm_num
  change HasMFDerivAt (𝓡 (d - 1)) 𝓘(ℝ, ℝ)
    (fun z : N => ‖normal.map z‖ ^ 2) x
    ((2 • innerSL ℝ (normal.map x)).comp (normal.derivative x)) at hs
  rw [he] at hs
  have hD : (0 : TangentSpace (𝓡 (d - 1)) x →L[ℝ] ℝ) =
      (2 • innerSL ℝ (normal.map x)).comp (normal.derivative x) := by
    have h := hs.mfderiv
    rw [mfderiv_const] at h
    exact h
  have hv := congrArg (fun D : TangentSpace (𝓡 (d - 1)) x →L[ℝ] ℝ => D v) hD
  simp only [zero_apply, ContinuousLinearMap.comp_apply,
    two_smul, add_apply, innerSL_apply_apply] at hv
  linarith

/-- The original unit normal remains orthogonal to the actual derivative
of every parallel hypersurface. -/
theorem normalOffset_derivative_orthogonal (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (t : ℝ) (x : N)
    (v : TangentSpace (𝓡 (d - 1)) x) :
    inner ℝ (f.normalOffsetDerivative normal t x v)
      (normal.map x) = 0 := by
  rw [normalOffsetDerivative_eq]
  simp only [add_apply, smul_apply,
    inner_add_left, real_inner_smul_left, normal.orthogonal, zero_add]
  rw [real_inner_comm, normal.derivative_orthogonal, mul_zero]

/-- The curvature estimate for the actual normal-offset derivative.
No coordinate reparametrization or global injectivity is assumed. -/
theorem CurvatureBound.normalOffset_curvature_estimate
    {normal : f.UnitNormal} {R : ℝ} (hc : f.CurvatureBound normal R)
    (t : ℝ) (x : N) (v : TangentSpace (𝓡 (d - 1)) x) :
    (R - |t|) * ‖normal.derivative x v‖ ≤
      ‖(f.normalOffsetDerivative normal t x v)‖ := by
  rw [normalOffsetDerivative_eq]
  simp only [add_apply, smul_apply]
  have htri : ‖f.boundaryDerivative x v‖ ≤
      ‖f.boundaryDerivative x v + t • normal.derivative x v‖ +
        |t| * ‖normal.derivative x v‖ := by
    have h := norm_sub_le (f.boundaryDerivative x v + t • normal.derivative x v)
      (t • normal.derivative x v)
    simpa only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] using h
  nlinarith [hc x v]

/-- Inside half the original curvature radius, the parallel hypersurface
has curvature radius at least half the original one. -/
theorem CurvatureBound.normalOffset_half_radius
    {normal : f.UnitNormal} {R t : ℝ} (hc : f.CurvatureBound normal R)
    (ht : |t| ≤ R/2) (x : N) (v : TangentSpace (𝓡 (d - 1)) x) :
    (R/2) * ‖normal.derivative x v‖ ≤
      ‖(f.normalOffsetDerivative normal t x v)‖ := by
  have h := hc.normalOffset_curvature_estimate t x v
  nlinarith [norm_nonneg (normal.derivative x v)]

/-- The usual curvature-at-most-`2 / R` formulation. -/
theorem CurvatureBound.normalOffset_curvature_le_two_div
    {normal : f.UnitNormal} {R t : ℝ} (hc : f.CurvatureBound normal R)
    (hR : 0 < R) (ht : |t| ≤ R/2) (x : N)
    (v : TangentSpace (𝓡 (d - 1)) x) :
    ‖normal.derivative x v‖ ≤
      (2/R) * ‖(f.normalOffsetDerivative normal t x v)‖ := by
  have h := hc.normalOffset_half_radius ht x v
  rw [div_mul_eq_mul_div, le_div_iff₀ hR]
  nlinarith

/-- The half-radius offset is an actual immersion with the original unit
normal and the explicit half-radius curvature estimate. -/
theorem CurvatureBound.normalOffset_half_radius_regular
    {normal : f.UnitNormal} {R t : ℝ} (hc : f.CurvatureBound normal R)
    (hR : 0 < R) (ht : |t| ≤ R/2) (x : N) :
    Function.Injective (mfderiv (𝓡 (d - 1)) (𝓡 d) (f.normalOffset normal t) x) ∧
      ‖normal.map x‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 (d - 1)) x,
        inner ℝ (f.normalOffsetDerivative normal t x v)
          (normal.map x) = 0 ∧
        (R/2) * ‖normal.derivative x v‖ ≤
          ‖(f.normalOffsetDerivative normal t x v)‖ := by
  refine ⟨hc.normalOffset_differential_injective (by linarith) x,normal.norm_one x,?_⟩
  intro v
  exact ⟨f.normalOffset_derivative_orthogonal normal t x v,
    hc.normalOffset_half_radius ht x v⟩

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalOffsetDerivative_eq,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.UnitNormal.derivative_orthogonal,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalOffset_derivative_orthogonal,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.normalOffset_curvature_estimate,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.normalOffset_half_radius,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.normalOffset_curvature_le_two_div,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.normalOffset_half_radius_regular] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
