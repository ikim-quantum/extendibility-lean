import ExtendibilityPaper.Geometry.NearestPointAnnulus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth unit normals of regular scalar levels

The normal is the actual normalized Riesz representative of the derivative.
A positive gradient bound and a Lipschitz derivative give quantitative
normal and curvature bounds. These are analytic consequences, not fields
asserting the existence of a hypersurface or a tubular neighborhood.
-/

noncomputable section
open Set Metric Topology
open scoped InnerProductSpace ContDiff NNReal

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual Riesz representative of the scalar derivative. -/
def scalarGradient (f : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)

/-- The normalized gradient, with the usual zero convention away from
regular points. All unit-normal conclusions explicitly require nonzero gradient. -/
def normal (f : E → ℝ) (x : E) : E :=
  ‖scalarGradient f x‖⁻¹ • scalarGradient f x

@[simp] theorem norm_scalarGradient (f : E → ℝ) (x : E) :
    ‖scalarGradient f x‖ = ‖fderiv ℝ f x‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map _

theorem inner_scalarGradient (f : E → ℝ) (x v : E) :
    ⟪scalarGradient f x,v⟫_ℝ = (fderiv ℝ f x) v := by
  exact congrArg (fun L : E →L[ℝ] ℝ => L v)
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ f x))

theorem norm_normal (f : E → ℝ) {x : E} (hx : 0 < ‖fderiv ℝ f x‖) :
    ‖normal f x‖ = 1 := by
  rw [normal,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    norm_scalarGradient,inv_mul_cancel₀ hx.ne']

/-- The normal annihilates every actual tangent vector in the derivative kernel. -/
theorem normal_orthogonal (f : E → ℝ) (x : E) {v : E} (hv : (fderiv ℝ f x) v = 0) :
    ⟪normal f x,v⟫_ℝ = 0 := by
  rw [normal,real_inner_smul_left,inner_scalarGradient,hv,mul_zero]

theorem contDiff_scalarGradient {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scalarGradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (hf.fderiv_right (by simp))

/-- The actual normal is C∞ wherever the scalar gradient does not vanish. -/
theorem contDiffOn_normal {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {U : Set E}
    (hU : ∀ x ∈ U, 0 < ‖fderiv ℝ f x‖) : ContDiffOn ℝ ∞ (normal f) U := by
  have hg := (contDiff_scalarGradient hf).contDiffOn (s := U)
  have hne : ∀ x ∈ U, scalarGradient f x ≠ 0 := by
    intro x hx
    apply norm_ne_zero_iff.mp
    rw [norm_scalarGradient]
    exact (hU x hx).ne'
  exact ((hg.norm ℝ hne).inv (fun x hx => norm_ne_zero_iff.mpr (hne x hx))).smul hg

theorem lipschitzOnWith_scalarGradient {f : E → ℝ} {U : Set E} {K : ℝ≥0}
    (hLip : LipschitzOnWith K (fderiv ℝ f) U) :
    LipschitzOnWith K (scalarGradient f) U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hd : dist (scalarGradient f x) (scalarGradient f y) =
      dist (fderiv ℝ f x) (fderiv ℝ f y) :=
    (InnerProductSpace.toDual ℝ E).symm.isometry.dist_eq _ _
  rw [hd]
  exact hLip.dist_le_mul x hx y hy

/-- Quantitative normal control follows from the proved normalization
inequality and the actual derivative bound. -/
theorem lipschitzOnWith_normal {f : E → ℝ} {U : Set E} {K : ℝ≥0} {a : ℝ}
    (ha : 0 < a) (hgrad : ∀ x ∈ U, a ≤ ‖fderiv ℝ f x‖)
    (hLip : LipschitzOnWith K (fderiv ℝ f) U) :
    LipschitzOnWith ⟨2*(K : ℝ)/a,by positivity⟩ (normal f) U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hxg : a ≤ ‖scalarGradient f x‖ := by rw [norm_scalarGradient]; exact hgrad x hx
  have hyg : a ≤ ‖scalarGradient f y‖ := by rw [norm_scalarGradient]; exact hgrad y hy
  have hb := NearestPoint.norm_normalized_sub_le_two_div ha hxg hyg
  have hl := (lipschitzOnWith_scalarGradient hLip).dist_le_mul x hx y hy
  rw [dist_eq_norm] at hl
  rw [dist_eq_norm]
  calc
    _ ≤ (2/a)*‖scalarGradient f x-scalarGradient f y‖ := hb
    _ ≤ (2/a)*((K : ℝ)*dist x y) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (2*(K : ℝ)/a)*dist x y := by ring

/-- The differential of the actual unit normal has the corresponding
operator-norm bound on an open region. -/
theorem norm_fderiv_normal_le {f : E → ℝ} {U : Set E} {K : ℝ≥0} {a : ℝ}
    (ha : 0 < a) (hgrad : ∀ x ∈ U, a ≤ ‖fderiv ℝ f x‖)
    (hLip : LipschitzOnWith K (fderiv ℝ f) U) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ‖fderiv ℝ (normal f) x‖ ≤ 2*(K : ℝ)/a :=
  norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hx) (lipschitzOnWith_normal ha hgrad hLip)

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevel.norm_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_orthogonal,
      ``ExtendibilityPaper.Geometry.SmoothLevel.contDiffOn_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevel.lipschitzOnWith_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevel.norm_fderiv_normal_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
