import ExtendibilityPaper.Geometry.SmoothLevelManifold
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The genuine smooth normalized-gradient geometry of a regular level

Use the atlas constructed from the scalar function. Its actual normalized
gradient is smooth on the level, orthogonal to every inclusion tangent, and
its manifold derivative is the ambient derivative composed with inclusion.
Ambient normal bounds therefore give intrinsic shape bounds without any
assumed hypersurface or normal field.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem contDiffAt_normal {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {x : E}
    (hx : 0 < ‖fderiv ℝ f x‖) : ContDiffAt ℝ ∞ (normal f) x := by
  let U := {z : E | 0 < ‖fderiv ℝ f z‖}
  have hU : IsOpen U := isOpen_lt continuous_const
    (hf.continuous_fderiv (by simp)).norm
  exact (contDiffOn_normal hf (U := U) (fun _ hz => hz)).contDiffAt (hU.mem_nhds hx)

section Euclidean

variable {d : ℕ} {f : Ambient d → ℝ} {a : ℝ}
  (hf : ContDiff ℝ ∞ f)
  (hreg : ∀ x : {z : Ambient d | f z = a}, 0 < ‖fderiv ℝ f x.val‖)

theorem contMDiff_level_normal :
    letI := levelChartedSpace hf hreg
    ContMDiff (𝓡 (d-1)) (𝓡 d) ∞
      (fun x : {z : Ambient d | f z = a} => normal f x.val) := by
  let := levelChartedSpace hf hreg
  let := level_isManifold hf hreg
  intro x
  exact (contDiffAt_normal hf (hreg x)).contMDiffAt.comp x
    (contMDiff_level_coe hf hreg x)

/-- The normalized gradient as an actual smooth map from the constructed level. -/
def levelNormalMap :
    letI := levelChartedSpace hf hreg
    C^∞⟮𝓡 (d-1), {z : Ambient d | f z = a}; 𝓡 d, Ambient d⟯ := by
  let := levelChartedSpace hf hreg
  exact ⟨fun x => normal f x.val,contMDiff_level_normal hf hreg⟩

theorem level_coe_derivative_kernel (x : {z : Ambient d | f z = a}) :
    letI := levelChartedSpace hf hreg
    ∀ v : TangentSpace (𝓡 (d-1)) x,
      fderiv ℝ f x.val (mfderiv (𝓡 (d-1)) (𝓡 d)
        (fun z : {z : Ambient d | f z = a} => z.val) x v) = 0 := by
  let := levelChartedSpace hf hreg
  let := level_isManifold hf hreg
  have hi := ((contMDiff_level_coe hf hreg).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have hF := ((hf.differentiable (by simp) x.val).hasFDerivAt).hasMFDerivAt
  have hc := hF.comp x hi
  have he : (f ∘ fun z : {z : Ambient d | f z = a} => z.val) = fun _ => a := by
    funext z
    exact z.property
  have hd := hc.mfderiv
  rw [he,mfderiv_const] at hd
  intro v
  have hv := congrArg (fun L : TangentSpace (𝓡 (d-1)) x →L[ℝ] ℝ => L v) hd
  exact hv.symm

theorem level_normal_orthogonal (x : {z : Ambient d | f z = a}) :
    letI := levelChartedSpace hf hreg
    ∀ v : TangentSpace (𝓡 (d-1)) x,
      @inner ℝ (Ambient d) _ (mfderiv (𝓡 (d-1)) (𝓡 d)
        (fun z : {z : Ambient d | f z = a} => z.val) x v : Ambient d) (normal f x.val) = 0 := by
  let := levelChartedSpace hf hreg
  intro v
  rw [real_inner_comm]
  exact normal_orthogonal f x.val (level_coe_derivative_kernel hf hreg x v)

theorem mfderiv_level_normal (x : {z : Ambient d | f z = a}) :
    letI := levelChartedSpace hf hreg
    mfderiv (𝓡 (d-1)) (𝓡 d) (fun z : {z : Ambient d | f z = a} => normal f z.val) x =
      (fderiv ℝ (normal f) x.val).comp
        (mfderiv (𝓡 (d-1)) (𝓡 d) (fun z : {z : Ambient d | f z = a} => z.val) x) := by
  let := levelChartedSpace hf hreg
  let := level_isManifold hf hreg
  have hi := ((contMDiff_level_coe hf hreg).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have hn := ((contDiffAt_normal hf (hreg x)).differentiableAt (by simp)).hasFDerivAt
  exact (hn.hasMFDerivAt.comp x hi).mfderiv

theorem level_normal_derivative_bound (x : {z : Ambient d | f z = a}) {K : ℝ}
    (hK : ‖fderiv ℝ (normal f) x.val‖ ≤ K) :
    letI := levelChartedSpace hf hreg
    ∀ v : TangentSpace (𝓡 (d-1)) x,
      @norm (Ambient d) _ (mfderiv (𝓡 (d-1)) (𝓡 d) (fun z : {z : Ambient d | f z = a} => normal f z.val) x v) ≤
        K * @norm (Ambient d) _ (mfderiv (𝓡 (d-1)) (𝓡 d) (fun z : {z : Ambient d | f z = a} => z.val) x v) := by
  let := levelChartedSpace hf hreg
  intro v
  rw [mfderiv_level_normal hf hreg]
  change ‖fderiv ℝ (normal f) x.val
    (mfderiv (𝓡 (d-1)) (𝓡 d) (fun z : {z : Ambient d | f z = a} => z.val) x v)‖ ≤ _
  exact ((fderiv ℝ (normal f) x.val).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

end Euclidean
end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevel.contDiffAt_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevel.contMDiff_level_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevel.levelNormalMap,
      ``ExtendibilityPaper.Geometry.SmoothLevel.level_coe_derivative_kernel,
      ``ExtendibilityPaper.Geometry.SmoothLevel.level_normal_orthogonal,
      ``ExtendibilityPaper.Geometry.SmoothLevel.mfderiv_level_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevel.level_normal_derivative_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
