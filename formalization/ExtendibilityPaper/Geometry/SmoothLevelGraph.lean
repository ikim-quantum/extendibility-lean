import ExtendibilityPaper.Geometry.SmoothLevelNormal
import ExtendibilityPaper.Geometry.TameGrowthNormalFrame
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Actual smooth local graphs at regular scalar levels

The implicit-function theorem constructs the graph in the frame of the
normalized gradient. Its height and first derivative vanish at the base.
No smooth level-set manifold or chart is supplied as an assumption.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem exists_local_smooth_level_graph {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : E} (hx : 0 < ‖fderiv ℝ f x‖) :
    ∃ ψ : normalHyperplane (normal f x) → ℝ,
      ψ 0 = 0 ∧ ContDiffAt ℝ ∞ ψ 0 ∧ HasFDerivAt (𝕜 := ℝ) ψ 0 0 ∧
      ∀ᶠ p in 𝓝 (0 : normalHyperplane (normal f x) × ℝ),
        f (x+(p.1 : E)+p.2 • normal f x) = f x ↔ ψ p.1 = p.2 := by
  let n := normal f x
  let c := ‖fderiv ℝ f x‖
  have hc : 0 < c := hx
  have hn : ‖n‖ = 1 := norm_normal f hx
  let V := normalHyperplane n
  let : CompleteSpace V := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let e : (V × ℝ) ≃L[ℝ] E := normalFrame n hn
  let F : V × ℝ → ℝ := fun p => f (x+e p)
  have hF : ContDiffAt ℝ ∞ F 0 :=
    hf.contDiffAt.comp (0 : V × ℝ) (contDiffAt_const.add e.contDiff.contDiffAt)
  have hgrad : scalarGradient f x = c • n := by
    dsimp only [c,n,normal]
    rw [smul_smul,norm_scalarGradient,mul_inv_cancel₀ hx.ne',one_smul]
  have hFd : HasFDerivAt F (c • ContinuousLinearMap.snd ℝ V ℝ) 0 := by
    have hd : HasFDerivAt f (fderiv ℝ f x) (x+e (0 : V × ℝ)) := by
      simpa only [map_zero,add_zero] using
        (hf.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)
    have hg := hd.comp (0 : V × ℝ) (e.hasFDerivAt.const_add x)
    convert hg using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro p
      change c*p.2 = (fderiv ℝ f x) (e p)
      rw [← inner_scalarGradient,hgrad,real_inner_smul_left,inner_normalFrame]
  have hD : fderiv ℝ F 0 = c • ContinuousLinearMap.snd ℝ V ℝ := hFd.fderiv
  have hinv : (fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ V ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      simp [hD,smul_smul,hc.ne']
    · ext
      simp [hD,smul_smul,hc.ne']
  have hhorizontal : fderiv ℝ F 0 ∘L ContinuousLinearMap.inl ℝ V ℝ = 0 := by
    ext v
    simp [hD]
  let ψ : V → ℝ := hF.implicitFunction (by simp) hinv
  refine ⟨ψ,?_,?_,?_,?_⟩
  · exact hF.implicitFunction_apply_self (by simp) hinv
  · exact hF.contDiffAt_implicitFunction (by simp) hinv
  · have hd := (hF.hasStrictFDerivAt_implicitFunction (by simp) hinv).hasFDerivAt
    simpa only [hhorizontal,ContinuousLinearMap.comp_zero,neg_zero,Prod.fst_zero] using hd
  · filter_upwards [hF.eventually_apply_eq_iff_implicitFunction (by simp) hinv] with p hp
    have he : F 0 = f x := by simp [F]
    rw [he] at hp
    change f (x+((p.1 : E)+p.2 • n)) = f x ↔ ψ p.1 = p.2 at hp
    simpa only [n,← add_assoc] using hp

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.SmoothLevel.exists_local_smooth_level_graph do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in the actual smooth level graph"
