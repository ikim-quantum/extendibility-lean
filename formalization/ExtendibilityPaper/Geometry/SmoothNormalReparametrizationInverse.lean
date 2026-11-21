import ExtendibilityPaper.Geometry.SmoothNormalReparametrization
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Joint smoothness of the actual scalar normal-coordinate inverse

The inverse is a literal inverse-function choice. A larger injectivity strip
provides an open neighborhood of every point of the closed admissible strip.
The scalar implicit function theorem then identifies this actual inverse with
a smooth germ; the derivative margin at the admissible endpoints is retained.
-/

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff Manifold NNReal
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.Geometry.SmoothNormalReparametrization

variable {b : ℝ} (hb : 0 < b)

/-- A total function agreeing with the actual inverse on every admissible fiber. -/
def inverse (a t : ℝ) : ℝ := Function.invFun (reparametrize hb a) t

theorem inverse_eq_homeomorph (a : ℝ) (ha : |a| ≤ b/2) (t : ℝ) :
    inverse hb a t = (homeomorph hb a ha).symm t := by
  exact congrFun (Function.invFun_eq_of_injective_of_rightInverse
    (homeomorph hb a ha).injective (homeomorph hb a ha).apply_symm_apply) t

private theorem displacement_lipschitz_extended (a : ℝ) (ha : |a| ≤ 5*b/8) :
    LipschitzWith (5/6 : ℝ≥0) (fun t => reparametrize hb a t-t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (lipschitz_cutoff hb).dist_le_mul x y
  have hc : |a| *(4/(3*b)) ≤ 5/6 := by
    rw [show |a| *(4/(3*b)) = (4*|a|)/(3*b) by ring]
    apply (div_le_iff₀ (by positivity : 0 < 3*b)).mpr
    nlinarith
  simp only [reparametrize,add_sub_cancel_left,Real.dist_eq,← mul_sub,abs_mul] at h ⊢
  calc
    _ ≤ |a| * ((4/(3*b))*|x-y|) := mul_le_mul_of_nonneg_left h (abs_nonneg a)
    _ = (|a| *(4/(3*b)))*|x-y| := by ring
    _ ≤ (5/6)*|x-y| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)

private theorem reparametrize_injective_extended (a : ℝ) (ha : |a| ≤ 5*b/8) :
    Function.Injective (reparametrize hb a) :=
  (perturbation_bijective _ (by norm_num : (5/6 : ℝ≥0) < 1)
    (displacement_lipschitz_extended hb a ha)).1

/-- Actual ambient C∞ smoothness at every point of the full closed
admissible strip, including its two height endpoints. -/
theorem contDiffAt_inverse {p : ℝ × ℝ} (hp : |p.1| ≤ b/2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => inverse hb q.1 q.2) p := by
  let u : ℝ := (homeomorph hb p.1 hp).symm p.2
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q => reparametrize hb q.1.1 q.2-q.1.2
  have hG : ContDiff ℝ ∞ G :=
    ((contDiff_reparametrize hb).comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd
  have hzero : G (p,u) = 0 := by
    change homeomorph hb p.1 hp ((homeomorph hb p.1 hp).symm p.2)-p.2 = 0
    rw [Homeomorph.apply_symm_apply,sub_self]
  let c : ℝ := deriv (reparametrize hb p.1) u
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (deriv_reparametrize_ge hb p.1 hp u)
  have hvertical : fderiv ℝ G (p,u) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ =
      c • ContinuousLinearMap.id ℝ ℝ := by
    have hcomp := ((hG.differentiable (by simp) (p,u)).hasFDerivAt).comp u
      ((hasFDerivAt_const p u).prodMk (hasFDerivAt_id u))
    have hscalar := ((contDiff_reparametrize_height hb p.1).differentiable (by simp) u).hasDerivAt.sub_const p.2
    have he := hcomp.unique hscalar.hasFDerivAt
    convert he using 1
    · ext
      simp
    · ext
      simp [c,mul_comm]
  have hinv : (fderiv ℝ G (p,u) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      simp [hvertical,smul_smul,hc.ne']
    · ext
      simp [hvertical,smul_smul,hc.ne']
  let ψ := hG.contDiffAt.implicitFunction (by simp) hinv
  have hψ : ContDiffAt ℝ ∞ ψ p := hG.contDiffAt.contDiffAt_implicitFunction (by simp) hinv
  have heq : (fun q : ℝ × ℝ => inverse hb q.1 q.2) =ᶠ[𝓝 p] ψ := by
    have hwide : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.1| < 5*b/8 :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds (show |p.1| < 5*b/8 by linarith)
    filter_upwards [hG.contDiffAt.eventually_apply_implicitFunction (by simp) hinv,hwide] with q hq hwideq
    change G (q,ψ q) = G (p,u) at hq
    rw [hzero] at hq
    have hroot : reparametrize hb q.1 (ψ q) = q.2 := sub_eq_zero.mp hq
    change Function.invFun (reparametrize hb q.1) q.2 = ψ q
    rw [← hroot]
    exact Function.leftInverse_invFun (reparametrize_injective_extended hb q.1 hwideq.le) _
  exact hψ.congr_of_eventuallyEq heq

theorem contDiffOn_inverse :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => inverse hb q.1 q.2) {q | |q.1| ≤ b/2} :=
  fun _ hp => (contDiffAt_inverse hb hp).contDiffWithinAt

section Composition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a t : E → ℝ} {x : E} {s : Set E}

theorem contDiffAt_inverse_comp (ha : ContDiffAt ℝ ∞ a x) (ht : ContDiffAt ℝ ∞ t x)
    (hbound : |a x| ≤ b/2) : ContDiffAt ℝ ∞ (fun y => inverse hb (a y) (t y)) x := by
  have hi : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => inverse hb q.1 q.2) (a x,t x) :=
    contDiffAt_inverse hb hbound
  exact hi.comp x (ha.prodMk ht)

theorem contDiffWithinAt_inverse_comp (ha : ContDiffWithinAt ℝ ∞ a s x)
    (ht : ContDiffWithinAt ℝ ∞ t s x) (hbound : |a x| ≤ b/2) :
    ContDiffWithinAt ℝ ∞ (fun y => inverse hb (a y) (t y)) s x := by
  have hi : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => inverse hb q.1 q.2) (a x,t x) :=
    contDiffAt_inverse hb hbound
  exact hi.comp_contDiffWithinAt x (ha.prodMk ht)

theorem contDiff_inverse_comp (ha : ContDiff ℝ ∞ a) (ht : ContDiff ℝ ∞ t)
    (hbound : ∀ x, |a x| ≤ b/2) : ContDiff ℝ ∞ (fun x => inverse hb (a x) (t x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact contDiffAt_inverse_comp hb ha.contDiffAt ht.contDiffAt (hbound x)

end Composition

end ExtendibilityPaper.Geometry.SmoothNormalReparametrization

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.inverse_eq_homeomorph,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.contDiffAt_inverse,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.contDiffOn_inverse,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.contDiffAt_inverse_comp,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.contDiffWithinAt_inverse_comp,
      ``ExtendibilityPaper.Geometry.SmoothNormalReparametrization.contDiff_inverse_comp] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
