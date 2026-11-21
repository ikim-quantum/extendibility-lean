import ExtendibilityPaper.Geometry.NormalOffset
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ExtendibilityPaper.Geometry

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differentiating the squared norm of an actual unit field gives tangency. -/
theorem unit_derivative_orthogonal {n : V → E} {B : V →L[ℝ] E} {x : V}
    (hn : HasFDerivAt n B x) (hunit : ∀ z, ‖n z‖ = 1) (v : V) :
    inner ℝ (n x) (B v) = 0 := by
  have h := hn.norm_sq
  have he : (fun z => ‖n z‖ ^ 2) = (fun _ : V => (1 : ℝ)) := by
    funext z
    rw [hunit z]
    norm_num
  rw [he] at h
  have hD := h.unique (hasFDerivAt_const (c := (1 : ℝ)) (x := x))
  have hv := congrArg (fun D : V →L[ℝ] ℝ => D v) hD
  simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply] at hv
  linarith

/-- The joint derivative of the physical normal-offset formula. -/
def jointNormalDerivative (A B : V →L[ℝ] E) (n : E) (t : ℝ) : V × ℝ →L[ℝ] E :=
  (A + t • B).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight n)

@[simp] theorem jointNormalDerivative_apply (A B : V →L[ℝ] E) (n : E) (t : ℝ)
    (v : V × ℝ) : jointNormalDerivative A B n t v = A v.1 + t • B v.1 + v.2 • n := rfl

/-- Tangency and the strict curvature-radius bound make the full normal
coordinate derivative injective, including the signed-depth direction. -/
theorem joint_normalOffset_injective (A B : V →L[ℝ] E) (n : E)
    (hA : Function.Injective A) (hunit : ‖n‖ = 1)
    (hAtan : ∀ v, inner ℝ n (A v) = 0) (hBtan : ∀ v, inner ℝ n (B v) = 0)
    {R t : ℝ} (ht : |t| < R) (hc : ∀ v, R * ‖B v‖ ≤ ‖A v‖) :
    Function.Injective (jointNormalDerivative A B n t) := by
  intro v w hvw
  have hz : jointNormalDerivative A B n t (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hs := congrArg (inner ℝ n) hz
  simp only [jointNormalDerivative_apply, inner_add_right, inner_smul_right,
    hAtan, hBtan, inner_self_eq_norm_sq_to_K, hunit, inner_zero_right] at hs
  have hs0 : v.2 - w.2 = 0 := by simpa using hs
  have hx : (A + t • B) v.1 = (A + t • B) w.1 := by
    have he : (A + t • B) (v.1 - w.1) = 0 := by
      simpa only [jointNormalDerivative_apply, Prod.fst_sub, Prod.snd_sub, hs0,
        zero_smul, add_zero, add_apply, smul_apply] using hz
    simpa only [map_sub, sub_eq_zero] using he
  exact Prod.ext (normalOffset_injective A B hA ht hc hx) (sub_eq_zero.mp hs0)

theorem hasFDerivAt_normalOffset {g n : V → E} {A B : V →L[ℝ] E} {p : V × ℝ}
    (hg : HasFDerivAt g A p.1) (hn : HasFDerivAt n B p.1) :
    HasFDerivAt (fun z : V × ℝ => g z.1 + z.2 • n z.1)
      (jointNormalDerivative A B (n p.1) p.2) p := by
  have h := (hg.comp p hasFDerivAt_fst).add
    (hasFDerivAt_snd.smul (hn.comp p hasFDerivAt_fst))
  convert h using 1
  · funext v
    rfl
  · apply ContinuousLinearMap.ext
    intro v
    change A v.1 + p.2 • B v.1 + v.2 • n p.1 =
      A v.1 + (p.2 • B v.1 + v.2 • n p.1)
    module

/-- An injective derivative in equal finite dimensions gives an actual
injective neighborhood through the inverse function theorem. -/
theorem exists_injOn_open_of_contDiffAt_injective
    [CompleteSpace V] [CompleteSpace E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {G : V → E} {A : V →L[ℝ] E} {x : V}
    (hG : ContDiffAt ℝ ∞ G x) (hD : HasFDerivAt G A x) (hA : Function.Injective A)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ Set.InjOn G U := by
  let e := (A.toLinearMap.linearEquivOfInjective hA hdim).toContinuousLinearEquiv
  have he : HasFDerivAt G e.toContinuousLinearMap x := by
    convert hD using 1
    ext v
    rfl
  let h := hG.toOpenPartialHomeomorph G he (by simp)
  exact ⟨h.source, h.open_source,
    hG.mem_toOpenPartialHomeomorph_source he (by simp), h.injOn⟩

end ExtendibilityPaper.Geometry
