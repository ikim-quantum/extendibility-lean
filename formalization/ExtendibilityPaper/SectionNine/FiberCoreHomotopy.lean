import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Module.Connected

/-! A regular homotopy of an arbitrary immersed tube core to its tangent
segment. Its tangent is prescribed at every parameter, including the limiting
straight core. The unmarked terminal attachment can move. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped unitInterval ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeCore
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def straighten (g : ℝ → E) (t s : ℝ) : E := g 0 + s • dslope g 0 (t*s)

@[simp] theorem straighten_zero (g : ℝ → E) (s : ℝ) :
    straighten g 0 s = g 0+s • deriv g 0 := by simp [straighten]

@[simp] theorem straighten_one (g : ℝ → E) (s : ℝ) : straighten g 1 s=g s := by
  simpa only [straighten,one_mul,sub_zero,add_sub_cancel] using
    congrArg (fun z => g 0 + z) (sub_smul_dslope g 0 s)

theorem straighten_of_ne (g : ℝ → E) {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    straighten g t s=g 0+t⁻¹ • (g (t*s)-g 0) := by
  have h := sub_smul_dslope g 0 (t*s)
  rw [sub_zero] at h
  rw [← h,smul_smul,inv_mul_cancel_left₀ ht]
  rfl

theorem continuous_straighten (g : ℝ → E) (hg : ContDiff ℝ ∞ g) :
    Continuous (fun q : ℝ×ℝ => straighten g q.1 q.2) := by
  have h : Continuous (dslope g 0) := by
    rw [← continuousOn_univ,continuousOn_dslope Filter.univ_mem]
    exact ⟨hg.continuous.continuousOn,hg.differentiable (by simp) 0⟩
  exact continuous_const.add (continuous_snd.smul (h.comp (continuous_fst.mul continuous_snd)))

/-- The derivative of the straightening is an original tangent, evaluated at
the rescaled core coordinate. Smoothness of each immersed slice follows. -/
theorem tangent_straighten (g : ℝ→E) (hg : ContDiff ℝ ∞ g) (t s : ℝ) :
    HasDerivAt (straighten g t) (deriv g (t*s)) s := by
  by_cases ht : t=0
  · subst t
    rw [show straighten g 0 = fun s => g 0+s • deriv g 0 from funext (straighten_zero g)]
    simpa only [zero_mul,one_smul,id_eq] using
      (((hasDerivAt_id s).smul_const (deriv g 0)).const_add (g 0))
  · have h := (hg.differentiable (by simp) (t*s)).hasDerivAt.scomp s ((hasDerivAt_id s).const_mul t)
    have h' := ((h.sub_const (g 0)).const_smul t⁻¹).const_add (g 0)
    rw [show straighten g t = fun s => g 0+t⁻¹ • (g (t*s)-g 0) from funext (straighten_of_ne g ht)]
    simpa only [Pi.smul_apply,Function.comp_def,id_eq,one_mul,mul_one,smul_smul,inv_mul_cancel₀ ht,one_smul] using h'

theorem smooth_slice (g : ℝ→E) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    ContDiff ℝ ∞ (straighten g t) := by
  by_cases ht : t=0
  · subst t
    rw [show straighten g 0 = fun s => g 0+s • deriv g 0 from funext (straighten_zero g)]
    fun_prop
  · rw [show straighten g t = fun s => g 0+t⁻¹ • (g (t*s)-g 0) from funext (straighten_of_ne g ht)]
    exact contDiff_const.add (contDiff_const.smul
      ((hg.comp (contDiff_const.mul contDiff_id)).sub contDiff_const))

theorem continuous_tangent (g : ℝ→E) (hg : ContDiff ℝ ∞ g) :
    Continuous (fun z : ℝ×ℝ => deriv (straighten g z.1) z.2) := by
  simp only [(tangent_straighten g hg _ _).deriv]
  exact (hg.continuous_deriv (by simp)).comp (continuous_fst.mul continuous_snd)

theorem regular_everywhere (g : ℝ→E) (hg : ContDiff ℝ ∞ g)
    (hreg : ∀s∈Icc (0:ℝ) 1, deriv g s ≠ 0) (t s : I) :
    deriv (straighten g t) s ≠ 0 := by
  rw [(tangent_straighten g hg _ _).deriv]
  exact hreg _ ⟨mul_nonneg t.property.1 s.property.1,
    (mul_le_mul_of_nonneg_right t.property.2 s.property.1).trans (by simpa using s.property.2)⟩

end ExtendibilityPaper.SectionNine.BridgeCore
