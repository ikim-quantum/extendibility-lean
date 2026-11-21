import ExtendibilityPaper.SectionNine.FiberCoreHomotopy
import Mathlib.Analysis.Convex.Star
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Straighten the whole parametrized tube through immersions, retaining
its cross-sectional framing. The initial point is fixed and the two
attachment disks may move. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology MeasureTheory
open scoped unitInterval ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeTube
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The integral extends the centered dilation smoothly along each slice
and continuously through parameter zero. -/
def straighten (g : E→F) (t : ℝ) (x : E) : F :=
  g 0 + ∫ s in (0:ℝ)..1, fderiv ℝ g (s • (t • x)) x

theorem continuous_straighten {g : E→F} (hg : ContDiff ℝ ∞ g) :
    Continuous (fun z : ℝ×E => straighten g z.1 z.2) := by
  apply continuous_const.add
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun z : (ℝ×E)×ℝ => (fderiv ℝ g (z.2 • (z.1.1 • z.1.2))) z.1.2)
  exact ((hg.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply (by fun_prop)

@[simp] theorem straighten_zero (g : E→F) (x : E) :
    straighten g 0 x = g 0+(fderiv ℝ g 0) x := by simp [straighten]

theorem straighten_of_ne {g : E→F} (hg : ContDiff ℝ ∞ g) {t : ℝ} (ht : t≠0) (x : E) :
    straighten g t x=g 0+t⁻¹ • (g (t • x)-g 0) := by
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => g (u • (t • x))) ((fderiv ℝ g (s • (t • x))) (t • x)) s := by
    exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (by simpa only [id_eq,one_smul] using (hasDerivAt_id s).smul_const (t • x)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => hd s)
    ((((hg.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const).intervalIntegrable _ _)
  simp only [one_smul,zero_smul,map_smul,intervalIntegral.integral_smul] at h
  rw [←h,smul_smul,inv_mul_cancel₀ ht,one_smul]
  rfl

@[simp] theorem straighten_one {g : E→F} (hg : ContDiff ℝ ∞ g) (x : E) :
    straighten g 1 x=g x := by simp [straighten_of_ne hg one_ne_zero]

/-- The derivative on the whole material tube is exactly the old derivative
on a smaller tube. This controls every transverse direction as well as the core. -/
theorem derivative {g : E→F} (hg : ContDiff ℝ ∞ g) (t : ℝ) (x : E) :
    HasFDerivAt (straighten g t) (fderiv ℝ g (t • x)) x := by
  by_cases ht : t=0
  · subst t
    rw [zero_smul, show straighten g 0 = fun x => g 0+fderiv ℝ g 0 x from funext (straighten_zero g)]
    exact (fderiv ℝ g 0).hasFDerivAt.const_add _
  · rw [show straighten g t = fun x => g 0+t⁻¹ • (g (t • x)-g 0) from funext (straighten_of_ne hg ht)]
    have h := ((hg.differentiable (by simp) (t • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t))
    have hd : t⁻¹ • (fderiv ℝ g (t • x)).comp (t • ContinuousLinearMap.id ℝ E) =
        fderiv ℝ g (t • x) := by
      apply ContinuousLinearMap.ext
      intro v
      change t⁻¹ • (fderiv ℝ g (t • x)) (t • v) = _
      rw [map_smul,smul_smul,inv_mul_cancel₀ ht,one_smul]
    simpa only [hd,Function.comp_def,Pi.smul_apply,id_eq] using
      (((h.sub_const (g 0)).const_smul t⁻¹).const_add (g 0))

theorem smooth_slice {g : E→F} (hg : ContDiff ℝ ∞ g) (t : ℝ) : ContDiff ℝ ∞ (straighten g t) := by
  by_cases ht : t=0
  · subst t
    rw [show straighten g 0 = fun x => g 0 + fderiv ℝ g 0 x from funext (straighten_zero g)]
    fun_prop
  · rw [show straighten g t = fun x => g 0+t⁻¹ • (g (t • x)-g 0) from funext (straighten_of_ne hg ht)]
    fun_prop

theorem continuous_derivative {g : E→F} (hg : ContDiff ℝ ∞ g) :
    Continuous (fun z : ℝ×E => fderiv ℝ (straighten g z.1) z.2) := by
  simp only [(derivative hg _ _).fderiv]
  exact (hg.continuous_fderiv (by simp)).comp (continuous_fst.smul continuous_snd)

/-- The straightening is a regular homotopy on every star-shaped material
domain, in particular a disk times [0,1] based at an attachment center. -/
theorem regular {g : E→F} (hg : ContDiff ℝ ∞ g) {S : Set E} (hS : StarConvex ℝ 0 S)
    (hreg : ∀x∈S, Function.Injective (fderiv ℝ g x)) (t : I) {x : E} (hx : x∈S) :
    Function.Injective (fderiv ℝ (straighten g t) x) := by
  rw [(derivative hg _ _).fderiv]
  exact hreg _ (hS.smul_mem hx t.property.1 t.property.2)

end ExtendibilityPaper.SectionNine.BridgeTube
