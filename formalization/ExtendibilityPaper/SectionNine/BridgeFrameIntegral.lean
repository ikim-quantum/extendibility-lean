import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Smooth dependence of the primitive of a frame velocity on both time and
its variable axial endpoint. Differentiation under the integral uses the
compact integration interval and local compactness of the parameter plane. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology Interval
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private def partialD (g : P × ℝ → F) (z : P × ℝ) :=
  fderiv ℝ (fun x : P => g (x,z.2)) z.1

omit [FiniteDimensional ℝ P] in
private theorem smooth_partialD {g : P × ℝ → F} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (partialD g) := by
  have h : ContDiff ℝ ∞ (fun z : (P × ℝ) × P => g (z.2,z.1.2)) :=
    hg.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact h.fderiv contDiff_fst (by simp)

private theorem hasFDerivAt_average {g : P × ℝ → F} (hg : ContDiff ℝ ∞ g) (x : P) :
    HasFDerivAt (fun z => ∫ u in (0:ℝ)..1, g (z,u)) (∫ u in (0:ℝ)..1, partialD g (x,u)) x := by
  have hD := smooth_partialD hg
  have hK := (isCompact_closedBall x 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨C,hC⟩ := hK.bddAbove_image hD.continuous.norm.continuousOn
  have hc (z : P) : Continuous (fun t => g (z,t)) := hg.continuous.comp
    (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (bound := fun _ => C)
    (s := closedBall x 1) (closedBall_mem_nhds x one_pos)
  · exact Eventually.of_forall (fun z => (hc z).aestronglyMeasurable)
  · exact (hc x).intervalIntegrable _ _
  · exact (hD.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with u hu y hy
    rw [uIoc_of_le zero_le_one] at hu
    exact hC ⟨(y,u),⟨hy,hu.1.le,hu.2⟩,rfl⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun u y _ => ((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) y).hasFDerivAt

private theorem contDiff_average_nat (n : ℕ) {g : P × ℝ → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ n (fun z => ∫ u in (0:ℝ)..1, g (z,u)) := by
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.mpr (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z u => g (z,u)) hg.continuous 0 1)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_average hg x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (fun z => ∫ u in (0:ℝ)..1, g (z,u)) =
      (fun z => ∫ u in (0:ℝ)..1, partialD g (z,u)) from funext (fun x => (hasFDerivAt_average hg x).fderiv)]
    exact ih (smooth_partialD hg)

/-- Integrating a smooth family over the compact unit interval is smooth
in an arbitrary finite-dimensional real parameter. -/
theorem smooth_average {g : P × ℝ → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z => ∫ u in (0:ℝ)..1, g (z,u)) :=
  contDiff_infty.mpr (fun n => contDiff_average_nat n hg)

/-- Smooth joint dependence on the parameter and upper limit of a primitive. -/
theorem smooth_parametric_primitive {g : (ℝ × ℝ) → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => ∫ u in (0:ℝ)..z.2, g (z.1,u)) := by
  let G (w : (ℝ × ℝ) × ℝ) := g (w.1.1,w.2*w.1.2)
  have hG : ContDiff ℝ ∞ G := hg.comp
    ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
  have hav := smooth_average hG
  have h := contDiff_snd.smul hav
  convert h using 1
  funext z
  change (∫ u in (0:ℝ)..z.2, g (z.1,u))=z.2 • ∫ u in (0:ℝ)..1, G (z,u)
  simpa only [G,zero_mul,one_mul] using
    (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (fun u => g (z.1,u)) z.2).symm

end ExtendibilityPaper.SectionNine.BridgeFrame
