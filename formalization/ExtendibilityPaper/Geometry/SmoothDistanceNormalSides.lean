import ExtendibilityPaper.Geometry.SmoothDistanceTube
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Actual inside and outside along the smoothed normal collar

Smoothed distance is strictly increasing along each short segment of its
own unit normal. Consequently the negative, zero, and positive normal
heights coincide exactly with its sublevel, level, and superlevel. These
side identifications follow from the derivative estimates, rather than
being supplied as collar hypotheses.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}

/-- The actual derivative in the base smoothed-normal direction remains
positive across the entire closed short normal segment. -/
theorem fderiv_smoothDistance_ownNormal_ge_quarter (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x : E} (hx : smoothDistance S ρ hρ x = w) {t : ℝ} (ht : |t| ≤ w/128) :
    (1/4 : ℝ) ≤ fderiv ℝ (smoothDistance S ρ hρ)
      (smoothDistanceNormalTube S ρ hρ (x,t))
      (SmoothLevel.normal (smoothDistance S ρ hρ) x) := by
  let f := smoothDistance S ρ hρ
  let D := fderiv ℝ f
  let n := SmoothLevel.normal f x
  let z := x+t • n
  have hreg := smoothDistance_level_regular hS R hreach hw hwR ρ hρ hρw hx
  have hn : ‖n‖ = 1 := hreg.2.1
  have hD : 0 < ‖D x‖ := (by norm_num : (0:ℝ)<1/2).trans_le hreg.1
  have hgrad : SmoothLevel.scalarGradient f x = ‖D x‖ • n := by
    dsimp only [n,SmoothLevel.normal]
    rw [smul_smul,SmoothLevel.norm_scalarGradient,mul_inv_cancel₀ hD.ne',one_smul]
  have hbase : D x n = ‖D x‖ := by
    rw [← SmoothLevel.inner_scalarGradient,hgrad,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
  have hzx : dist z x = |t| := by
    simp only [z,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs]
  have hsmall : dist x z < w/64 := by rw [dist_comm,hzx]; linarith
  have hball := closedBall_subset_distanceLevelBand_of_smooth_level hw hρ hρw hx hsmall
  have hxc : x ∈ distanceLevelBand S w := hball (mem_closedBall_self dist_nonneg)
  have hzc : z ∈ distanceLevelBand S w :=
    hball (show z ∈ closedBall x (dist z x) from Metric.mem_closedBall.mpr le_rfl)
  have he := (lipschitzOnWith_fderiv_smoothDistance_on_band hS R hreach hw hwR ρ hρ hρw).dist_le_mul
    z hzc x hxc
  rw [dist_eq_norm,hzx] at he
  have heval := (D z-D x).le_opNorm n
  rw [hn,mul_one] at heval
  have herror : |D z n-D x n| ≤ (8/w)*|t| := heval.trans he
  have hsmall' : (8/w)*|t| ≤ (1/16 : ℝ) := by
    calc
      _ ≤ (8/w)*(w/128) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (1/16 : ℝ) := by field_simp; ring
  have hlo := (abs_le.mp (herror.trans hsmall')).1
  rw [hbase] at hlo
  change (1/4 : ℝ) ≤ D z n
  linarith [hreg.1]

/-- Along its own short normal segment the actual smooth distance is
strictly increasing, including the two endpoint heights. -/
theorem strictMonoOn_smoothDistance_ownNormal (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x : E} (hx : smoothDistance S ρ hρ x = w) :
    StrictMonoOn (fun t : ℝ => smoothDistance S ρ hρ
      (smoothDistanceNormalTube S ρ hρ (x,t))) (Icc (-(w/128)) (w/128)) := by
  have hc : Continuous (fun t : ℝ => smoothDistance S ρ hρ
      (smoothDistanceNormalTube S ρ hρ (x,t))) := by
    change Continuous (fun t : ℝ => smoothDistance S ρ hρ
      (x+t • SmoothLevel.normal (smoothDistance S ρ hρ) x))
    exact (contDiff_smoothDistance S ρ hρ).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
  intro t ht
  have htIcc : t ∈ Icc (-(w/128)) (w/128) := interior_subset ht
  have ht' : |t| ≤ w/128 := abs_le.mpr htIcc
  have hs : HasFDerivAt (smoothDistance S ρ hρ)
      (fderiv ℝ (smoothDistance S ρ hρ) (smoothDistanceNormalTube S ρ hρ (x,t)))
      (smoothDistanceNormalTube S ρ hρ (x,t)) :=
    ((contDiff_smoothDistance S ρ hρ).differentiable (by norm_num) _).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => smoothDistanceNormalTube S ρ hρ (x,t))
      (SmoothLevel.normal (smoothDistance S ρ hρ) x) t := by
    simpa only [smoothDistanceNormalTube,one_smul,id_eq] using
      ((hasDerivAt_id t).smul_const (SmoothLevel.normal (smoothDistance S ρ hρ) x)).const_add x
  have hd := hs.comp_hasDerivAt t hl
  simp only [Function.comp_def] at hd
  rw [hd.deriv]
  exact (by norm_num : (0:ℝ)<1/4).trans_le
    (fderiv_smoothDistance_ownNormal_ge_quarter hS R hreach hw hwR ρ hρ hρw hx ht')

/-- Negative normal height is exactly the strict sublevel side. -/
theorem smoothDistance_normalTube_lt_level_iff (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x : E} (hx : smoothDistance S ρ hρ x = w) {t : ℝ} (ht : |t| < w/128) :
    smoothDistance S ρ hρ (smoothDistanceNormalTube S ρ hρ (x,t)) < w ↔ t < 0 := by
  have hm := strictMonoOn_smoothDistance_ownNormal hS R hreach hw hwR ρ hρ hρw hx
  have ht' : t ∈ Icc (-(w/128)) (w/128) := abs_le.mp ht.le
  have h0 : (0:ℝ) ∈ Icc (-(w/128)) (w/128) := ⟨by linarith,by linarith⟩
  have he : smoothDistance S ρ hρ (smoothDistanceNormalTube S ρ hρ (x,0)) = w := by
    simpa only [smoothDistanceNormalTube,zero_smul,add_zero] using hx
  rw [← he]
  exact hm.lt_iff_lt ht' h0

/-- Zero normal height is exactly the level itself. -/
theorem smoothDistance_normalTube_eq_level_iff (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x : E} (hx : smoothDistance S ρ hρ x = w) {t : ℝ} (ht : |t| < w/128) :
    smoothDistance S ρ hρ (smoothDistanceNormalTube S ρ hρ (x,t)) = w ↔ t = 0 := by
  have hm := strictMonoOn_smoothDistance_ownNormal hS R hreach hw hwR ρ hρ hρw hx
  have ht' : t ∈ Icc (-(w/128)) (w/128) := abs_le.mp ht.le
  have h0 : (0:ℝ) ∈ Icc (-(w/128)) (w/128) := ⟨by linarith,by linarith⟩
  have he : smoothDistance S ρ hρ (smoothDistanceNormalTube S ρ hρ (x,0)) = w := by
    simpa only [smoothDistanceNormalTube,zero_smul,add_zero] using hx
  rw [← he]
  exact hm.eq_iff_eq ht' h0

/-- Positive normal height is exactly the strict superlevel side. -/
theorem smoothDistance_normalTube_gt_level_iff (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x : E} (hx : smoothDistance S ρ hρ x = w) {t : ℝ} (ht : |t| < w/128) :
    w < smoothDistance S ρ hρ (smoothDistanceNormalTube S ρ hρ (x,t)) ↔ 0 < t := by
  have hm := strictMonoOn_smoothDistance_ownNormal hS R hreach hw hwR ρ hρ hρw hx
  have ht' : t ∈ Icc (-(w/128)) (w/128) := abs_le.mp ht.le
  have h0 : (0:ℝ) ∈ Icc (-(w/128)) (w/128) := ⟨by linarith,by linarith⟩
  have he : smoothDistance S ρ hρ (smoothDistanceNormalTube S ρ hρ (x,0)) = w := by
    simpa only [smoothDistanceNormalTube,zero_smul,add_zero] using hx
  rw [← he]
  exact hm.lt_iff_lt h0 ht'

/-- The closed sublevel is exactly the nonpositive half of the collar. -/
theorem smoothDistance_normalTube_le_level_iff (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x : E} (hx : smoothDistance S ρ hρ x = w) {t : ℝ} (ht : |t| < w/128) :
    smoothDistance S ρ hρ (smoothDistanceNormalTube S ρ hρ (x,t)) ≤ w ↔ t ≤ 0 := by
  simpa only [not_lt] using
    not_congr (smoothDistance_normalTube_gt_level_iff hS R hreach hw hwR ρ hρ hρw hx ht)

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.fderiv_smoothDistance_ownNormal_ge_quarter,
      ``ExtendibilityPaper.Geometry.strictMonoOn_smoothDistance_ownNormal,
      ``ExtendibilityPaper.Geometry.smoothDistance_normalTube_lt_level_iff,
      ``ExtendibilityPaper.Geometry.smoothDistance_normalTube_eq_level_iff,
      ``ExtendibilityPaper.Geometry.smoothDistance_normalTube_gt_level_iff,
      ``ExtendibilityPaper.Geometry.smoothDistance_normalTube_le_level_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
