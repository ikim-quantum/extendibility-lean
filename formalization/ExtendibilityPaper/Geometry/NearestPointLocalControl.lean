import ExtendibilityPaper.Geometry.NearestPointAnnulus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quantitative local control near a distance level

An actual point of a positive distance level has a fixed-radius neighborhood
inside the positive annulus. Reach then controls the variation of its normal
and distance derivative. On a smaller neighborhood, the derivative in the
base normal direction stays uniformly positive. No graph chart is assumed.
-/

noncomputable section
open Set Metric
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}

omit [InnerProductSpace ℝ E] in
/-- A quarter-level-radius ball remains in the positive half-reach annulus. -/
theorem closedBall_subset_distanceAnnulus {x : E} {w R : ℝ}
    (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w) :
    closedBall x (w/4) ⊆ distanceAnnulus S (w/2) R := by
  intro z hz
  have hup : infDist z S ≤ w+dist z x := by
    simpa only [hx] using (infDist_le_infDist_add_dist (x := z) (y := x) (s := S))
  have hdown : w ≤ infDist z S+dist z x := by
    simpa only [hx,dist_comm x z] using
      (infDist_le_infDist_add_dist (x := x) (y := z) (s := S))
  change dist z x ≤ w/4 at hz
  constructor <;> linarith

variable [ProperSpace E]

/-- The normal field on the whole quarter-radius ball has constant `4/w`. -/
theorem lipschitzOnWith_distanceNormal_closedBall (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w) :
    LipschitzOnWith ⟨4/w,by positivity⟩ (distanceNormal hS R) (closedBall x (w/4)) := by
  have hR : 0 < R := by linarith
  have hc : 2/(w/2) = 4/w := by ring
  simpa only [hc] using
    (lipschitzOnWith_distanceNormal hS R hR hreach (half_pos hw)).mono
      (closedBall_subset_distanceAnnulus hw hwR hx)

/-- Operator-norm control of the actual distance derivative on the same ball. -/
theorem lipschitzOnWith_fderiv_infDist_closedBall (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w) :
    LipschitzOnWith ⟨4/w,by positivity⟩ (fderiv ℝ (fun z : E => infDist z S))
      (closedBall x (w/4)) := by
  have hR : 0 < R := by linarith
  have hc : 2/(w/2) = 4/w := by ring
  simpa only [hc] using
    (lipschitzOnWith_fderiv_infDist hS R hR hreach (half_pos hw)).mono
      (closedBall_subset_distanceAnnulus hw hwR hx)

theorem distanceNormal_sub_norm_le (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x z : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (hz : z ∈ closedBall x (w/4)) :
    ‖distanceNormal hS R z-distanceNormal hS R x‖ ≤ (4/w)*dist z x := by
  have hh : dist (distanceNormal hS R z) (distanceNormal hS R x) ≤ (4/w)*dist z x :=
    (lipschitzOnWith_distanceNormal_closedBall hS R hreach hw hwR hx).dist_le_mul
      z hz x (mem_closedBall_self (by positivity))
  rwa [dist_eq_norm] at hh

theorem fderiv_infDist_sub_norm_le (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x z : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (hz : z ∈ closedBall x (w/4)) :
    ‖fderiv ℝ (fun y : E => infDist y S) z-
      fderiv ℝ (fun y : E => infDist y S) x‖ ≤ (4/w)*dist z x := by
  have hh : dist (fderiv ℝ (fun y : E => infDist y S) z)
      (fderiv ℝ (fun y : E => infDist y S) x) ≤ (4/w)*dist z x :=
    (lipschitzOnWith_fderiv_infDist_closedBall hS R hreach hw hwR hx).dist_le_mul
      z hz x (mem_closedBall_self (by positivity))
  rwa [dist_eq_norm] at hh

/-- Eighth-radius points have normals within one half of the base normal. -/
theorem distanceNormal_sub_norm_le_half (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x z : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (hz : z ∈ closedBall x (w/8)) :
    ‖distanceNormal hS R z-distanceNormal hS R x‖ ≤ 1/2 := by
  have hz' : z ∈ closedBall x (w/4) :=
    closedBall_subset_closedBall (by linarith : w/8 ≤ w/4) hz
  have hb := distanceNormal_sub_norm_le hS R hreach hw hwR hx hz'
  have hm := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 4/w)
  have hc : (4/w)*(w/8) = (1/2 : ℝ) := by field_simp; ring
  exact hb.trans (hm.trans_eq hc)

/-- The normal component in the fixed base normal direction is uniformly
positive throughout the eighth-radius ball. -/
theorem inner_distanceNormal_ge_half (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x z : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (hz : z ∈ closedBall x (w/8)) :
    (1/2 : ℝ) ≤ ⟪distanceNormal hS R z,distanceNormal hS R x⟫_ℝ := by
  have hxA := closedBall_subset_distanceAnnulus hw hwR hx
    (mem_closedBall_self (by positivity : 0 ≤ w/4))
  have hxR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hxA
  have hn := norm_distanceNormal hS R hxR (hw.trans_eq hx.symm)
  have hc := abs_real_inner_le_norm
    (distanceNormal hS R z-distanceNormal hS R x) (distanceNormal hS R x)
  rw [hn,mul_one,inner_sub_left,real_inner_self_eq_norm_sq,hn,one_pow] at hc
  have hlow := (abs_le.mp hc).1
  linarith [distanceNormal_sub_norm_le_half hS R hreach hw hwR hx hz]

/-- This is the actual vertical derivative of distance in the frame whose
vertical unit vector is the normal at the base point. -/
theorem fderiv_infDist_vertical_ge_half (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x z : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (hz : z ∈ closedBall x (w/8)) :
    (1/2 : ℝ) ≤ (fderiv ℝ (fun y : E => infDist y S) z) (distanceNormal hS R x) := by
  have hz' : z ∈ closedBall x (w/4) :=
    closedBall_subset_closedBall (by linarith : w/8 ≤ w/4) hz
  have hzA := closedBall_subset_distanceAnnulus hw hwR hx hz'
  have hzR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hzA
  rw [fderiv_infDist_eq_inner_distanceNormal hS R hreach hzR ((half_pos hw).trans_le hzA.1)]
  exact inner_distanceNormal_ge_half hS R hreach hw hwR hx hz

/-- A quantitative first-order expansion of distance in the actual base
normal frame. The remainder is quadratic throughout the quarter-radius ball. -/
theorem infDist_first_order_error_le (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x y : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (hy : y ∈ closedBall x (w/4)) :
    |infDist y S-w-⟪distanceNormal hS R x,y-x⟫_ℝ| ≤ (4/w)*‖y-x‖ ^ 2 := by
  let D := fderiv ℝ (fun z : E => infDist z S)
  let error : E → ℝ := fun z => infDist z S-D x (z-x)
  have hsmall : closedBall x (dist y x) ⊆ closedBall x (w/4) :=
    closedBall_subset_closedBall hy
  have hder : ∀ z ∈ closedBall x (dist y x),
      HasFDerivWithinAt error (D z-D x) (closedBall x (dist y x)) z := by
    intro z hz
    have hzA := closedBall_subset_distanceAnnulus hw hwR hx (hsmall hz)
    have hzR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hzA
    have hd : HasFDerivAt (fun v : E => infDist v S) (D z) z :=
      (hasFDerivAt_infDist hS R hreach hzR ((half_pos hw).trans_le hzA.1)).differentiableAt.hasFDerivAt
    have hl : HasFDerivAt (fun v : E => D x (v-x)) (D x) z := by
      simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using
        (D x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
    exact (hd.sub hl).hasFDerivWithinAt
  have hbound : ∀ z ∈ closedBall x (dist y x), ‖D z-D x‖ ≤ (4/w)*dist y x := by
    intro z hz
    exact (fderiv_infDist_sub_norm_le hS R hreach hw hwR hx (hsmall hz)).trans
      (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 4/w))
  have hm := (convex_closedBall x (dist y x)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbound (mem_closedBall_self dist_nonneg)
      (show y ∈ closedBall x (dist y x) from Metric.mem_closedBall.mpr le_rfl)
  change ‖(infDist y S-D x (y-x))-(infDist x S-D x (x-x))‖ ≤
    (4/w)*dist y x*‖y-x‖ at hm
  simp only [sub_self,map_zero,sub_zero,Real.norm_eq_abs,hx] at hm
  have hxA := closedBall_subset_distanceAnnulus hw hwR hx
    (mem_closedBall_self (by positivity : 0 ≤ w/4))
  have hxR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hxA
  have hDx : D x = innerSL ℝ (distanceNormal hS R x) :=
    fderiv_infDist_eq_inner_distanceNormal hS R hreach hxR (hw.trans_eq hx.symm)
  calc
    |infDist y S-w-⟪distanceNormal hS R x,y-x⟫_ℝ| =
        |(infDist y S-D x (y-x))-w| := by
          rw [hDx,innerSL_apply_apply]
          congr 1
          ring
    _ ≤ (4/w)*dist y x*‖y-x‖ := hm
    _ = (4/w)*‖y-x‖ ^ 2 := by rw [dist_eq_norm]; ring

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.closedBall_subset_distanceAnnulus,
      ``ExtendibilityPaper.Geometry.NearestPoint.lipschitzOnWith_distanceNormal_closedBall,
      ``ExtendibilityPaper.Geometry.NearestPoint.lipschitzOnWith_fderiv_infDist_closedBall,
      ``ExtendibilityPaper.Geometry.NearestPoint.distanceNormal_sub_norm_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.fderiv_infDist_sub_norm_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.distanceNormal_sub_norm_le_half,
      ``ExtendibilityPaper.Geometry.NearestPoint.inner_distanceNormal_ge_half,
      ``ExtendibilityPaper.Geometry.NearestPoint.fderiv_infDist_vertical_ge_half,
      ``ExtendibilityPaper.Geometry.NearestPoint.infDist_first_order_error_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
