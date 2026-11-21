import ExtendibilityPaper.Geometry.NearestPointLocalControl
import ExtendibilityPaper.Geometry.NearestPointLevelGraph
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A uniform disk of actual distance-level graph heights

The base normal determines the horizontal hyperplane. Quantitative Taylor
control places the desired distance level between two fixed vertical
endpoints, and a positive vertical derivative gives uniqueness throughout
the box. The disk and height radii are explicit fractions of the level.
-/

noncomputable section
open Set Metric
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {S : Set E}

omit [ProperSpace E] in
/-- Points in the uniform normal box remain within `3w/64` of its center. -/
theorem normal_box_dist_le {x n : E} {w t : ℝ} (hn : ‖n‖ = 1)
    (v : normalHyperplane n) (hv : ‖v‖ ≤ w/64) (ht : |t| ≤ w/32) :
    dist (x+(v : E)+t • n) x ≤ 3*w/64 := by
  have he : x+(v : E)+t • n-x = (v : E)+t • n := by abel
  rw [dist_eq_norm,he]
  have hb := norm_add_le (v : E) (t • n)
  rw [norm_smul,hn,mul_one,Real.norm_eq_abs] at hb
  change ‖(v : E)+t • n‖ ≤ 3*w/64
  have hv' : ‖(v : E)‖ ≤ w/64 := hv
  linarith

/-- The Taylor error is uniformly smaller than the height radius throughout
the explicit box. -/
theorem normal_box_infDist_error_le (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (v : normalHyperplane (distanceNormal hS R x)) (hv : ‖v‖ ≤ w/64)
    {t : ℝ} (ht : |t| ≤ w/32) :
    |infDist (x+(v : E)+t • distanceNormal hS R x) S-w-t| ≤ 9*w/1024 := by
  have hxA := closedBall_subset_distanceAnnulus hw hwR hx
    (mem_closedBall_self (by positivity : 0 ≤ w/4))
  have hxR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hxA
  have hn := norm_distanceNormal hS R hxR (hw.trans_eq hx.symm)
  have hd := normal_box_dist_le (x := x) hn v hv ht
  have hmem : x+(v : E)+t • distanceNormal hS R x ∈ closedBall x (w/4) :=
    Metric.mem_closedBall.mpr (hd.trans (by linarith))
  have he := infDist_first_order_error_le hS R hreach hw hwR hx hmem
  have hvec : x+(v : E)+t • distanceNormal hS R x-x =
      (v : E)+t • distanceNormal hS R x := by abel
  have horth : ⟪distanceNormal hS R x,(v : E)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have hinner : ⟪distanceNormal hS R x,
      x+(v : E)+t • distanceNormal hS R x-x⟫_ℝ = t := by
    rw [hvec,inner_add_right,inner_smul_right,horth,real_inner_self_eq_norm_sq,hn]
    ring
  rw [hinner] at he
  have hnorm : ‖x+(v : E)+t • distanceNormal hS R x-x‖ ≤ 3*w/64 := by
    simpa only [dist_eq_norm] using hd
  have hsq : ‖x+(v : E)+t • distanceNormal hS R x-x‖ ^ 2 ≤ (3*w/64)^2 := by
    nlinarith [norm_nonneg (x+(v : E)+t • distanceNormal hS R x-x)]
  have hc : (4/w)*(3*w/64)^2 = 9*w/1024 := by field_simp; ring
  exact he.trans ((mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4/w)).trans_eq hc)

/-- Along each vertical line in the uniform disk, distance is strictly
increasing throughout the full fixed height interval. -/
theorem strictMonoOn_infDist_normal_line (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (v : normalHyperplane (distanceNormal hS R x)) (hv : ‖v‖ ≤ w/64) :
    StrictMonoOn (fun t : ℝ => infDist (x+(v : E)+t • distanceNormal hS R x) S)
      (Icc (-(w/32)) (w/32)) := by
  have hc : Continuous (fun t : ℝ => infDist (x+(v : E)+t • distanceNormal hS R x) S) :=
    (continuous_infDist_pt S).comp (continuous_const.add (continuous_id.smul continuous_const))
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
  intro t ht
  have ht' : t ∈ Icc (-(w/32)) (w/32) := interior_subset ht
  have hxA := closedBall_subset_distanceAnnulus hw hwR hx
    (mem_closedBall_self (by positivity : 0 ≤ w/4))
  have hxR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hxA
  have hn := norm_distanceNormal hS R hxR (hw.trans_eq hx.symm)
  have hd := normal_box_dist_le (x := x) hn v hv (abs_le.mpr ht')
  have hmem : x+(v : E)+t • distanceNormal hS R x ∈ closedBall x (w/8) :=
    Metric.mem_closedBall.mpr (hd.trans (by linarith))
  have hmem' : x+(v : E)+t • distanceNormal hS R x ∈ closedBall x (w/4) :=
    Metric.mem_closedBall.mpr (hd.trans (by linarith))
  have hzA := closedBall_subset_distanceAnnulus hw hwR hx hmem'
  have hzR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hzA
  have hdistance := (hasFDerivAt_infDist hS R hreach hzR
    ((half_pos hw).trans_le hzA.1)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => x+(v : E)+s • distanceNormal hS R x)
      (distanceNormal hS R x) t := by
    simpa only [one_smul,id_eq] using
      ((hasDerivAt_id t).smul_const (distanceNormal hS R x)).const_add (x+(v : E))
  have hcomp := hdistance.comp_hasDerivAt t hline
  simp only [Function.comp_def] at hcomp
  rw [hcomp.deriv]
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2)
    (fderiv_infDist_vertical_ge_half hS R hreach hw hwR hx hmem)

/-- An actual, uniquely determined height exists over every point of the
closed horizontal disk of radius `w/64`, with height in `[-w/32,w/32]`. -/
theorem existsUnique_uniform_level_height (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (v : normalHyperplane (distanceNormal hS R x))
    (hv : v ∈ closedBall 0 (w/64)) :
    ∃! t : ℝ,t ∈ Icc (-(w/32)) (w/32) ∧
      infDist (x+(v : E)+t • distanceNormal hS R x) S = w := by
  have hv' : ‖v‖ ≤ w/64 := by simpa only [mem_closedBall,dist_zero_right] using hv
  let F : ℝ → ℝ := fun t => infDist (x+(v : E)+t • distanceNormal hS R x) S
  have hlow := normal_box_infDist_error_le hS R hreach hw hwR hx v hv'
    (t := -(w/32)) (by rw [abs_neg,abs_of_pos (by positivity : 0 < w/32)])
  have hhigh := normal_box_infDist_error_le hS R hreach hw hwR hx v hv'
    (t := w/32) (by rw [abs_of_pos (by positivity : 0 < w/32)])
  have hends : w ∈ Icc (F (-(w/32))) (F (w/32)) := by
    dsimp only [F]
    constructor <;> nlinarith [(abs_le.mp hlow).2,(abs_le.mp hhigh).1]
  have hcont : Continuous F :=
    (continuous_infDist_pt S).comp (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by linarith : -(w/32) ≤ w/32)
    hcont.continuousOn hends
  refine ⟨t,⟨ht,he⟩,?_⟩
  intro s hs
  exact (strictMonoOn_infDist_normal_line hS R hreach hw hwR hx v hv').injOn
    hs.1 ht (hs.2.trans he.symm)

/-- The uniquely determined, bounded graph height on the entire uniform disk. -/
def uniformLevelHeight (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (v : closedBall (0 : normalHyperplane (distanceNormal hS R x)) (w/64)) :
    Icc (-(w/32)) (w/32) :=
  ⟨(existsUnique_uniform_level_height hS R hreach hw hwR hx v.val v.property).choose,
    (existsUnique_uniform_level_height hS R hreach hw hwR hx v.val v.property).choose_spec.1.1⟩

theorem uniformLevelHeight_spec (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (v : closedBall (0 : normalHyperplane (distanceNormal hS R x)) (w/64)) :
    infDist (x+(v.val : E)+(uniformLevelHeight hS R hreach hw hwR hx v).val •
      distanceNormal hS R x) S = w :=
  (existsUnique_uniform_level_height hS R hreach hw hwR hx v.val v.property).choose_spec.1.2

theorem uniformLevelHeight_unique (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (v : closedBall (0 : normalHyperplane (distanceNormal hS R x)) (w/64))
    {t : ℝ} (ht : t ∈ Icc (-(w/32)) (w/32))
    (he : infDist (x+(v.val : E)+t • distanceNormal hS R x) S = w) :
    (uniformLevelHeight hS R hreach hw hwR hx v).val = t := by
  exact (existsUnique_uniform_level_height hS R hreach hw hwR hx v.val v.property).unique
    ⟨(uniformLevelHeight hS R hreach hw hwR hx v).property,
      uniformLevelHeight_spec hS R hreach hw hwR hx v⟩ ⟨ht,he⟩

/-- The uniform height is continuous on its full closed disk. Compactness
of the fixed height interval and uniqueness make its graph closed. -/
theorem continuous_uniformLevelHeight (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w) :
    Continuous (uniformLevelHeight hS R hreach hw hwR hx) := by
  apply continuous_of_isClosed_graph
  have hgraph : (uniformLevelHeight hS R hreach hw hwR hx).graph =
      {p : closedBall (0 : normalHyperplane (distanceNormal hS R x)) (w/64) ×
        Icc (-(w/32)) (w/32) |
        infDist (x+(p.1.val : E)+p.2.val • distanceNormal hS R x) S = w} := by
    ext p
    change uniformLevelHeight hS R hreach hw hwR hx p.1 = p.2 ↔
      infDist (x+(p.1.val : E)+p.2.val • distanceNormal hS R x) S = w
    constructor
    · intro he
      simpa only [he] using uniformLevelHeight_spec hS R hreach hw hwR hx p.1
    · intro he
      exact Subtype.ext (uniformLevelHeight_unique hS R hreach hw hwR hx p.1 p.2.property he)
  rw [hgraph]
  apply isClosed_eq ((continuous_infDist_pt S).comp ?_) continuous_const
  fun_prop

theorem uniformLevelHeight_zero (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w) :
    (uniformLevelHeight hS R hreach hw hwR hx
      ⟨0,mem_closedBall_self (by positivity)⟩).val = 0 := by
  apply uniformLevelHeight_unique hS R hreach hw hwR hx
  · constructor <;> linarith
  · simpa only [Submodule.coe_zero,zero_smul,add_zero] using hx

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.normal_box_dist_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.normal_box_infDist_error_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.strictMonoOn_infDist_normal_line,
      ``ExtendibilityPaper.Geometry.NearestPoint.existsUnique_uniform_level_height,
      ``ExtendibilityPaper.Geometry.NearestPoint.uniformLevelHeight_spec,
      ``ExtendibilityPaper.Geometry.NearestPoint.uniformLevelHeight_unique,
      ``ExtendibilityPaper.Geometry.NearestPoint.continuous_uniformLevelHeight,
      ``ExtendibilityPaper.Geometry.NearestPoint.uniformLevelHeight_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
