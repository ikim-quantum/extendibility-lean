import ExtendibilityPaper.Geometry.NearestPointUniformGraphRegularity

/-!
# Quantitative C¹,¹ bounds for the actual uniform distance-level graph

Reach controls the normal, hence the derivative of the constructed graph.
The resulting height is 1-Lipschitz, its ambient graph is 2-Lipschitz, and
its derivative varies at a dimension-independent rate proportional to `1/w`.
-/

noncomputable section
open Set Metric
open scoped ContDiff InnerProductSpace NNReal

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {S : Set E}
variable (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
  {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)

/-- The actual ambient graph over the base normal hyperplane. -/
def uniformLevelGraphMap (v : normalHyperplane (distanceNormal hS R x)) : E :=
  x+(v:E)+uniformLevelGraph hS R hreach hw hwR hx v • distanceNormal hS R x

theorem uniformLevelGraphMap_dist_le
    (v : normalHyperplane (distanceNormal hS R x)) (hv : v ∈ closedBall 0 (w/64)) :
    dist (uniformLevelGraphMap hS R hreach hw hwR hx v) x ≤ 3*w/64 := by
  have hxA := closedBall_subset_distanceAnnulus hw hwR hx
    (mem_closedBall_self (by positivity : 0 ≤ w/4))
  have hxR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hxA
  have hn := norm_distanceNormal hS R hxR (hw.trans_eq hx.symm)
  have ht := abs_le.mpr (uniformLevelGraph_mem hS R hreach hw hwR hx v hv)
  have hvnorm : ‖v‖ ≤ w/64 := by simpa only [mem_closedBall,dist_zero_right] using hv
  exact normal_box_dist_le (x := x) hn v hvnorm ht

/-- Quantitative transversality of every point on the closed uniform graph. -/
theorem uniformLevelGraph_normal_control
    (v : normalHyperplane (distanceNormal hS R x)) (hv : v ∈ closedBall 0 (w/64)) :
    ‖distanceNormal hS R (uniformLevelGraphMap hS R hreach hw hwR hx v)-distanceNormal hS R x‖ ≤ 1/2 ∧
    (1/2 : ℝ) ≤ inner ℝ (distanceNormal hS R (uniformLevelGraphMap hS R hreach hw hwR hx v))
      (distanceNormal hS R x) := by
  have hm : uniformLevelGraphMap hS R hreach hw hwR hx v ∈ closedBall x (w/8) :=
    mem_closedBall.mpr ((uniformLevelGraphMap_dist_le hS R hreach hw hwR hx v hv).trans (by linarith))
  exact ⟨distanceNormal_sub_norm_le_half hS R hreach hw hwR hx hm,
    inner_distanceNormal_ge_half hS R hreach hw hwR hx hm⟩

/-- The actual height derivative has operator norm at most one. -/
theorem norm_fderiv_uniformLevelGraph_le
    (v : normalHyperplane (distanceNormal hS R x)) (hv : v ∈ ball 0 (w/64)) :
    ‖fderiv ℝ (uniformLevelGraph hS R hreach hw hwR hx) v‖ ≤ 1 := by
  let n := distanceNormal hS R x
  let N := distanceNormal hS R (uniformLevelGraphMap hS R hreach hw hwR hx v)
  obtain ⟨hd,hb⟩ := uniformLevelGraph_normal_control hS R hreach hw hwR hx v (ball_subset_closedBall hv)
  have hbpos : 0 < inner ℝ N n := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  have horth : inner ℝ n (u:E) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
  have hnum : |inner ℝ N (u:E)| ≤ (1/2:ℝ)*‖u‖ := by
    have he := abs_real_inner_le_norm (N-n) (u:E)
    rw [inner_sub_left,horth,sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg u))
  rw [fderiv_uniformLevelGraph_apply hS R hreach hw hwR hx v hv u]
  change ‖-inner ℝ N (u:E) / inner ℝ N n‖ ≤ 1*‖u‖
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hbpos,one_mul]
  apply (div_le_iff₀ hbpos).mpr
  exact hnum.trans (by nlinarith [norm_nonneg u])

/-- The chosen height is 1-Lipschitz on its open disk. -/
theorem lipschitzOnWith_uniformLevelGraph :
    LipschitzOnWith 1 (uniformLevelGraph hS R hreach hw hwR hx) (ball 0 (w/64)) := by
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun v hv => (contDiffAt_uniformLevelGraph hS R hreach hw hwR hx v hv).differentiableAt
      (by norm_num))
    (fun v hv => ?_) (convex_ball _ _)
  exact norm_fderiv_uniformLevelGraph_le hS R hreach hw hwR hx v hv

/-- The same bound holds on the entire closed disk by the established continuity. -/
theorem lipschitzOnWith_uniformLevelGraph_closedBall :
    LipschitzOnWith 1 (uniformLevelGraph hS R hreach hw hwR hx) (closedBall 0 (w/64)) := by
  have hcl : closure (ball (0 : normalHyperplane (distanceNormal hS R x)) (w/64)) =
      closedBall 0 (w/64) := closure_ball _ (by positivity)
  rw [← hcl]
  apply LipschitzOnWith.closure
  · rw [hcl]
    exact continuousOn_uniformLevelGraph hS R hreach hw hwR hx
  · exact lipschitzOnWith_uniformLevelGraph hS R hreach hw hwR hx

/-- The actual ambient graph has Lipschitz constant two on the full closed disk. -/
theorem lipschitzOnWith_uniformLevelGraphMap :
    LipschitzOnWith 2 (uniformLevelGraphMap hS R hreach hw hwR hx) (closedBall 0 (w/64)) := by
  have hxA := closedBall_subset_distanceAnnulus hw hwR hx
    (mem_closedBall_self (by positivity : 0 ≤ w/4))
  have hxR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hxA
  have hn := norm_distanceNormal hS R hxR (hw.trans_eq hx.symm)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have hψ := (lipschitzOnWith_uniformLevelGraph_closedBall hS R hreach hw hwR hx).dist_le_mul u hu v hv
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hψ
  let ψ := uniformLevelGraph hS R hreach hw hwR hx
  have he : uniformLevelGraphMap hS R hreach hw hwR hx u-
      uniformLevelGraphMap hS R hreach hw hwR hx v =
      ((u:E)-(v:E))+(ψ u-ψ v) • distanceNormal hS R x := by
    dsimp [uniformLevelGraphMap,ψ]
    rw [sub_smul]
    abel
  rw [dist_eq_norm,he]
  have hb := norm_add_le ((u:E)-(v:E)) ((ψ u-ψ v) • distanceNormal hS R x)
  rw [norm_smul,hn,mul_one,Real.norm_eq_abs] at hb
  have huv : ‖(u:E)-(v:E)‖ = dist u v := by rw [dist_eq_norm]; rfl
  rw [huv] at hb
  change ‖((u:E)-(v:E))+(ψ u-ψ v) • distanceNormal hS R x‖ ≤ 2*dist u v
  linarith

/-- Actual graph derivatives vary at a dimension-independent rate `32/w`. -/
theorem norm_fderiv_uniformLevelGraph_sub_le
    (v : normalHyperplane (distanceNormal hS R x)) (hv : v ∈ ball 0 (w/64))
    (v' : normalHyperplane (distanceNormal hS R x)) (hv' : v' ∈ ball 0 (w/64)) :
    ‖fderiv ℝ (uniformLevelGraph hS R hreach hw hwR hx) v-
      fderiv ℝ (uniformLevelGraph hS R hreach hw hwR hx) v'‖ ≤ (32/w)*dist v v' := by
  let n := distanceNormal hS R x
  let N := distanceNormal hS R (uniformLevelGraphMap hS R hreach hw hwR hx v)
  let N' := distanceNormal hS R (uniformLevelGraphMap hS R hreach hw hwR hx v')
  let D := fderiv ℝ (uniformLevelGraph hS R hreach hw hwR hx) v
  let D' := fderiv ℝ (uniformLevelGraph hS R hreach hw hwR hx) v'
  have hvC := ball_subset_closedBall hv
  have hvC' := ball_subset_closedBall hv'
  have hxA := closedBall_subset_distanceAnnulus hw hwR hx
    (mem_closedBall_self (by positivity : 0 ≤ w/4))
  have hxR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hxA
  have hn : ‖n‖ = 1 := norm_distanceNormal hS R hxR (hw.trans_eq hx.symm)
  have hb : (1/2 : ℝ) ≤ inner ℝ N n :=
    (uniformLevelGraph_normal_control hS R hreach hw hwR hx v hvC).2
  have hD' : ‖D'‖ ≤ 1 := norm_fderiv_uniformLevelGraph_le hS R hreach hw hwR hx v' hv'
  have hN : ‖N-N'‖ ≤ (8/w)*dist v v' := by
    have hvM : uniformLevelGraphMap hS R hreach hw hwR hx v ∈ closedBall x (w/4) :=
      mem_closedBall.mpr ((uniformLevelGraphMap_dist_le hS R hreach hw hwR hx v hvC).trans (by linarith))
    have hvM' : uniformLevelGraphMap hS R hreach hw hwR hx v' ∈ closedBall x (w/4) :=
      mem_closedBall.mpr ((uniformLevelGraphMap_dist_le hS R hreach hw hwR hx v' hvC').trans (by linarith))
    have he := (lipschitzOnWith_distanceNormal_closedBall hS R hreach hw hwR hx).dist_le_mul
      _ hvM _ hvM'
    rw [dist_eq_norm] at he
    have hg := (lipschitzOnWith_uniformLevelGraphMap hS R hreach hw hwR hx).dist_le_mul v hvC v' hvC'
    change dist (uniformLevelGraphMap hS R hreach hw hwR hx v)
      (uniformLevelGraphMap hS R hreach hw hwR hx v') ≤ 2*dist v v' at hg
    change ‖N-N'‖ ≤ (4/w)*dist (uniformLevelGraphMap hS R hreach hw hwR hx v)
      (uniformLevelGraphMap hS R hreach hw hwR hx v') at he
    calc
      ‖N-N'‖ ≤ (4/w)*(2*dist v v') := he.trans
        (mul_le_mul_of_nonneg_left hg (by positivity))
      _ = (8/w)*dist v v' := by ring
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hu : ‖D' u‖ ≤ ‖u‖ := by
    calc
      ‖D' u‖ ≤ ‖D'‖*‖u‖ := D'.le_opNorm u
      _ ≤ 1*‖u‖ := mul_le_mul_of_nonneg_right hD' (norm_nonneg u)
      _ = ‖u‖ := one_mul _
  have ht : ‖(u:E)+D' u • n‖ ≤ 2*‖u‖ := by
    have he := norm_add_le (u:E) (D' u • n)
    rw [norm_smul,hn,mul_one] at he
    change ‖(u:E)+D' u • n‖ ≤ ‖u‖+‖D' u‖ at he
    linarith
  have horth := uniformLevelGraph_derivative_orthogonal hS R hreach hw hwR hx v hv u
  have horth' := uniformLevelGraph_derivative_orthogonal hS R hreach hw hwR hx v' hv' u
  change inner ℝ N ((u:E)+D u • n) = 0 at horth
  change inner ℝ N' ((u:E)+D' u • n) = 0 at horth'
  have he : inner ℝ (N-N') ((u:E)+D' u • n) = -(D u-D' u)*inner ℝ N n := by
    rw [inner_sub_left,horth',sub_zero,inner_add_right,inner_smul_right]
    rw [inner_add_right,inner_smul_right] at horth
    nlinarith
  have hi := abs_real_inner_le_norm (N-N') ((u:E)+D' u • n)
  rw [he,abs_mul,abs_neg,abs_of_nonneg (by linarith : 0 ≤ inner ℝ N n)] at hi
  have hi' : |D u-D' u| * inner ℝ N n ≤ 2*‖N-N'‖*‖u‖ :=
    hi.trans (by nlinarith [norm_nonneg (N-N')])
  have hl : (1/2:ℝ)*|D u-D' u| ≤ |D u-D' u| * inner ℝ N n := by
    nlinarith [abs_nonneg (D u-D' u)]
  have hraw : |D u-D' u| ≤ 4*‖N-N'‖*‖u‖ := by linarith
  change |D u-D' u| ≤ ((32/w)*dist v v')*‖u‖
  calc
    |D u-D' u| ≤ 4*‖N-N'‖*‖u‖ := hraw
    _ ≤ 4*((8/w)*dist v v')*‖u‖ := by gcongr
    _ = ((32/w)*dist v v')*‖u‖ := by ring

/-- Quantitative C¹,¹ regularity follows directly from reach. -/
theorem lipschitzOnWith_fderiv_uniformLevelGraph :
    LipschitzOnWith ⟨32/w,by positivity⟩
      (fderiv ℝ (uniformLevelGraph hS R hreach hw hwR hx)) (ball 0 (w/64)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv v' hv'
  convert norm_fderiv_uniformLevelGraph_sub_le hS R hreach hw hwR hx v hv v' hv' using 1
  · exact dist_eq_norm _ _
  · rfl

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.uniformLevelGraphMap_dist_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.uniformLevelGraph_normal_control,
      ``ExtendibilityPaper.Geometry.NearestPoint.norm_fderiv_uniformLevelGraph_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.lipschitzOnWith_uniformLevelGraph,
      ``ExtendibilityPaper.Geometry.NearestPoint.lipschitzOnWith_uniformLevelGraph_closedBall,
      ``ExtendibilityPaper.Geometry.NearestPoint.lipschitzOnWith_uniformLevelGraphMap,
      ``ExtendibilityPaper.Geometry.NearestPoint.norm_fderiv_uniformLevelGraph_sub_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.lipschitzOnWith_fderiv_uniformLevelGraph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
