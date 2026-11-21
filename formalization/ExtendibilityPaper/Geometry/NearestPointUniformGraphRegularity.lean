import ExtendibilityPaper.Geometry.NearestPointUniformGraph

/-!
# C¹ regularity of the actual uniform distance-level graph

The continuous, uniquely chosen height agrees locally with the genuine
implicit function of squared distance. Thus the uniform graph is C¹ on
its open disk; its regularity is derived from reach, not postulated.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff InnerProductSpace

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {S : Set E}
variable (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
  {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)

/-- The uniform graph height, extended by zero outside its closed disk. -/
def uniformLevelGraph (v : normalHyperplane (distanceNormal hS R x)) : ℝ := by
  classical
  exact if hv : v ∈ closedBall 0 (w/64) then
    (uniformLevelHeight hS R hreach hw hwR hx ⟨v,hv⟩).val else 0

theorem uniformLevelGraph_eq (v : normalHyperplane (distanceNormal hS R x))
    (hv : v ∈ closedBall 0 (w/64)) :
    uniformLevelGraph hS R hreach hw hwR hx v =
      (uniformLevelHeight hS R hreach hw hwR hx ⟨v,hv⟩).val := by
  simp only [uniformLevelGraph,dite_eq_left hv]

theorem uniformLevelGraph_spec (v : normalHyperplane (distanceNormal hS R x))
    (hv : v ∈ closedBall 0 (w/64)) :
    infDist (x+(v:E)+uniformLevelGraph hS R hreach hw hwR hx v •
      distanceNormal hS R x) S = w := by
  rw [uniformLevelGraph_eq hS R hreach hw hwR hx v hv]
  exact uniformLevelHeight_spec hS R hreach hw hwR hx ⟨v,hv⟩

theorem uniformLevelGraph_mem (v : normalHyperplane (distanceNormal hS R x))
    (hv : v ∈ closedBall 0 (w/64)) :
    uniformLevelGraph hS R hreach hw hwR hx v ∈ Icc (-(w/32)) (w/32) := by
  rw [uniformLevelGraph_eq hS R hreach hw hwR hx v hv]
  exact (uniformLevelHeight hS R hreach hw hwR hx ⟨v,hv⟩).property

theorem continuousOn_uniformLevelGraph :
    ContinuousOn (uniformLevelGraph hS R hreach hw hwR hx) (closedBall 0 (w/64)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (closedBall 0 (w/64)).domRestrict (uniformLevelGraph hS R hreach hw hwR hx) =
      fun v => (uniformLevelHeight hS R hreach hw hwR hx v).val := by
    funext v
    exact uniformLevelGraph_eq hS R hreach hw hwR hx v.val v.property
  rw [he]
  exact continuous_subtype_val.comp (continuous_uniformLevelHeight hS R hreach hw hwR hx)

/-- Actual C¹ regularity at every interior horizontal point of the uniform disk. -/
theorem contDiffAt_uniformLevelGraph
    (v : normalHyperplane (distanceNormal hS R x)) (hv : v ∈ ball 0 (w/64)) :
    ContDiffAt ℝ 1 (uniformLevelGraph hS R hreach hw hwR hx) v := by
  let n := distanceNormal hS R x
  let V := normalHyperplane n
  let ψ : V → ℝ := uniformLevelGraph hS R hreach hw hwR hx
  let a : V × ℝ := (v,ψ v)
  let z : E := x+(v:E)+ψ v • n
  have hv' : v ∈ closedBall 0 (w/64) := ball_subset_closedBall hv
  have hψ : ContinuousAt ψ v :=
    (continuousOn_uniformLevelGraph hS R hreach hw hwR hx v hv').continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hv) ball_subset_closedBall)
  have hzlevel : infDist z S = w := uniformLevelGraph_spec hS R hreach hw hwR hx v hv'
  have hxA := closedBall_subset_distanceAnnulus hw hwR hx
    (mem_closedBall_self (by positivity : 0 ≤ w/4))
  have hxR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hxA
  have hn : ‖n‖ = 1 := norm_distanceNormal hS R hxR (hw.trans_eq hx.symm)
  have ht : |ψ v| ≤ w/32 := abs_le.mpr (uniformLevelGraph_mem hS R hreach hw hwR hx v hv')
  have hvnorm : ‖v‖ ≤ w/64 := by simpa only [mem_closedBall,dist_zero_right] using hv'
  have hzdist := normal_box_dist_le (x := x) hn v hvnorm ht
  have hz8 : z ∈ closedBall x (w/8) := mem_closedBall.mpr (hzdist.trans (by linarith))
  have hzA := closedBall_subset_distanceAnnulus hw hwR hx
    (closedBall_subset_closedBall (by linarith : w/8 ≤ w/4) hz8)
  have hzR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hzA
  let e : (V × ℝ) ≃L[ℝ] E := normalFrame n hn
  let F : V × ℝ → ℝ := fun p => infDist (x+e p) S ^ 2
  have hez : x+e a = z := by change x+((v:E)+ψ v • n) = x+(v:E)+ψ v • n; abel
  have hF : ContDiffAt ℝ 1 F a := by
    have hc := (contDiffOn_one_infDist_sq hS R hreach z hzR).contDiffAt
      (isOpen_thickening.mem_nhds hzR)
    rw [← hez] at hc
    exact hc.comp a (contDiffAt_const.add e.contDiff.contDiffAt)
  have hd : HasFDerivAt (fun y : E => infDist y S) (innerSL ℝ (distanceNormal hS R z)) z := by
    rw [← fderiv_infDist_eq_inner_distanceNormal hS R hreach hzR (hw.trans_eq hzlevel.symm)]
    exact (hasFDerivAt_infDist hS R hreach hzR (hw.trans_eq hzlevel.symm)).differentiableAt.hasFDerivAt
  have hd0 := hd.pow 2
  rw [← hez] at hd0
  have hd' := hd0.comp a (e.hasFDerivAt.const_add x)
  have hD : fderiv ℝ F a =
      ((2*w) • innerSL ℝ (distanceNormal hS R z)) ∘L (e : (V × ℝ) →L[ℝ] E) := by
    simpa only [F,hez,hzlevel,Nat.cast_ofNat,Nat.reduceSub,pow_one,nsmul_eq_mul,
      Function.comp_def] using hd'.fderiv
  let k : ℝ := 2*w*inner ℝ (distanceNormal hS R z) n
  have hk : 0 < k := by
    have hl := inner_distanceNormal_ge_half hS R hreach hw hwR hx hz8
    dsimp [k,n]
    positivity
  have hvertical : fderiv ℝ F a ∘L ContinuousLinearMap.inr ℝ V ℝ =
      k • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [hD,k,e,normalFrame,mul_assoc]
  have hinv : (fderiv ℝ F a ∘L ContinuousLinearMap.inr ℝ V ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := k⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      simp [hvertical,smul_smul,ne_of_gt hk]
    · ext
      simp [hvertical,smul_smul,ne_of_gt hk]
  have hp : Tendsto (fun u : V => (u,ψ u)) (𝓝 v) (𝓝 a) :=
    continuousAt_id.prodMk hψ
  have heq : ψ =ᶠ[𝓝 v] hF.implicitFunction (by norm_num) hinv := by
    filter_upwards [hp.eventually (hF.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv),
      isOpen_ball.mem_nhds hv] with u hu huB
    apply (hu.mp ?_).symm
    have huLevel := uniformLevelGraph_spec hS R hreach hw hwR hx u (ball_subset_closedBall huB)
    change infDist (x+e (u,ψ u)) S ^ 2 = infDist (x+e a) S ^ 2
    rw [hez,hzlevel]
    have he : x+e (u,ψ u) = x+(u:E)+ψ u • n := by
      change x+((u:E)+ψ u • n) = x+(u:E)+ψ u • n
      abel
    rw [he,huLevel]
  exact (hF.contDiffAt_implicitFunction (by norm_num) hinv).congr_of_eventuallyEq heq

theorem contDiffOn_uniformLevelGraph :
    ContDiffOn ℝ 1 (uniformLevelGraph hS R hreach hw hwR hx) (ball 0 (w/64)) :=
  fun v hv => (contDiffAt_uniformLevelGraph hS R hreach hw hwR hx v hv).contDiffWithinAt

/-- The graph tangent is orthogonal to the actual distance normal at its point. -/
theorem uniformLevelGraph_derivative_orthogonal
    (v : normalHyperplane (distanceNormal hS R x)) (hv : v ∈ ball 0 (w/64))
    (u : normalHyperplane (distanceNormal hS R x)) :
    inner ℝ (distanceNormal hS R
      (x+(v:E)+uniformLevelGraph hS R hreach hw hwR hx v • distanceNormal hS R x))
      ((u:E)+(fderiv ℝ (uniformLevelGraph hS R hreach hw hwR hx) v u) •
        distanceNormal hS R x) = 0 := by
  let n := distanceNormal hS R x
  let V := normalHyperplane n
  let ψ : V → ℝ := uniformLevelGraph hS R hreach hw hwR hx
  let z : E := x+(v:E)+ψ v • n
  have hv' : v ∈ closedBall 0 (w/64) := ball_subset_closedBall hv
  have hzlevel : infDist z S = w := uniformLevelGraph_spec hS R hreach hw hwR hx v hv'
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | he
    · simp only [he,infDist_empty] at hx
      linarith
    · exact he
  have hzR : z ∈ thickening R S :=
    (mem_thickening_iff_infDist_lt hne).mpr (hzlevel.trans_lt (by linarith))
  have hd : HasFDerivAt (fun y : E => infDist y S) (innerSL ℝ (distanceNormal hS R z)) z := by
    rw [← fderiv_infDist_eq_inner_distanceNormal hS R hreach hzR (hw.trans_eq hzlevel.symm)]
    exact (hasFDerivAt_infDist hS R hreach hzR (hw.trans_eq hzlevel.symm)).differentiableAt.hasFDerivAt
  have hψ : HasFDerivAt ψ (fderiv ℝ ψ v) v :=
    (contDiffAt_uniformLevelGraph hS R hreach hw hwR hx v hv).differentiableAt
      (by norm_num) |>.hasFDerivAt
  have hparam : HasFDerivAt (fun a : V => x+(a:E)+ψ a • n)
      (V.subtypeL+(fderiv ℝ ψ v).smulRight n) v :=
    (V.subtypeL.hasFDerivAt.const_add x).add (hψ.smul_const n)
  have hcomp := hd.comp v hparam
  have he : (fun a : V => infDist (x+(a:E)+ψ a • n) S) =ᶠ[𝓝 v] fun _ => w := by
    filter_upwards [isOpen_ball.mem_nhds hv] with a ha
    exact uniformLevelGraph_spec hS R hreach hw hwR hx a (ball_subset_closedBall ha)
  have hc : HasFDerivAt (𝕜 := ℝ) (fun a : V => infDist (x+(a:E)+ψ a • n) S) 0 v :=
    (hasFDerivAt_const (𝕜 := ℝ) w v).congr_of_eventuallyEq he
  have hzero := hcomp.unique hc
  have heval := congrArg (fun D : V →L[ℝ] ℝ => D u) hzero
  exact heval

/-- The derivative is the usual implicit graph formula, with a denominator
bounded away from zero by the quantitative normal control. -/
theorem fderiv_uniformLevelGraph_apply
    (v : normalHyperplane (distanceNormal hS R x)) (hv : v ∈ ball 0 (w/64))
    (u : normalHyperplane (distanceNormal hS R x)) :
    fderiv ℝ (uniformLevelGraph hS R hreach hw hwR hx) v u =
      -inner ℝ (distanceNormal hS R
        (x+(v:E)+uniformLevelGraph hS R hreach hw hwR hx v • distanceNormal hS R x)) (u:E) /
      inner ℝ (distanceNormal hS R
        (x+(v:E)+uniformLevelGraph hS R hreach hw hwR hx v • distanceNormal hS R x))
        (distanceNormal hS R x) := by
  have hv' : v ∈ closedBall 0 (w/64) := ball_subset_closedBall hv
  have hxA := closedBall_subset_distanceAnnulus hw hwR hx
    (mem_closedBall_self (by positivity : 0 ≤ w/4))
  have hxR := distanceAnnulus_subset_thickening (by linarith : 0 < R) (half_pos hw) hxA
  have hn := norm_distanceNormal hS R hxR (hw.trans_eq hx.symm)
  have ht := abs_le.mpr (uniformLevelGraph_mem hS R hreach hw hwR hx v hv')
  have hvnorm : ‖v‖ ≤ w/64 := by simpa only [mem_closedBall,dist_zero_right] using hv'
  have hzdist := normal_box_dist_le (x := x) hn v hvnorm ht
  have hl := inner_distanceNormal_ge_half hS R hreach hw hwR hx
    (mem_closedBall.mpr (hzdist.trans (by linarith : 3*w/64 ≤ w/8)))
  have ho := uniformLevelGraph_derivative_orthogonal hS R hreach hw hwR hx v hv u
  rw [inner_add_right,inner_smul_right] at ho
  apply (eq_div_iff (by linarith)).mpr
  linarith

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.uniformLevelGraph_spec,
      ``ExtendibilityPaper.Geometry.NearestPoint.continuousOn_uniformLevelGraph,
      ``ExtendibilityPaper.Geometry.NearestPoint.contDiffAt_uniformLevelGraph,
      ``ExtendibilityPaper.Geometry.NearestPoint.contDiffOn_uniformLevelGraph,
      ``ExtendibilityPaper.Geometry.NearestPoint.uniformLevelGraph_derivative_orthogonal,
      ``ExtendibilityPaper.Geometry.NearestPoint.fderiv_uniformLevelGraph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
