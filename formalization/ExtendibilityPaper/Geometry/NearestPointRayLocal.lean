import ExtendibilityPaper.Geometry.NearestPointDerivative
import ExtendibilityPaper.Geometry.NearestPointSegment
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Local outward prolongation of nearest-point rays

The outward-ray property is derived from unique nearest points, rather than
assumed. Maximize squared distance minus a quadratic penalty on a compact
ambient ball. The maximum is interior, so Fermat's theorem and the actual
squared-distance derivative put the starting point on a backward nearest
segment. Uniqueness then identifies that segment's foot with the original
nearest point.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {S : Set E}

/-- An initially nearest point remains nearest after a genuine, explicitly
bounded outward step. Compactness of the ambient ball is supplied by
`ProperSpace`; finite-dimensional Euclidean spaces satisfy this hypothesis. -/
theorem local_outward_ray (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {x p : E} (hp : p ∈ S) (hxp : dist x p = infDist x S)
    (hd : 0 < infDist x S) {t : ℝ} (ht : 0 < t)
    (htR : t < (R-infDist x S)/4) :
    dist (x+(t/infDist x S) • (x-p)) p = infDist x S+t ∧
      infDist (x+(t/infDist x S) • (x-p)) S = infDist x S+t := by
  let d := infDist x S
  let radius := (R-d)/2
  let k := 1+d/t
  have hd0 : 0 < d := hd
  have hdR : d < R := by dsimp only [d]; linarith
  have hrad : 0 < radius := by dsimp only [radius]; linarith
  have htRad : 2*t < radius := by dsimp only [radius,d]; linarith
  have hk : 1 < k := by dsimp only [k]; linarith [div_pos hd0 ht]
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hne : S.Nonempty := ⟨p,hp⟩
  have hball : closedBall x radius ⊆ thickening R S := by
    intro z hz
    apply (mem_thickening_iff_infDist_lt hne).mpr
    have hh : infDist z S ≤ d+dist z x := infDist_le_infDist_add_dist
    have hz' : dist z x ≤ radius := hz
    dsimp only [radius] at hz'
    linarith
  let g : E → ℝ := fun z => infDist z S ^ 2-k*‖z-x‖ ^ 2
  have hg : Continuous g :=
    (continuous_infDist_pt S).pow 2 |>.sub
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall x radius).exists_isMaxOn
    ⟨x,mem_closedBall_self hrad.le⟩ hg.continuousOn
  have hyInterior : dist y x < radius := by
    by_contra hnot
    have hyEq : dist y x = radius := le_antisymm hy (not_lt.mp hnot)
    have hyNorm : ‖y-x‖ = radius := by simpa only [dist_eq_norm] using hyEq
    have hdy : infDist y S ≤ d+radius := by
      have hh : infDist y S ≤ d+dist y x := infDist_le_infDist_add_dist
      rwa [hyEq] at hh
    have hdySq : infDist y S ^ 2 ≤ (d+radius)^2 := by
      nlinarith [infDist_nonneg (x:=y) (s:=S)]
    have hval := hmax (mem_closedBall_self hrad.le : x ∈ closedBall x radius)
    change g x ≤ g y at hval
    dsimp only [g] at hval
    simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hval
    rw [hyNorm] at hval
    have hkt : (k-1)*t = d := by dsimp only [k]; field_simp; ring
    have hbound : 2*d*radius < (k-1)*radius^2 := by
      have hmul := mul_lt_mul_of_pos_left htRad (mul_pos hd0 hrad)
      nlinarith [mul_pos (sub_pos.mpr hk) hrad,ht]
    nlinarith
  have hyTube := hball hy
  let q := (map hS R ⟨y,hyTube⟩).val
  have hq : q ∈ S := (map hS R ⟨y,hyTube⟩).property
  have hyq : dist y q = infDist y S := map_dist hS R ⟨y,hyTube⟩
  have hlocal : IsLocalMax g y := hmax.isLocalMax
    (closedBall_mem_nhds_of_mem (by exact hyInterior))
  have hgderiv := (hasFDerivAt_infDist_sq hS R hreach hyTube).sub
    (((hasFDerivAt_id y).sub_const x).norm_sq.const_mul k)
  have hzero := hlocal.hasFDerivAt_eq_zero hgderiv
  have hvec : y-q = k • (y-x) := by
    apply ext_inner_right ℝ
    intro v
    have hh := congrArg (fun L => L v) hzero
    simp only [sub_apply,add_apply,smul_apply,innerSL_apply_apply,smul_eq_mul,zero_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,id_eq,two_smul] at hh
    rw [real_inner_smul_left]
    change inner ℝ (y-q) v + inner ℝ (y-q) v -
      k * (inner ℝ (y-x) v + inner ℝ (y-x) v) = 0 at hh
    linarith
  let c := 1-k⁻¹
  have hc0 : 0 ≤ c := by
    dsimp only [c]
    have hi : k⁻¹ ≤ 1 := (inv_le_one₀ hk0).mpr hk.le
    linarith
  have hc1 : c ≤ 1 := by dsimp only [c]; linarith [inv_nonneg.mpr hk0.le]
  have hck : c*k = k-1 := by dsimp only [c]; field_simp
  have hback : q+c • (y-q) = x := by
    rw [hvec,smul_smul,hck,sub_smul,one_smul]
    rw [← hvec]
    abel
  have hxq : dist x q = infDist x S := by
    simpa only [hback] using segment_dist_eq_infDist (c:=c) hq hyq hc0 hc1
  have hxTube : x ∈ thickening R S := (mem_thickening_iff_infDist_lt hne).mpr hdR
  have hqp : q = p := (hreach x hxTube).unique ⟨hq,hxq⟩ ⟨hp,hxp⟩
  rw [hqp] at hvec hyq
  have hlin : (k-1) • (y-x) = x-p := by
    rw [sub_smul,one_smul,← hvec]
    abel
  have hcancel : (t/d)*(k-1) = 1 := by
    dsimp only [k]
    field_simp
    ring
  have hstep : y-x = (t/d) • (x-p) := by
    rw [← hlin,smul_smul,hcancel,one_smul]
  have hyFormula : y = x+(t/d) • (x-p) := by
    rw [← hstep]
    abel
  have hnorm : ‖x-p‖ = d := by simpa only [dist_eq_norm] using hxp
  have hdist : dist y p = d+t := by
    rw [hyFormula,dist_eq_norm]
    have he : x+(t/d) • (x-p)-p = (1+t/d) • (x-p) := by
      rw [add_smul,one_smul]
      abel
    rw [he,norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ)≤1+t/d),hnorm]
    field_simp
  rw [hyFormula] at hyq hdist
  exact ⟨hdist,hyq.symm.trans hdist⟩

/-- The distance identity needed for continuation along the fixed outward ray. -/
theorem infDist_local_outward_ray (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {x p : E} (hp : p ∈ S) (hxp : dist x p = infDist x S)
    (hd : 0 < infDist x S) {t : ℝ} (ht : 0 < t)
    (htR : t < (R-infDist x S)/4) :
    infDist (x+(t/infDist x S) • (x-p)) S = infDist x S+t :=
  (local_outward_ray hS R hreach hp hxp hd ht htR).2

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.local_outward_ray,
      ``ExtendibilityPaper.Geometry.NearestPoint.infDist_local_outward_ray] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
