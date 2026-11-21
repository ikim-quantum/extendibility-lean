import ExtendibilityPaper.SectionNine.HairpinProximalShellGraph

/-! # Recognition of the true attachment in the normalized hairpin

A coincidence between the narrow handle and a narrow ring on the
material core forces the handle parameter to be the designated endpoint.
The conclusion recovers the attachment label even if the physical
handle also crosses the ring on its way back. -/
noncomputable section
open Set Metric Function Topology Real
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry MovingAnnuli SectionEight
open BridgeSpine.CapHandle
variable {d : ℕ} (S : BridgeShape d)
local notation "V" => Hairpin.Ambient d
local notation "P" => ℝ × Geometry.Ambient (d+1)

/-- The bend never gives a material coincidence. At a coincidence the
parameter is in the straight arm with the matching sign. -/
private theorem straight_at_join {x y : V} (hx : x∈bridgeDomain d S.K S.q S.w S.e)
    (i : Bool) (same : handleChart d (3/4) S.q x=placedMap d 1 S.K S.q i y)
    (thin : ‖transverse d y‖≤1/8) (ax : y 0≤ -8) :
    1 < |x 0| ∧ S.q*height (x 0)=ordinate S.q i ∧
      ((i=false → 1<x 0) ∧ (i=true → x 0< -1)) := by
  have near := S.near x hx
  rw [same,dist_eq_norm] at near
  have at₀ := (PiLp.norm_apply_le (placedMap d 1 S.K S.q i y-Hairpin.core d (3/4) S.q (x 0)) (0:Fin (d+2))).trans_lt near
  have at₁ := (PiLp.norm_apply_le (placedMap d 1 S.K S.q i y-Hairpin.core d (3/4) S.q (x 0)) (1:Fin (d+2))).trans_lt near
  simp only [Real.norm_eq_abs,PiLp.sub_apply,placedMap,one_mul,one_smul,PiLp.add_apply,
    plane_zero,plane_one,Hairpin.core] at at₀ at₁
  have narrow := (PiLp.norm_apply_le (transverse d y) (1:Fin (d+2))).trans thin
  simp only [Real.norm_eq_abs,transverse,PiLp.sub_apply,plane_one,sub_zero] at narrow
  have hq := S.q_pos
  have hK := S.bound
  have sep := S.separated
  have off : 1 < |x 0| := by
    by_contra! bad
    have sq : (x 0)^2≤1 := by nlinarith [sq_le_sq₀ (abs_nonneg (x 0)) (by norm_num) |>.mpr bad,sq_abs (x 0)]
    linarith [(abs_lt.mp at₀).1,mul_nonneg hq.le (show 0≤1-(x 0)^2 by linarith)]
  refine ⟨off,?_⟩
  rcases lt_abs.mp off with pos|neg
  · rw [height_upper pos.le,mul_one] at at₁ ⊢
    cases i
    · exact ⟨rfl,fun _ => pos,by simp⟩
    · norm_num [ordinate] at at₁
      linarith [(abs_lt.mp at₁).1,(abs_le.mp narrow).2]
  · have neg' : x 0< -1 := by linarith
    rw [height_lower neg'.le,mul_neg_one] at at₁ ⊢
    cases i
    · norm_num [ordinate] at at₁
      linarith [(abs_lt.mp at₁).2,(abs_le.mp narrow).1]
    · exact ⟨rfl,by simp,fun _ => neg'⟩

theorem material_attachment_parameter (i : Bool) {p : P}
    (hp : p∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1)
    {y : V} (core : y∈(Shoulder.core d (le_refl (0:ℝ))).image) (ring : y∈range (innerRing d).map)
    (same : S.tubeMap p=placedMap d 1 S.K S.q i y) : p.1=portSign i := by
  let x := S.tubeCoord p
  let t := x 0
  let v := Hairpin.normalFrame t (transverse d x)
  let a := 3/4+S.q*(2-t^2)+1+graphHeight (‖transverse d x‖^2)
  have narrow := S.tubeCoord_mem (abs_le.mpr hp.1) (mem_closedBall_zero_iff.mp hp.2)
  obtain ⟨thin,graph,low⟩ := proximal_shell_graph core ring
  obtain ⟨off,side,hneg,hpos⟩ := S.straight_at_join (S.handleDomain_subset_bridgeDomain narrow) i same thin low
  have perpendicular := normalFrame_coordinates 0 1 t (transverse d x)
  rw [straight_tangent d off] at perpendicular
  have vzero : v 0=0 := by
    change ⟪v,(-2*t) • EuclideanSpace.single 0 (1:ℝ)⟫=_ at perpendicular
    simp only [real_inner_smul_right,EuclideanSpace.inner_single_right,one_mul,mul_one] at perpendicular
    have zero : transverse d x 0=0 := by simp [transverse]
    rw [zero,mul_zero] at perpendicular
    have ht : t≠0 := by intro h; change 1 < |t| at off; rw [h,abs_zero] at off; linarith
    rcases mul_eq_zero.mp perpendicular with bad|good
    · exact False.elim (ht (by linarith))
    · exact good
  have form : y=v+(a+(S.K+1)) • axis d := by
    change handleChart d (3/4) S.q x=placedMap d 1 S.K S.q i y at same
    rw [handleChart_apply] at same
    change plane d (3/4+S.q*(2-t^2)) (S.q*height t)+v+_=
      plane d (-(1:ℝ)*(S.K+1)) (ordinate S.q i)+(1:ℝ) • y at same
    rw [side,one_smul] at same
    unfold plane axis at same
    dsimp only [a,axis]
    linear_combination (norm := module) -same
  have axis_y : y 0=a+(S.K+1) := by rw [form]; simp [axis,vzero]
  have tr_y : transverse d y=v := by
    unfold transverse
    rw [axis_y,form]
    simp [plane,axis]
  rw [axis_y,tr_y,normalFrame_norm] at graph
  have bound : -1≤p.1 ∧ p.1≤1 := hp.1
  have L := S.halfLength_pos
  have size := S.halfLength_sq
  have time : t= -S.halfLength*p.1 := S.tubeCoord_zero p
  have gap : S.q*(S.halfLength^2-t^2)≤0 := by
    dsimp only [a] at graph
    have eq : S.q*S.halfLength^2=2*S.q+(3/4+S.K+10) := by
      rw [size,mul_add,mul_comm S.q (_ / _),div_mul_cancel₀ _ S.q_pos.ne']; ring
    linarith
  have t2 : S.halfLength^2≤t^2 := by
    nlinarith [nonpos_of_mul_nonpos_right gap S.q_pos]
  have p2 : 1≤p.1^2 := by
    rw [time,mul_pow,neg_sq] at t2
    exact (le_of_mul_le_mul_left (a:=S.halfLength^2) (b:=(1:ℝ)) (c:=p.1^2)
      (by simpa only [mul_one] using t2) (by positivity))
  have upper : p.1^2≤1 := by
    have h := mul_nonneg (sub_nonneg.mpr bound.2) (show 0≤1+p.1 by linarith [bound.1])
    nlinarith
  rcases sq_eq_one_iff.mp (le_antisymm upper p2) with plus|minus
  · cases i
    · have wrong := hneg rfl
      change 1<t at wrong
      rw [time,plus,mul_one] at wrong
      linarith
    · exact plus
  · cases i
    · exact minus
    · have wrong := hpos rfl
      change t< -1 at wrong
      rw [time,minus,mul_neg_one,neg_neg] at wrong
      linarith

end ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape
#print axioms ExtendibilityPaper.SectionNine.HairpinJoin.BridgeShape.material_attachment_parameter
