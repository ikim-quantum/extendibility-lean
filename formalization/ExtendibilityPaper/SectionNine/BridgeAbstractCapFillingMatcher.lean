import ExtendibilityPaper.SectionNine.BridgeAbstractCapFilling
import ExtendibilityPaper.SectionNine.BridgeCapParametrizedPlacement
import ExtendibilityPaper.Geometry.SmoothChartSupportedMotion
import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallImages

/-! A marked matcher for the second hole after the first cap is absorbed.

After the first cap of a round body with a concentric hole is absorbed by
the radial extension `capShift 0 φ.symm`, the second hole, a round ball
about `c₂`, is moved to the image of that ball. The outer sphere is not
moved, since it is a sphere about the center.

The radial collar of the second hole is moved with it. A map which takes
the moved hole onto a round ball only as a set, or only on its boundary
sphere, does not send this collar to radial segments, and a second radial
absorption after such a map is merely continuous across the second seam.
The matcher here is pointwise on a whole neighborhood: an ambient
diffeomorphism `A` which maps the closed ball of radius `R` onto itself and
satisfies

  `A (capShift 0 φ.symm (c₂ + x)) = shrink R x`  for `‖x‖ ≤ r`,

where `r` is larger than the radius of the second hole and
`shrink R x = (R / √(1 + ‖x‖²)) • x` is the radial model which maps the whole
space onto the open ball of radius `R`. So the moved hole goes onto a
concentric round ball, and its moved radial collar goes onto radial
segments, with the direction unchanged.

The construction reads the moved neighborhood in the chart of the open ball
of radius `R` given by the inverse of `shrink R`, applies the parametrized
placement of a disk with a compactly supported isotopy, and transports the
motion back. It is the identity outside the open ball. The orthogonal map
left free by the placement is undone by a linear isometry, with which
`shrink R` commutes, so the matcher is this linear isometry on the outer
sphere and beyond. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap
open ExtendibilityPaper.Geometry
variable {d : ℕ}

/-! ### The radial model of the open ball -/

/-- The radial model: a diffeomorphism of the whole space onto the open
ball of radius `R`. -/
def shrink (R : ℝ) (x : Ambient d) : Ambient d := R • (Real.sqrt (1 + ‖x‖^2))⁻¹ • x

theorem root_pos (x : Ambient d) : 0 < Real.sqrt (1 + ‖x‖^2) := Real.sqrt_pos.mpr (by positivity)

theorem univBall_eq_shrink {R : ℝ} (hR : 0 < R) (x : Ambient d) :
    OpenPartialHomeomorph.univBall (0 : Ambient d) R x = shrink R x := by
  simp [shrink,OpenPartialHomeomorph.univBall,hR,OpenPartialHomeomorph.univUnitBall_apply,
    OpenPartialHomeomorph.unitBallBall]

theorem contDiff_shrink (R : ℝ) : ContDiff ℝ ∞ (shrink R : Ambient d → Ambient d) := by
  have n : ContDiff ℝ ∞ fun x : Ambient d => 1 + ‖x‖^2 := contDiff_const.add (contDiff_norm_sq ℝ)
  have r : ContDiff ℝ ∞ fun x : Ambient d => Real.sqrt (1 + ‖x‖^2) :=
    n.sqrt (fun x => by positivity)
  have i : ContDiff ℝ ∞ fun x : Ambient d => (Real.sqrt (1 + ‖x‖^2))⁻¹ :=
    r.inv (fun x => (root_pos x).ne')
  have s : ContDiff ℝ ∞ fun x : Ambient d => (Real.sqrt (1 + ‖x‖^2))⁻¹ • x := i.smul contDiff_id
  exact s.const_smul R

/-- The model commutes with linear isometries. -/
theorem shrink_isometry (R : ℝ) (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) (x : Ambient d) :
    shrink R (O x) = O (shrink R x) := by
  simp only [shrink,LinearIsometryEquiv.norm_map,map_smul]

theorem norm_shrink {R : ℝ} (hR : 0 < R) (x : Ambient d) :
    ‖shrink R x‖ = R * ‖x‖ / Real.sqrt (1 + ‖x‖^2) := by
  have pos := root_pos x
  rw [shrink,norm_smul,norm_smul,Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg (inv_nonneg.mpr pos.le)]
  field_simp

/-- The radius of the image of the sphere of radius `s`. -/
def shrinkRadius (R s : ℝ) : ℝ := R * s / Real.sqrt (1 + s^2)

theorem shrinkRadius_lt {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) : shrinkRadius R s < R := by
  have pos : 0 < Real.sqrt (1 + s^2) := Real.sqrt_pos.mpr (by positivity)
  have big : s < Real.sqrt (1 + s^2) := by
    rw [Real.lt_sqrt hs]
    linarith
  rw [shrinkRadius,div_lt_iff₀ pos]
  exact mul_lt_mul_of_pos_left big hR

theorem shrinkRadius_pos {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 < s) : 0 < shrinkRadius R s :=
  div_pos (mul_pos hR hs) (Real.sqrt_pos.mpr (by positivity))

theorem shrink_zero (R : ℝ) : shrink R (0 : Ambient d) = 0 := by
  rw [shrink,smul_zero,smul_zero]

theorem shrinkRadius_nonneg {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ shrinkRadius R s :=
  div_nonneg (mul_nonneg hR.le hs) (Real.sqrt_nonneg _)

/-- The radius of the model is strictly increasing. -/
theorem shrinkRadius_le_iff {R : ℝ} (hR : 0 < R) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    shrinkRadius R s ≤ shrinkRadius R t ↔ s ≤ t := by
  have ps : 0 < Real.sqrt (1 + s^2) := Real.sqrt_pos.mpr (by positivity)
  have pt : 0 < Real.sqrt (1 + t^2) := Real.sqrt_pos.mpr (by positivity)
  have ss := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + s^2)
  have st := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + t^2)
  rw [shrinkRadius,shrinkRadius,div_le_div_iff₀ ps pt]
  constructor
  · intro h
    have h' : s * Real.sqrt (1 + t^2) ≤ t * Real.sqrt (1 + s^2) := by
      have := h
      nlinarith
    have sq : (s * Real.sqrt (1 + t^2))^2 ≤ (t * Real.sqrt (1 + s^2))^2 :=
      pow_le_pow_left₀ (by positivity) h' 2
    rw [mul_pow,mul_pow,ss,st] at sq
    have : s^2 ≤ t^2 := by nlinarith
    exact (sq_le_sq₀ hs ht).mp this
  · intro h
    have sq : (s * Real.sqrt (1 + t^2))^2 ≤ (t * Real.sqrt (1 + s^2))^2 := by
      rw [mul_pow,mul_pow,ss,st]
      have : s^2 ≤ t^2 := pow_le_pow_left₀ hs h 2
      nlinarith
    have h' : s * Real.sqrt (1 + t^2) ≤ t * Real.sqrt (1 + s^2) :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp sq
    nlinarith

theorem norm_shrink_eq {R : ℝ} (hR : 0 < R) (x : Ambient d) :
    ‖shrink R x‖ = shrinkRadius R ‖x‖ := norm_shrink hR x

theorem norm_shrink_lt {R : ℝ} (hR : 0 < R) (x : Ambient d) : ‖shrink R x‖ < R := by
  rw [norm_shrink_eq hR]
  exact shrinkRadius_lt hR (norm_nonneg x)

/-- On the sphere of radius `s` the model is a dilation. -/
theorem shrink_polar {R : ℝ} (n : RoundBall.Boundary d) {s : ℝ} (hs : 0 ≤ s) :
    shrink R (s • n.val) = shrinkRadius R s • n.val := by
  have unit : ‖(n : Ambient d)‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  rw [shrink,norm_smul,Real.norm_of_nonneg hs,unit,mul_one,shrinkRadius,smul_smul,smul_smul]
  congr 1
  ring

/-- The inverse of the model on the open ball. -/
def unshrink (R : ℝ) (w : Ambient d) : Ambient d := (Real.sqrt (R^2 - ‖w‖^2))⁻¹ • w

theorem shrink_unshrink {R : ℝ} (hR : 0 < R) {w : Ambient d} (hw : ‖w‖ < R) :
    shrink R (unshrink R w) = w := by
  have gap : 0 < R^2 - ‖w‖^2 := by nlinarith [norm_nonneg w]
  have g := Real.sqrt_pos.mpr gap
  have gs := Real.sq_sqrt gap.le
  have nx : ‖unshrink R w‖^2 = ‖w‖^2 / (R^2 - ‖w‖^2) := by
    rw [unshrink,norm_smul,mul_pow,norm_inv,Real.norm_of_nonneg g.le,inv_pow,gs]
    field_simp
  have root : Real.sqrt (1 + ‖unshrink R w‖^2) = R / Real.sqrt (R^2 - ‖w‖^2) := by
    rw [nx,show 1 + ‖w‖^2 / (R^2 - ‖w‖^2) = (R / Real.sqrt (R^2 - ‖w‖^2))^2 by
      rw [div_pow,gs]
      field_simp
      ring]
    exact Real.sqrt_sq (div_nonneg hR.le g.le)
  rw [shrink,root,unshrink,smul_smul,smul_smul]
  have one : R * (R / Real.sqrt (R^2 - ‖w‖^2))⁻¹ * (Real.sqrt (R^2 - ‖w‖^2))⁻¹ = 1 := by
    field_simp
  rw [one,one_smul]

theorem unshrink_shrink {R : ℝ} (hR : 0 < R) (x : Ambient d) : unshrink R (shrink R x) = x := by
  have pos := root_pos x
  have sq := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + ‖x‖^2)
  have gap : R^2 - ‖shrink R x‖^2 = (R / Real.sqrt (1 + ‖x‖^2))^2 := by
    rw [norm_shrink hR,div_pow,div_pow,mul_pow,sq]
    field_simp
    ring
  rw [unshrink,gap,Real.sqrt_sq (div_nonneg hR.le pos.le),shrink,smul_smul,smul_smul]
  have one : (R / Real.sqrt (1 + ‖x‖^2))⁻¹ * R * (Real.sqrt (1 + ‖x‖^2))⁻¹ = 1 := by
    field_simp
  rw [one,one_smul]

theorem shrink_injective {R : ℝ} (hR : 0 < R) : Injective (shrink R : Ambient d → Ambient d) :=
  fun x y h => by rw [←unshrink_shrink hR x,h,unshrink_shrink hR]

theorem contDiffAt_unshrink {R : ℝ} {w : Ambient d} (hw : ‖w‖ < R) :
    ContDiffAt ℝ ∞ (unshrink R : Ambient d → Ambient d) w := by
  have gap : 0 < R^2 - ‖w‖^2 := by nlinarith [norm_nonneg w]
  have n : ContDiffAt ℝ ∞ (fun y : Ambient d => R^2 - ‖y‖^2) w :=
    contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
  exact ((n.sqrt gap.ne').inv (Real.sqrt_pos.mpr gap).ne').smul contDiffAt_id

/-- The differential of the model is injective. -/
theorem fderiv_shrink_injective {R : ℝ} (hR : 0 < R) (x : Ambient d) :
    Injective (fderiv ℝ (shrink R : Ambient d → Ambient d) x) := by
  have dF := ((contDiff_shrink (d:=d) R).contDiffAt (x:=x)).differentiableAt (by simp)
  have dR := (contDiffAt_unshrink (norm_shrink_lt hR x)).differentiableAt (by simp)
  have comp := dR.hasFDerivAt.comp x dF.hasFDerivAt
  have idd : HasFDerivAt (unshrink R ∘ shrink R) (ContinuousLinearMap.id ℝ (Ambient d)) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall fun y => unshrink_shrink hR y)
  have eq := comp.unique idd
  have val (a : Ambient d) :
      fderiv ℝ (unshrink R) (shrink R x) (fderiv ℝ (shrink R) x a) = a := by
    have := DFunLike.congr_fun eq a
    simpa using this
  intro a b h
  rw [←val a,h,val b]

/-- The closed ball of radius `b` is mapped onto the closed ball of radius
`shrinkRadius R b`. -/
theorem shrink_image_closedBall {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 ≤ b) :
    (shrink R : Ambient d → Ambient d) '' closedBall 0 b = closedBall 0 (shrinkRadius R b) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall_zero_iff,norm_shrink_eq hR,
      shrinkRadius_le_iff hR (norm_nonneg x) hb]
    exact mem_closedBall_zero_iff.mp hx
  · intro w hw
    have small : ‖w‖ < R := (mem_closedBall_zero_iff.mp hw).trans_lt (shrinkRadius_lt hR hb)
    refine ⟨unshrink R w,?_,shrink_unshrink hR small⟩
    have le := mem_closedBall_zero_iff.mp hw
    rw [←shrink_unshrink hR small,norm_shrink_eq hR,
      shrinkRadius_le_iff hR (norm_nonneg _) hb] at le
    exact mem_closedBall_zero_iff.mpr le

theorem norm_shrink_le_iff {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 ≤ b) (x : Ambient d) :
    ‖shrink R x‖ ≤ shrinkRadius R b ↔ ‖x‖ ≤ b := by
  rw [norm_shrink_eq hR,shrinkRadius_le_iff hR (norm_nonneg x) hb]

theorem norm_shrink_lt_iff {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 ≤ b) (x : Ambient d) :
    ‖shrink R x‖ < shrinkRadius R b ↔ ‖x‖ < b := by
  rw [←not_le,←not_le,norm_shrink_eq hR,shrinkRadius_le_iff hR hb (norm_nonneg x)]

/-! ### The matcher -/

variable [NeZero d]

/-- The marked matcher of the moved second hole. An ambient diffeomorphism
maps the closed ball of radius `R` onto itself and reads the whole moved
neighborhood of the second hole, point by point, in the radial model. On the
outer sphere and beyond it is one linear isometry. -/
theorem exists_marked_hole_matcher (φ : SphereMark d) {c₂ : Ambient d} {r R : ℝ} (hr : 0 < r)
    (off : r < ‖c₂‖) (inside : ‖c₂‖ + r < R) :
    ∃ (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) (A : Ambient d ≃ₘ[ℝ] Ambient d),
      (∀ x, R ≤ ‖x‖ → A x = O x) ∧
      A '' closedBall (0 : Ambient d) R = closedBall (0 : Ambient d) R ∧
      ∀ x ∈ closedBall (0 : Ambient d) r, A (capShift 0 φ.symm (c₂ + x)) = shrink R x := by
  have hR : 0 < R := by linarith [norm_nonneg c₂]
  let u : OpenPartialHomeomorph (Ambient d) (Ambient d) := OpenPartialHomeomorph.univBall 0 R
  have srcu : u.source = univ := OpenPartialHomeomorph.univBall_source 0 R
  have tgtu : u.target = ball 0 R := OpenPartialHomeomorph.univBall_target 0 hR
  have su : ContDiffOn ℝ ∞ u u.source := OpenPartialHomeomorph.contDiff_univBall.contDiffOn
  have siu : ContDiffOn ℝ ∞ u.symm u.target :=
    tgtu ▸ OpenPartialHomeomorph.contDiffOn_univBall_symm
  have uval (x : Ambient d) : u x = shrink R x := univBall_eq_shrink hR x
  -- The moved neighborhood of the second hole.
  let G : Ambient d ≃ₜ Ambient d := (Homeomorph.addLeft c₂).trans (capShiftHomeomorph 0 φ.symm)
  have Gval (x : Ambient d) : G x = capShift 0 φ.symm (c₂ + x) := rfl
  have Gsymm (w : Ambient d) : G.symm w = -c₂ + capShift 0 φ w := rfl
  have normG (x : Ambient d) : ‖G x‖ = ‖c₂ + x‖ := by
    have := dist_capShift (c:=(0 : Ambient d)) (φ:=φ.symm) (c₂ + x)
    rwa [dist_zero_right,dist_zero_right] at this
  have nonzero {x : Ambient d} (hx : x ∈ ball (0 : Ambient d) ‖c₂‖) : c₂ + x ≠ 0 := by
    intro h
    have : x = -c₂ := eq_neg_of_add_eq_zero_right h
    rw [mem_ball_zero_iff,this,norm_neg] at hx
    exact lt_irrefl _ hx
  let e : OpenPartialHomeomorph (Ambient d) (Ambient d) :=
    (G.toOpenPartialHomeomorph.trans u.symm).restr (ball 0 ‖c₂‖)
  have eval (x : Ambient d) : e x = u.symm (G x) := rfl
  have esymm (y : Ambient d) : e.symm y = G.symm (u y) := rfl
  have esrc {x : Ambient d} (hx : x ∈ e.source) : G x ∈ ball (0 : Ambient d) R ∧
      x ∈ ball (0 : Ambient d) ‖c₂‖ := by
    have h : x ∈ (G.toOpenPartialHomeomorph.trans u.symm).source ∩ interior (ball 0 ‖c₂‖) := hx
    rw [isOpen_ball.interior_eq] at h
    exact ⟨tgtu ▸ h.1.2,h.2⟩
  have insideE : closedBall (0 : Ambient d) r ⊆ e.source := by
    intro x hx
    have nx := mem_closedBall_zero_iff.mp hx
    have inner : x ∈ (G.toOpenPartialHomeomorph.trans u.symm).source := by
      refine ⟨mem_univ _,?_⟩
      change G x ∈ u.symm.source
      rw [OpenPartialHomeomorph.symm_source,tgtu,mem_ball_zero_iff,normG]
      exact (norm_add_le c₂ x).trans_lt (by linarith)
    have ball' : x ∈ interior (ball (0 : Ambient d) ‖c₂‖) := by
      rw [isOpen_ball.interior_eq,mem_ball_zero_iff]
      linarith
    exact ⟨inner,ball'⟩
  have se : ContDiffOn ℝ ∞ e e.source := by
    intro x hx
    obtain ⟨inB,inS⟩ := esrc hx
    have sG : ContDiffAt ℝ ∞ G x :=
      ContDiffAt.comp (g:=capShift 0 φ.symm) (f:=fun y : Ambient d => c₂ + y) x
        (contDiffAt_capShift (nonzero inS)) (contDiffAt_const.add contDiffAt_id)
    have sU : ContDiffAt ℝ ∞ u.symm (G x) :=
      (siu (G x) (tgtu ▸ inB)).contDiffAt (tgtu ▸ isOpen_ball.mem_nhds inB)
    exact (ContDiffAt.comp (g:=u.symm) (f:=G) x sU sG).contDiffWithinAt
  have si : ContDiffOn ℝ ∞ e.symm e.target := by
    intro y hy
    have src := e.map_target hy
    obtain ⟨inB,inS⟩ := esrc src
    have back : u y = G (e.symm y) := by
      have right : u.symm (G (e.symm y)) = y := e.right_inv hy
      have app := congrArg u right
      rw [u.right_inv (tgtu ▸ inB)] at app
      exact app.symm
    have ne : u y ≠ 0 := by
      rw [back,Gval]
      exact capShift_ne (nonzero inS)
    have sU : ContDiffAt ℝ ∞ u y := (su y (srcu ▸ mem_univ y)).contDiffAt
      (srcu ▸ univ_mem)
    have sG : ContDiffAt ℝ ∞ G.symm (u y) :=
      contDiffAt_const.add (contDiffAt_capShift (φ:=φ) ne)
    exact (ContDiffAt.comp (g:=G.symm) (f:=u) y sG sU).contDiffWithinAt
  obtain ⟨O,K,H,hK,-,-,fixH,endH⟩ :=
    place_parametrized_chart_disk e se si hr (q:=1) one_pos insideE
  have fix : ∀ x, x ∉ K → H 1 x = x := fun x hx => fixH 1 ⟨zero_le_one,le_rfl⟩ hx
  have uk : K ⊆ u.source := srcu ▸ subset_univ K
  let A₀ := SmoothChartSupportedMotion.ambientDiffeomorph u (H 1) hK uk fix su siu
  have outside (x : Ambient d) (hx : x ∉ ball (0 : Ambient d) R) : A₀ x = x := by
    apply SmoothChartSupportedMotion.ambientDiffeomorph_fixed
    rintro ⟨y,hy,rfl⟩
    exact hx (tgtu ▸ u.map_source (uk hy))
  have ballA₀ : A₀ '' closedBall (0 : Ambient d) R = closedBall (0 : Ambient d) R :=
    SmoothDiffeomorphMovingHoledBallImages.image_closedBall (fun _ : ℝ => A₀) 0 0 R outside
  let Q : Ambient d ≃ₘ[ℝ] Ambient d := O.symm.toContinuousLinearEquiv.toDiffeomorph
  have Qval (x : Ambient d) : Q x = O.symm x := rfl
  refine ⟨O.symm,A₀.trans Q,?_,?_,?_⟩
  · intro x hx
    change Q (A₀ x) = O.symm x
    rw [outside x (fun h => absurd (mem_ball_zero_iff.mp h) (not_lt.mpr hx))]
    rfl
  · have step : (A₀.trans Q) '' closedBall (0 : Ambient d) R =
        Q '' (A₀ '' closedBall (0 : Ambient d) R) := by
      rw [image_image]
      rfl
    rw [step,ballA₀]
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [mem_closedBall_zero_iff,Qval,LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.mp hx
    · intro x hx
      refine ⟨O x,?_,?_⟩
      · rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]
        exact mem_closedBall_zero_iff.mp hx
      · rw [Qval,LinearIsometryEquiv.symm_apply_apply]
  · intro x hx
    obtain ⟨inB,-⟩ := esrc (insideE hx)
    have read : G x = u (e x) := by
      rw [eval,u.right_inv (tgtu ▸ inB)]
    change Q (A₀ (G x)) = shrink R x
    rw [read,SmoothChartSupportedMotion.ambientDiffeomorph_apply u (H 1) hK uk fix su siu
      (srcu ▸ mem_univ (e x)),endH x hx,one_smul,uval,Qval,shrink_isometry,
      LinearIsometryEquiv.symm_apply_apply]

end ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.exists_marked_hole_matcher,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.shrink_image_closedBall,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.AbstractCap.fderiv_shrink_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
