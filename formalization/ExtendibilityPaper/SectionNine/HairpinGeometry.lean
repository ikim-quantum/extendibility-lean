import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # An explicit smooth family of Euclidean hairpin cores

The cores have parallel straight arms, a fixed bend up to translation and dilation,
and uniform clearance between the two arms. The parameter need not be arc length.
-/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open Real Set Filter
open scoped Topology ContDiff

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d + 2))

def plane (d : ℕ) (x y : ℝ) : Ambient d :=
  x • EuclideanSpace.single 0 (1 : ℝ) + y • EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem plane_zero (d : ℕ) (x y : ℝ) : plane d x y 0 = x := by
  simp [plane]

@[simp] theorem plane_one (d : ℕ) (x y : ℝ) : plane d x y 1 = y := by
  simp [plane]

def height (v : ℝ) : ℝ :=
  v + (1 - v) * smoothTransition (2*v-1) + (-1-v) * smoothTransition (-2*v-1)

@[fun_prop] theorem height_smooth : ContDiff ℝ ∞ height := by unfold height; fun_prop

@[simp] theorem height_neg (v : ℝ) : height (-v) = -height v := by
  simp only [height, mul_neg, neg_mul, neg_neg, sub_neg_eq_add]
  ring

theorem height_upper {v : ℝ} (hv : 1 ≤ v) : height v = 1 := by
  rw [height, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem height_lower {v : ℝ} (hv : v ≤ -1) : height v = -1 := by
  have h := height_upper (v := -v) (by linarith)
  rw [height_neg] at h
  linarith

theorem height_center {v : ℝ} (hv : |v| ≤ 1/2) : height v = v := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  rw [height, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem height_pos {v : ℝ} (hv : 0 < v) : 0 < height v := by
  by_cases h : 1 ≤ v
  · rw [height_upper h]; norm_num
  rw [height, smoothTransition.zero_of_nonpos (x := -2*v-1) (by linarith)]
  have := smoothTransition.nonneg (2*v-1)
  nlinarith [mul_nonneg (show 0 ≤ 1-v by linarith) this]

theorem height_eq_zero_iff {v : ℝ} : height v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy v 0 with hv | hv | hv
    · have := height_pos (v := -v) (by linarith)
      rw [height_neg, h] at this
      linarith
    · exact hv
    · linarith [height_pos hv]
  · rintro rfl
    exact height_center (by norm_num)

def core (d : ℕ) (length scale v : ℝ) : Ambient d :=
  plane d (length + scale * (2-v^2)) (scale * height v)

theorem core_smooth (d : ℕ) (length scale : ℝ) :
    ContDiff ℝ ∞ (core d length scale) := by
  unfold core plane
  fun_prop (disch := exact height_smooth)

theorem core_injective (d : ℕ) (length : ℝ) {r : ℝ} (hr : 0 < r) :
    Function.Injective (core d length r) := by
  intro v u h
  have hx := congrArg (fun z : Ambient d => z 0) h
  have hy := congrArg (fun z : Ambient d => z 1) h
  simp [core, hr.ne'] at hx hy
  have hs : v^2 = u^2 := by nlinarith
  have he : (v-u)*(v+u) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with hp | hp
  · linarith
  have hv : v = -u := by linarith
  rw [hv, height_neg] at hy
  have hu : height u = 0 := by nlinarith
  rw [height_eq_zero_iff.mp hu] at hv ⊢
  simpa using hv

/-- The entire bent part lies beyond the end of the length-`length` straights. -/
theorem bend_clearance (d : ℕ) (length : ℝ) {r v : ℝ} (hr : 0 ≤ r) (hv : |v| ≤ 1) :
    length + r ≤ core d length r v 0 := by
  simp [core]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  nlinarith [mul_nonneg hr (mul_nonneg (show 0 ≤ 1-v by linarith) (by linarith : 0 ≤ 1+v))]

theorem coordinate_clearance (d : ℕ) (a b : Ambient d) (i : Fin (d+2)) :
    |a i - b i| ≤ dist a b := by
  simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (a-b) i

theorem bend_ball_clearance (d : ℕ) (length : ℝ) {r v w : ℝ} (hr : 0 ≤ r)
    (hv : |v| ≤ 1) {z : Ambient d} (hz : dist z (core d length r v) ≤ w) :
    length+r-w ≤ z 0 := by
  have hc := (abs_le.mp ((coordinate_clearance d z (core d length r v) 0).trans hz)).1
  linarith [bend_clearance d length hr hv]

theorem arm_ball_clearance (d : ℕ) {r x y w : ℝ} {a b : Ambient d}
    (ha : dist a (plane d x r) ≤ w) (hb : dist b (plane d y (-r)) ≤ w) :
    2*(r-w) ≤ dist a b := by
  have h₁ := (abs_le.mp ((coordinate_clearance d a (plane d x r) 1).trans ha)).1
  have h₂ := (abs_le.mp ((coordinate_clearance d b (plane d y (-r)) 1).trans hb)).2
  have h₃ := (abs_le.mp (coordinate_clearance d a b 1)).2
  simp only [plane_one] at h₁ h₂
  linarith

/-- Exact endpoints on the two parallel arms, at every specified axial coordinate. -/
theorem both_arms (d : ℕ) (length : ℝ) {r x : ℝ} (hr : 0 < r) (hx : x ≤ length+r) :
    ∃ v : ℝ, 1 ≤ v ∧ core d length r v = plane d x r ∧
      core d length r (-v) = plane d x (-r) := by
  let v := Real.sqrt (2 + (length-x)/r)
  have hs : 1 ≤ 2+(length-x)/r := by
    have := (le_div_iff₀ hr).mpr (by linarith : (-1)*r ≤ length-x)
    linarith
  have hsq : v^2 = 2+(length-x)/r := Real.sq_sqrt (by linarith)
  have hv : 1 ≤ v := by nlinarith [Real.sqrt_nonneg (2+(length-x)/r)]
  have hax : length+r*(2-v^2) = x := by rw [hsq]; field_simp; ring
  refine ⟨v,hv,?_,?_⟩
  · simp [core,hax,height_upper hv]
  · simp [core,hax,height_neg,height_upper hv]

/-- Translating the bend changes the arm length; dilation scales all coordinates. -/
theorem core_rescale (d : ℕ) (length r v : ℝ) :
    core d length r v = plane d length 0 + r • core d 0 1 v := by
  simp [core, plane, smul_add, add_smul, smul_smul, add_assoc]

/-- Straight interpolation of axial lengths gives a smooth deformation of cores. -/
theorem core_deformation_smooth (d : ℕ) (a b r : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => core d ((1-p.1)*a + p.1*b) r p.2) := by
  unfold core plane
  fun_prop (disch := exact height_smooth)

theorem height_mono_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : height a ≤ height b := by
  have hb : 0 ≤ b := ha.trans hab
  by_cases h : 1 ≤ a
  · rw [height_upper h, height_upper (h.trans hab)]
  have ha' : 0 ≤ 1-a := by linarith
  have haT := smoothTransition.le_one (2*a-1)
  have hbT := smoothTransition.le_one (2*b-1)
  have ht := smoothTransition.monotone (show 2*a-1 ≤ 2*b-1 by linarith)
  by_cases h' : 1 ≤ b
  · rw [height_upper h', height, smoothTransition.zero_of_nonpos (x := -2*a-1) (by linarith)]
    nlinarith [mul_nonneg ha' (sub_nonneg.mpr haT)]
  rw [height, height, smoothTransition.zero_of_nonpos (x := -2*a-1) (by linarith),
    smoothTransition.zero_of_nonpos (x := -2*b-1) (by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ 1-b by linarith) (sub_nonneg.mpr ht),
    mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr haT)]

theorem core_regular (d : ℕ) (length : ℝ) {r : ℝ} (hr : 0 < r) (v : ℝ) :
    deriv (core d length r) v ≠ 0 := by
  have hh := (height_smooth.differentiable (by norm_num)).differentiableAt (x := v) |>.hasDerivAt
  have hx : HasDerivAt (fun u : ℝ => length + r*(2-u^2)) (-2*r*v) v := by
    convert (((hasDerivAt_id v).pow 2).const_sub 2 |>.const_mul r |>.const_add length) using 1 <;> simp [id, Pi.pow_apply]
    ring
  have hd : HasDerivAt (core d length r) (plane d (-2*r*v) (r*deriv height v)) v :=
    (hx.smul_const _).add ((hh.const_mul r).smul_const _)
  rw [hd.deriv]
  intro h
  have hz := congrArg (fun z : Ambient d => z 0) h
  simp [hr.ne'] at hz
  subst v
  have hc : height =ᶠ[𝓝 (0:ℝ)] id := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/2)] with u hu
    apply height_center
    simpa [Real.dist_eq, le_of_lt] using (le_of_lt (Metric.mem_ball.mp hu))
  have he : deriv height 0 = 1 := (hasDerivAt_id (0:ℝ)).congr_of_eventuallyEq hc |>.deriv
  have hy := congrArg (fun z : Ambient d => z 1) h
  simp [he, hr.ne'] at hy

/-- Finite sections of the core are smoothly parametrized embedded arcs. -/
theorem core_arc_embedding (d : ℕ) (length : ℝ) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    Topology.IsClosedEmbedding (fun v : Icc a b => core d length r v) :=
  ((core_smooth d length r).continuous.comp continuous_subtype_val).isClosedEmbedding
    ((core_injective d length hr).comp Subtype.val_injective)

private theorem height_order {v s u t : ℝ}
    (hu : -1 < u) (ht : -1 < t)
    (hx : 2-v^2+u = 2-s^2+t) (hy : (1+u)*height v = (1+t)*height s) :
    v = s := by
  have hpos : ∀ {v s u t : ℝ}, 0 ≤ s → s < v → -1 < t →
      2-v^2+u = 2-s^2+t → (1+u)*height v ≠ (1+t)*height s := by
    intro v s u t hs hvs ht hx
    have hut : t < u := by nlinarith [mul_pos (sub_pos.mpr hvs) (by linarith : 0<v+s)]
    have hv := height_pos (hs.trans_lt hvs)
    have hm := height_mono_pos hs hvs.le
    nlinarith [mul_pos (sub_pos.mpr hut) hv, mul_nonneg (by linarith : 0 ≤ 1+t) (sub_nonneg.mpr hm)]
  have hcase : ∀ {v s u t : ℝ}, s < v → -1 < u → -1 < t →
      2-v^2+u = 2-s^2+t → (1+u)*height v ≠ (1+t)*height s := by
    intro v s u t hvs hu ht hx h
    by_cases hs : 0 ≤ s
    · exact hpos hs hvs ht hx h
    by_cases hv : v ≤ 0
    · apply hpos (v := -s) (s := -v) (u := t) (t := u) (by linarith) (by linarith) hu
        (by nlinarith)
      rw [height_neg,height_neg]
      linarith
    have hn := height_pos (v := -s) (by linarith)
    rw [height_neg] at hn
    have hp := height_pos (v := v) (by linarith)
    nlinarith [mul_pos (by linarith : 0 < 1+u) hp, mul_pos (by linarith : 0 < 1+t) hn]
  rcases lt_trichotomy v s with h | h | h
  · exact False.elim (hcase h ht hu hx.symm hy.symm)
  · exact h
  · exact False.elim (hcase h hu ht hx hy)

/-- The transverse disk is parametrized by the last d+1 coordinates. Its radius is
a fraction of the physical scale `r`. -/
def Disk (d : ℕ) (w : ℝ) := {z : Ambient d // z 0 = 0 ∧ ‖z‖ ≤ w}

def tube (d : ℕ) (length r v : ℝ) (z : Ambient d) : Ambient d :=
  plane d (length+r*(2-v^2+z 1)) (r*((1+z 1)*height v)) +
    r • (z-plane d 0 (z 1))

theorem tube_injective (d : ℕ) (length : ℝ) {r w : ℝ} (hr : 0 < r) (hw : w < 1) :
    Function.Injective (fun p : ℝ × Disk d w => tube d length r p.1 p.2.val) := by
  rintro ⟨v,n⟩ ⟨s,m⟩ h
  obtain ⟨n,hn,hnw⟩ := n
  obtain ⟨m,hm,hmw⟩ := m
  change tube d length r v n = tube d length r s m at h
  have hx := congrArg (fun z : Ambient d => z 0) h
  have hy := congrArg (fun z : Ambient d => z 1) h
  simp [tube, hn, hm, hr.ne'] at hx hy
  have lower : ∀ a : Ambient d, ‖a‖ ≤ w → -1 < a 1 := by
    intro a ha
    have hb := PiLp.norm_apply_le a 1
    rw [Real.norm_eq_abs] at hb
    linarith [(abs_le.mp (hb.trans ha)).1]
  obtain rfl := height_order (lower n hnw) (lower m hmw) hx hy
  have he : n 1 = m 1 := by linarith
  unfold tube at h
  rw [he] at h
  have hsame := (smul_right_injective _ hr.ne') (add_left_cancel h)
  have hnm : n = m := sub_left_inj.mp hsame
  subst m
  rfl

theorem tube_center (d : ℕ) (length r v : ℝ) : tube d length r v 0 = core d length r v := by
  simp [tube,core,plane]

end ExtendibilityPaper.SectionNine.Hairpin
