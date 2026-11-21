import ExtendibilityPaper.SectionNine.HairpinSeedGeometryFingerRadius
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A fixed meridional model for the inner wall before axial length is
inserted. Its finite displacement makes the bending wall affine in squared
transverse radius. A second fixed smooth rescaling converts the selected
band into an exact cylinder. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Real
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin
variable {s x : ℝ}

private def clip (s : ℝ) := (1-smoothTransition (s-1))*s
private theorem clip_lt (s : ℝ) : clip s< 4 := by
  unfold clip
  rcases le_or_gt s 0 with h|h
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (smoothTransition.le_one (s-1))) h]
  · rcases le_or_gt 2 s with h'|h'
    · rw [smoothTransition.one_of_one_le (by linarith)]; ring_nf; norm_num
    · nlinarith [mul_nonneg (smoothTransition.nonneg (s-1)) h.le]

/-- Near the active disk this is the axial coordinate on the left hemisphere
of the inner sphere of radius 4 centered at axial coordinate 6. -/
def wall (s : ℝ) := 6-√(16-clip s)
theorem wall_eq (hs : s≤1) : wall s=6-√(16-s) := by
  simp [wall,clip,smoothTransition.zero_of_nonpos (by linarith : s-1≤0)]
theorem wall_bounds (hs : 0≤s) (hu : s≤1) : 2≤wall s ∧ wall s≤3 := by
  rw [wall_eq hu]
  have h := Real.sq_sqrt (show 0≤16-s by linarith)
  constructor <;> nlinarith [Real.sqrt_nonneg (16-s)]

private def enter (s : ℝ) := smoothTransition (16*(s-1/4))
private def leave (s : ℝ) := smoothTransition (16*(s-11/16))
def push (s : ℝ) := (1-leave s)*((1-enter s)*10 + enter s*(16-16*s-wall s))

theorem smooth_push : ContDiff ℝ ∞ push := by
  have hc : ContDiff ℝ ∞ clip := by unfold clip; fun_prop
  have hwall : ContDiff ℝ ∞ wall := contDiff_const.sub ((contDiff_const.sub hc).sqrt
    (fun s => ne_of_gt (by linarith [clip_lt s])))
  unfold push enter leave; fun_prop

theorem push_core (hs : s≤1/4) : push s=10 := by
  unfold push enter leave
  rw [smoothTransition.zero_of_nonpos (by linarith : 16*(s-1/4)≤0),
    smoothTransition.zero_of_nonpos (by linarith : 16*(s-11/16)≤0)]
  ring
theorem push_outside (hs : 3/4≤s) : push s=0 := by
  simp [push,leave,smoothTransition.one_of_one_le (by linarith : 1≤16*(s-11/16))]
private theorem push_mid {s : ℝ} (hl : 5/16≤s) (hr : s≤11/16) :
    push s=16-16*s-wall s := by
  unfold push enter leave
  rw [smoothTransition.one_of_one_le (by linarith : 1≤16*(s-1/4)),
    smoothTransition.zero_of_nonpos (by linarith : 16*(s-11/16)≤0)]
  ring

theorem push_nonneg (hs : 0≤s) : 0≤push s := by
  rcases le_or_gt (3/4) s with h|h
  · rw [push_outside h]
  have hw := wall_bounds hs (by linarith : s≤1)
  exact mul_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))
    (add_nonneg (mul_nonneg (sub_nonneg.mpr (smoothTransition.le_one _)) (by norm_num))
      (mul_nonneg (smoothTransition.nonneg _) (by linarith [hw.2])))

/-- Within the chosen finite window, the pushed spherical wall has the
exact affine meridional profile. The transition pieces cannot enter it. -/
theorem wall_band (hs : 0≤s) (hu : s≤1) (hb : |wall s + push s - 8| < 1) :
    wall s + push s - 8 = 8-16*s := by
  have hw := wall_bounds hs hu
  have hE0 : 0≤enter s := smoothTransition.nonneg _
  have hE1 : enter s≤1 := smoothTransition.le_one _
  have hV0 : 0≤leave s := smoothTransition.nonneg _
  have hV1 : leave s≤1 := smoothTransition.le_one _
  obtain ⟨hl,hr⟩ := abs_lt.mp hb
  have hlow : 5/16≤s := by
    by_contra! h
    have hzero : leave s=0 := smoothTransition.zero_of_nonpos (by linarith)
    unfold push at hr
    rw [hzero] at hr
    nlinarith [mul_nonneg hE0 (show 0≤11-16*s-wall s by linarith [hw.2]),
      mul_nonneg (sub_nonneg.mpr hE1) (show 0≤wall s-2 by linarith [hw.1])]
  have hupp : s≤11/16 := by
    by_contra! h
    have hone : enter s=1 := smoothTransition.one_of_one_le (by linarith)
    unfold push at hl
    rw [hone] at hl
    nlinarith [mul_nonneg (sub_nonneg.mpr hV1) (show 0≤16*s-11 by linarith),
      mul_nonneg hV0 (show 0≤5-wall s by linarith [hw.2])]
  rw [push_mid hlow hupp]; ring

private def axialClip (x : ℝ) := (1-smoothTransition (x-1))*smoothTransition (x+2)*x
private theorem axialClip_lt (x : ℝ) : axialClip x<3 := by
  unfold axialClip
  have h0 := smoothTransition.nonneg (x+2)
  have h1 := smoothTransition.le_one (x+2)
  have hv := sub_nonneg.mpr (smoothTransition.le_one (x-1))
  have hv1 := smoothTransition.nonneg (x-1)
  rcases le_or_gt x 0 with h|h
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv h0) h]
  · rcases le_or_gt 2 x with ht|ht
    · simp [smoothTransition.one_of_one_le (by linarith : 1≤x-1)]
    · have hmul := mul_le_mul_of_nonneg_right (by linarith : 1-smoothTransition (x-1)≤1) h0
      nlinarith [mul_le_mul_of_nonneg_right (hmul.trans (by simpa using h1)) h.le]

def radialScale (x : ℝ) := (√(1-axialClip x/8))⁻¹
theorem radialScale_pos (x : ℝ) : 0<radialScale x := by
  apply inv_pos.mpr; apply sqrt_pos.mpr; linarith [axialClip_lt x]
theorem smooth_radialScale : ContDiff ℝ ∞ radialScale := by
  have hc : ContDiff ℝ ∞ axialClip := by unfold axialClip; fun_prop
  have hp (x : ℝ) : 0<1-axialClip x/8 := by linarith [axialClip_lt x]
  have hq : ContDiff ℝ ∞ (fun x => 1-axialClip x/8) := contDiff_const.sub (hc.div_const 8)
  exact (hq.sqrt (fun x => (hp x).ne')).inv (fun x => (sqrt_pos.mpr (hp x)).ne')

/-- The bounded radial correction keeps a fixed positive transverse width
available for the marked tube inside the annulus. -/
theorem radialScale_lower (x : ℝ) : (1/2:ℝ)≤radialScale x := by
  have ha : -2≤axialClip x := by
    unfold axialClip
    have h₀ := smoothTransition.nonneg (x+2)
    have h₁ := smoothTransition.le_one (x+2)
    have ht := sub_nonneg.mpr (smoothTransition.le_one (x-1))
    by_cases h : x≤ -2
    · simp [smoothTransition.zero_of_nonpos (by linarith : x+2≤0)]
    by_cases h' : 0≤x
    · linarith [mul_nonneg (mul_nonneg ht h₀) h']
    have hh := mul_le_mul_of_nonneg_right (by linarith [smoothTransition.nonneg (x-1)] : 1-smoothTransition (x-1)≤1) h₀
    nlinarith [mul_le_mul_of_nonpos_right (hh.trans (by simpa using h₁)) (le_of_not_ge h')]
  have hp : 0<1-axialClip x/8 := by linarith [axialClip_lt x]
  rw [radialScale,inv_eq_one_div,le_div_iff₀ (sqrt_pos.mpr hp)]
  nlinarith [Real.sq_sqrt hp.le,sqrt_nonneg (1-axialClip x/8)]

/-- After the fixed reparametrization, the squared radial section is exactly
one half throughout the entire unit axial band. -/
theorem cylindrical_wall (hs : 0≤s) (hu : s≤1) (hx : x=wall s+push s-8) (hb : |x|<1) :
    radialScale x^2*s=1/2 := by
  have hh := wall_band hs hu (hx ▸ hb)
  have hc : axialClip x=x := by
    simp [axialClip,smoothTransition.zero_of_nonpos (by linarith [(abs_lt.mp hb).2] : x-1≤0),
      smoothTransition.one_of_one_le (by linarith [(abs_lt.mp hb).1] : 1≤x+2)]
  have hp : 0<1-x/8 := by linarith [(abs_lt.mp hb).2]
  rw [radialScale,hc,inv_pow,Real.sq_sqrt hp.le]
  rw [inv_mul_eq_div,div_eq_iff hp.ne']
  linarith

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.smooth_push,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.cylindrical_wall] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
