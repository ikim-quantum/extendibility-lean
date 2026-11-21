import ExtendibilityPaper.SectionNine.ReverseArmTubeCoordinateModel

/-! # A width profile with the full cylinder in the middle

In the tube coordinate the unit sphere is the wall `‖y‖² g(h)² = 1 - h²`.
With `r² = (1+θ)/(1-θ)`, `θ = c + η`, the wall is the cylinder `‖y‖ = r`
exactly where `g(h)² = (1 - h²)(1-θ)/(1+θ)`. The profile below has this
width for `|h| ≤ c/4`, the polar widths `1 ± h` for `|h| ≥ c/2`, and a
convex combination of the two in between. Since `1 - |h|` is at least the
cylinder width for `|h| ≤ θ`, the wall stays inside the cylinder. So in
this profile the image of the tube is the full cylinder over the middle
heights, and it leaves the cylinder wall only toward the two rims. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReverseArmTube
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.ReverseArmSourceCut

/-- The width for which the unit sphere is the cylinder of stereographic
radius `r`, `r² = (1+θ)/(1-θ)`. -/
def cylinderWidth (θ h : ℝ) : ℝ := Real.sqrt ((1 - h ^ 2) * (1 - θ) / (1 + θ))

/-- The switch from the cylinder width to the polar width. -/
def widthSwitch (c h : ℝ) : ℝ :=
  Real.smoothTransition ((h ^ 2 - (c / 4) ^ 2) / ((c / 2) ^ 2 - (c / 4) ^ 2))

/-- The width with the full cylinder in the middle. -/
def cylinderG (c θ h : ℝ) : ℝ :=
  cylinderWidth θ h + widthSwitch c h * (1 - smoothAbs (c / 4) h - cylinderWidth θ h)

theorem cylinderWidth_arg_pos {θ h : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8) (hh : |h| < 1) :
    0 < (1 - h ^ 2) * (1 - θ) / (1 + θ) := by
  have h2 : h ^ 2 < 1 := by
    have := abs_lt.mp hh
    nlinarith
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem cylinderWidth_sq {θ h : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8) (hh : |h| < 1) :
    cylinderWidth θ h ^ 2 = (1 - h ^ 2) * (1 - θ) / (1 + θ) :=
  Real.sq_sqrt (cylinderWidth_arg_pos hθ0 hθ hh).le

theorem widthSwitch_of_small {c h : ℝ} (hh : |h| ≤ c / 4) : widthSwitch c h = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg
  · have : h ^ 2 ≤ (c / 4) ^ 2 := by
      rw [← sq_abs h]
      exact pow_le_pow_left₀ (abs_nonneg h) hh 2
    linarith
  · nlinarith

theorem widthSwitch_of_large {c h : ℝ} (hc : 0 < c) (hh : c / 2 ≤ |h|) : widthSwitch c h = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have pos : 0 < (c / 2) ^ 2 - (c / 4) ^ 2 := by nlinarith
  rw [le_div_iff₀ pos]
  have : (c / 2) ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs h]
    exact pow_le_pow_left₀ (by positivity) hh 2
  linarith

/-- In the middle the width is the cylinder width. -/
theorem cylinderG_middle {c θ h : ℝ} (hh : |h| ≤ c / 4) :
    cylinderG c θ h = cylinderWidth θ h := by
  unfold cylinderG
  rw [widthSwitch_of_small hh]
  ring

theorem cylinderG_outer {c θ h : ℝ} (hc : 0 < c) (hh : c / 2 ≤ |h|) : cylinderG c θ h = 1 - |h| := by
  unfold cylinderG
  rw [widthSwitch_of_large hc hh, smoothAbs_eq_abs (by positivity) (by linarith)]
  ring

/-- The polar width is at least the cylinder width between the heights of
the rims. -/
theorem cylinderWidth_le_polar {θ h : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8) (hh : |h| ≤ θ) :
    cylinderWidth θ h ≤ 1 - |h| := by
  have h1 : 0 ≤ 1 - |h| := by linarith
  have abs0 := abs_nonneg h
  apply Real.sqrt_le_iff.mpr
  refine ⟨h1,?_⟩
  rw [div_le_iff₀ (by linarith), ← sq_abs h]
  have key : (1 + |h|) * (1 - θ) ≤ (1 - |h|) * (1 + θ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key h1]

/-- The width is at least the cylinder width between the heights of the
rims. -/
theorem cylinderWidth_le_cylinderG {c θ h : ℝ} (hc : 0 < c) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8)
    (hh : |h| ≤ θ) : cylinderWidth θ h ≤ cylinderG c θ h := by
  unfold cylinderG
  have s0 := Real.smoothTransition.nonneg ((h ^ 2 - (c / 4) ^ 2) / ((c / 2) ^ 2 - (c / 4) ^ 2))
  by_cases small : |h| ≤ c / 4
  · rw [widthSwitch_of_small small]
    linarith
  · have big : c / 4 ≤ |h| := (not_le.mp small).le
    rw [smoothAbs_eq_abs (by positivity) big]
    have := cylinderWidth_le_polar hθ0 hθ hh
    have := mul_nonneg s0 (show 0 ≤ 1 - |h| - cylinderWidth θ h by linarith)
    change cylinderWidth θ h ≤ cylinderWidth θ h + widthSwitch c h * (1 - |h| - cylinderWidth θ h)
    unfold widthSwitch
    linarith

/-- The profile with the full cylinder in the middle. Its step is the step
of the simple profile. -/
def cylinderProfile {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8) : TubeProfile c η where
  κ := c / 2
  κ_pos := by positivity
  κ_lt := by linarith
  g := cylinderG c (c + η)
  ψ := (simpleProfile hc hη hθ).ψ
  smooth_g := fun h hh => by
    have arg := cylinderWidth_arg_pos (θ := c + η) (by linarith) hθ (lt_trans hh (by norm_num))
    have poly : ContDiffAt ℝ ∞ (fun h : ℝ => (1 - h ^ 2) * (1 - (c + η)) / (1 + (c + η))) h :=
      (((contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const).div_const _).contDiffAt
    have width : ContDiffAt ℝ ∞ (cylinderWidth (c + η)) h := poly.sqrt arg.ne'
    have switch : ContDiffAt ℝ ∞ (widthSwitch c) h :=
      (Real.smoothTransition.contDiff.comp
        (((contDiff_id.pow 2).sub contDiff_const).div_const _)).contDiffAt
    have polar : ContDiffAt ℝ ∞ (fun h : ℝ => 1 - smoothAbs (c / 4) h) h :=
      (contDiff_const.sub (smoothAbs_contDiff (c / 4))).contDiffAt
    exact width.add (switch.mul (polar.sub width))
  pos_g := fun h hh => by
    have arg := cylinderWidth_arg_pos (θ := c + η) (by linarith) hθ (lt_trans hh (by norm_num))
    have wpos : 0 < cylinderWidth (c + η) h := Real.sqrt_pos.mpr arg
    have s0 := Real.smoothTransition.nonneg ((h ^ 2 - (c / 4) ^ 2) / ((c / 2) ^ 2 - (c / 4) ^ 2))
    have s1 := Real.smoothTransition.le_one ((h ^ 2 - (c / 4) ^ 2) / ((c / 2) ^ 2 - (c / 4) ^ 2))
    have ppos : 0 < 1 - smoothAbs (c / 4) h := by
      have := smoothAbs_le_abs_add (show (0 : ℝ) < c / 4 by positivity) h
      linarith
    change 0 < cylinderWidth (c + η) h +
      widthSwitch c h * (1 - smoothAbs (c / 4) h - cylinderWidth (c + η) h)
    unfold widthSwitch
    nlinarith [mul_nonneg s0 ppos.le, mul_nonneg (sub_nonneg.mpr s1) wpos.le]
  g_low := fun h hh => by
    have habs : c / 2 ≤ |h| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    change cylinderG c (c + η) h = 1 + h
    rw [cylinderG_outer hc habs, abs_of_nonpos (by linarith)]
    ring
  g_high := fun h hh => by
    have habs : c / 2 ≤ |h| := by
      rw [abs_of_nonneg (by linarith)]
      exact hh
    change cylinderG c (c + η) h = 1 - h
    rw [cylinderG_outer hc habs, abs_of_nonneg (by linarith)]
  wall := fun h hh => by
    have hlt : |h| < 1 := lt_of_le_of_lt hh (by linarith)
    have sq := cylinderWidth_sq (θ := c + η) (by linarith) hθ hlt
    have le := cylinderWidth_le_cylinderG hc (show 0 ≤ c + η by linarith) hθ hh
    have w0 : 0 ≤ cylinderWidth (c + η) h := Real.sqrt_nonneg _
    have sq2 : cylinderWidth (c + η) h ^ 2 ≤ cylinderG c (c + η) h ^ 2 := pow_le_pow_left₀ w0 le 2
    change (1 - h ^ 2) * (1 - (c + η)) ≤ (1 + (c + η)) * cylinderG c (c + η) h ^ 2
    rw [sq] at sq2
    have pos : (0 : ℝ) < 1 + (c + η) := by linarith
    have := mul_le_mul_of_nonneg_left sq2 pos.le
    rw [mul_div_cancel₀ _ pos.ne'] at this
    exact this
  smooth_ψ := (simpleProfile hc hη hθ).smooth_ψ
  mono_ψ := (simpleProfile hc hη hθ).mono_ψ
  ψ_low := (simpleProfile hc hη hθ).ψ_low
  ψ_high := (simpleProfile hc hη hθ).ψ_high

/-- In the middle the wall of the cylinder profile is the cylinder: the
wall inequality is an equality. -/
theorem cylinderProfile_wall_eq {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8) {h : ℝ}
    (hh : |h| ≤ c / 4) :
    (1 + (c + η)) * (cylinderProfile hc hη hθ).g h ^ 2 = (1 - h ^ 2) * (1 - (c + η)) := by
  have hlt : |h| < 1 := lt_of_le_of_lt hh (by linarith)
  change (1 + (c + η)) * cylinderG c (c + η) h ^ 2 = _
  rw [cylinderG_middle hh, cylinderWidth_sq (by linarith) hθ hlt]
  field_simp

end ExtendibilityPaper.SectionNine.ReverseArmTube

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseArmTube.cylinderProfile,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.cylinderProfile_wall_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmTube.cylinderProfile
