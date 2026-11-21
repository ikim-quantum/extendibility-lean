import ExtendibilityPaper.SectionNine.BridgeSlitRimReference

/-! The universal calibration of the two normal coordinates of a sheet.

A sheet of an attachment at a rim has the normal coordinates `(s,t)`: the
signed distance `s = ‖x‖ - 1` of the face label from the rim and the depth
`t = 1 - ‖v‖` below the sphere. On the reference, with the face of a
folded half ball labelled by the stereographic chart of factor two, the
point with these coordinates has the profile

  `sheetProfile (s,t) = (1 - t) * w₀ (1 + s)`,
  `w₀ r = ((r² - 1) + 2 r i) / (r² + 1)`,

in the meridian plane of the unfolded ball. The slit coordinates in which
the square root chart of the reference is smooth are the Cayley
coordinates `meridian` of that profile, not `(s,t)`. The calibration is

  `calibrate (s,t) = meridian (sheetProfile (s,t))`.

It depends on nothing but `(s,t)`: no base point of the rim, no sheet and
no attachment enters. On `-1 < s`, `t < 1` it is smooth with the explicit
smooth inverse `calibrateInv = sheetCoord ∘ meridianInv`, and it maps that
set of the half-plane `0 ≤ t` onto the open unit half disk. It keeps the
boundary `t = 0`, where it is `s ↦ s / (2 + s)`, so it keeps the rim and
both boundary rays. Its second coordinate is `t` times a positive
function. The choice made is the face chart: another radial face chart
changes `w₀` and hence the calibration. -/
noncomputable section
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSlitRim
namespace CollarCalibration

/-! ### The profile of a sheet point -/

/-- The profile, in the meridian plane of the unfolded ball, of the point
with normal coordinates `(s,t)` of a sheet whose face is labelled by the
stereographic chart of factor two. -/
def sheetProfile (p : ℝ × ℝ) : ℂ :=
  ⟨(1-p.2)*(((1+p.1)^2-1)/((1+p.1)^2+1)),(1-p.2)*(2*(1+p.1)/((1+p.1)^2+1))⟩

theorem sheetProfile_re (p : ℝ × ℝ) :
    (sheetProfile p).re = (1-p.2)*(((1+p.1)^2-1)/((1+p.1)^2+1)) := rfl

theorem sheetProfile_im (p : ℝ × ℝ) :
    (sheetProfile p).im = (1-p.2)*(2*(1+p.1)/((1+p.1)^2+1)) := rfl

/-- The profile lies on the circle of radius `1 - t`. -/
theorem sheetProfile_sq (p : ℝ × ℝ) :
    (sheetProfile p).re^2 + (sheetProfile p).im^2 = (1-p.2)^2 := by
  have h : (1+p.1)^2+1 ≠ 0 := by positivity
  rw [sheetProfile_re,sheetProfile_im]
  field_simp
  ring

theorem sheetProfile_im_nonneg {p : ℝ × ℝ} (hs : -1 ≤ p.1) (ht : p.2 ≤ 1) :
    0 ≤ (sheetProfile p).im := by
  rw [sheetProfile_im]
  exact mul_nonneg (by linarith) (div_nonneg (by linarith) (by positivity))

theorem sheetProfile_im_pos {p : ℝ × ℝ} (hs : -1 < p.1) (ht : p.2 < 1) :
    0 < (sheetProfile p).im := by
  rw [sheetProfile_im]
  exact mul_pos (by linarith) (div_pos (by linarith) (by positivity))

/-- The modulus of a profile. -/
def modulus (w : ℂ) : ℝ := Real.sqrt (w.re^2 + w.im^2)

/-- The normal coordinates of a profile in the upper half-plane. -/
def sheetCoord (w : ℂ) : ℝ × ℝ := (w.im/(modulus w - w.re) - 1,1 - modulus w)

theorem modulus_sq (w : ℂ) : modulus w^2 = w.re^2 + w.im^2 :=
  Real.sq_sqrt (by positivity)

theorem modulus_pos {w : ℂ} (him : 0 < w.im) : 0 < modulus w :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg w.re,mul_pos him him])

theorem modulus_sub_re_pos {w : ℂ} (him : 0 < w.im) : 0 < modulus w - w.re := by
  have M := modulus_pos him
  have sq := modulus_sq w
  by_contra h
  have le : modulus w ≤ w.re := by linarith [not_lt.mp h]
  nlinarith [mul_pos him him,mul_nonneg (sub_nonneg.mpr le) (by linarith : 0 ≤ modulus w + w.re)]

theorem modulus_sheetProfile {p : ℝ × ℝ} (ht : p.2 ≤ 1) : modulus (sheetProfile p) = 1-p.2 := by
  unfold modulus
  rw [sheetProfile_sq,Real.sqrt_sq (by linarith)]

theorem sheetCoord_sheetProfile {p : ℝ × ℝ} (ht : p.2 < 1) :
    sheetCoord (sheetProfile p) = p := by
  have h : (1+p.1)^2+1 ≠ 0 := by positivity
  have h1 : 1-p.2 ≠ 0 := by linarith
  have den : (1-p.2) - (1-p.2)*(((1+p.1)^2-1)/((1+p.1)^2+1)) = 2*(1-p.2)/((1+p.1)^2+1) := by
    field_simp
    ring
  apply Prod.ext
  · change (sheetProfile p).im/(modulus (sheetProfile p) - (sheetProfile p).re) - 1 = p.1
    rw [modulus_sheetProfile ht.le,sheetProfile_re,sheetProfile_im,den]
    field_simp
    ring
  · change 1 - modulus (sheetProfile p) = p.2
    rw [modulus_sheetProfile ht.le]
    ring

theorem sheetProfile_sheetCoord {w : ℂ} (him : 0 < w.im) : sheetProfile (sheetCoord w) = w := by
  have M := modulus_pos him
  have d := modulus_sub_re_pos him
  have sq := modulus_sq w
  have e1 : 1 + (w.im/(modulus w - w.re) - 1) = w.im/(modulus w - w.re) := by ring
  have e2 : 1 - (1 - modulus w) = modulus w := by ring
  have plus : (w.im/(modulus w - w.re))^2 + 1 = 2*modulus w/(modulus w - w.re) := by
    field_simp
    linear_combination (-1 : ℝ) * sq
  have minus : (w.im/(modulus w - w.re))^2 - 1 = 2*w.re/(modulus w - w.re) := by
    field_simp
    linear_combination (-1 : ℝ) * sq
  apply Complex.ext
  · rw [sheetProfile_re]
    change (1 - (1 - modulus w)) * (((1 + (w.im/(modulus w - w.re) - 1))^2 - 1) /
      ((1 + (w.im/(modulus w - w.re) - 1))^2 + 1)) = w.re
    rw [e1,e2,plus,minus]
    field_simp
  · rw [sheetProfile_im]
    change (1 - (1 - modulus w)) * (2*(1 + (w.im/(modulus w - w.re) - 1)) /
      ((1 + (w.im/(modulus w - w.re) - 1))^2 + 1)) = w.im
    rw [e1,e2,plus]
    field_simp

/-! ### The Cayley coordinates -/

theorem meridian_fst (q : ℂ) : (meridian q).1 = 2*q.re/Complex.normSq (q+Complex.I) := by
  change -(cayley q).im = _
  rw [cayley_im]
  ring

theorem meridian_snd (q : ℂ) :
    (meridian q).2 = (1 - q.re^2 - q.im^2)/Complex.normSq (q+Complex.I) := by
  change -(cayley q).re = _
  rw [cayley_re]
  ring

theorem normSq_add_I (q : ℂ) : Complex.normSq (q+Complex.I) = q.re^2 + (q.im+1)^2 := by
  simp [Complex.normSq_apply]
  ring

theorem normSq_add_I_pos {q : ℂ} (him : 0 ≤ q.im) : 0 < Complex.normSq (q+Complex.I) := by
  rw [normSq_add_I]
  nlinarith [sq_nonneg q.re]

/-- The Cayley coordinates lie in the open unit disk exactly over the
upper half-plane. -/
theorem one_sub_meridian_sq {q : ℂ} (him : 0 ≤ q.im) :
    1 - (meridian q).1^2 - (meridian q).2^2 = 4*q.im/Complex.normSq (q+Complex.I) := by
  have pos := normSq_add_I_pos him
  rw [meridian_fst,meridian_snd]
  rw [normSq_add_I] at pos ⊢
  have ne := pos.ne'
  field_simp
  ring

theorem meridianInv_im (P : ℝ × ℝ) :
    (meridianInv P).im = (1 - P.1^2 - P.2^2)/((1+P.2)^2 + P.1^2) := by
  simp only [meridianInv,cayleyInv,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.sub_re,
    Complex.sub_im,Complex.normSq_apply]
  ring

theorem inv_ne {P : ℝ × ℝ} (h : P.1^2 + P.2^2 < 1) : 1-(⟨-P.2,-P.1⟩ : ℂ) ≠ 0 := by
  intro e
  have re := congrArg Complex.re e
  have im := congrArg Complex.im e
  simp at re im
  have : P.2 = -1 := by linarith
  rw [this,im] at h
  norm_num at h

theorem meridianInv_im_pos {P : ℝ × ℝ} (h : P.1^2 + P.2^2 < 1) : 0 < (meridianInv P).im := by
  rw [meridianInv_im]
  apply div_pos (by linarith)
  have : -1 < P.2 := by nlinarith [sq_nonneg P.1,sq_nonneg (P.2+1)]
  nlinarith [sq_nonneg P.1]

/-! ### The calibration -/

/-- The universal change of the normal coordinates of a sheet. -/
def calibrate (p : ℝ × ℝ) : ℝ × ℝ := meridian (sheetProfile p)

/-- The inverse of the calibration. -/
def calibrateInv (P : ℝ × ℝ) : ℝ × ℝ := sheetCoord (meridianInv P)

theorem sheetProfile_add_I_ne {p : ℝ × ℝ} (hs : -1 ≤ p.1) (ht : p.2 ≤ 1) :
    sheetProfile p + Complex.I ≠ 0 :=
  Complex.normSq_pos.mp (normSq_add_I_pos (sheetProfile_im_nonneg hs ht))

theorem calibrateInv_calibrate {p : ℝ × ℝ} (hs : -1 < p.1) (ht : p.2 < 1) :
    calibrateInv (calibrate p) = p := by
  unfold calibrateInv calibrate
  rw [meridianInv_meridian (sheetProfile_add_I_ne hs.le ht.le),sheetCoord_sheetProfile ht]

theorem calibrate_calibrateInv {P : ℝ × ℝ} (h : P.1^2 + P.2^2 < 1) :
    calibrate (calibrateInv P) = P := by
  unfold calibrateInv calibrate
  rw [sheetProfile_sheetCoord (meridianInv_im_pos h),meridian_meridianInv (inv_ne h)]

/-- The second coordinate is the depth times a positive function. -/
theorem calibrate_snd (p : ℝ × ℝ) :
    (calibrate p).2 = p.2*(2-p.2)/Complex.normSq (sheetProfile p + Complex.I) := by
  unfold calibrate
  rw [meridian_snd,show 1 - (sheetProfile p).re^2 - (sheetProfile p).im^2 = p.2*(2-p.2) by
    linear_combination (-1 : ℝ) * sheetProfile_sq p]

theorem calibrate_snd_nonneg {p : ℝ × ℝ} (hs : -1 ≤ p.1) (h0 : 0 ≤ p.2) (ht : p.2 ≤ 1) :
    0 ≤ (calibrate p).2 := by
  rw [calibrate_snd]
  exact div_nonneg (mul_nonneg h0 (by linarith))
    (normSq_add_I_pos (sheetProfile_im_nonneg hs ht)).le

theorem calibrate_snd_pos {p : ℝ × ℝ} (hs : -1 ≤ p.1) (h0 : 0 < p.2) (ht : p.2 ≤ 1) :
    0 < (calibrate p).2 := by
  rw [calibrate_snd]
  exact div_pos (mul_pos h0 (by linarith)) (normSq_add_I_pos (sheetProfile_im_nonneg hs ht))

/-- On the boundary of a sheet the calibration is `s ↦ s / (2 + s)`. It
keeps the rim and each of the two boundary rays. -/
theorem calibrate_boundary {s : ℝ} (hs : -1 < s) : calibrate (s,0) = (s/(2+s),0) := by
  have h : (1+s)^2+1 ≠ 0 := by positivity
  have h2 : 2+s ≠ 0 := by linarith
  apply Prod.ext
  · have N : Complex.normSq (sheetProfile (s,0) + Complex.I) = 2*(2+s)^2/((1+s)^2+1) := by
      rw [normSq_add_I,sheetProfile_re,sheetProfile_im]
      field_simp
      ring
    change (meridian (sheetProfile (s,0))).1 = s/(2+s)
    rw [meridian_fst,N,sheetProfile_re]
    field_simp
    ring
  · rw [calibrate_snd]
    simp

/-- The calibration maps the sheet into the open unit disk. -/
theorem calibrate_mem_disk {p : ℝ × ℝ} (hs : -1 < p.1) (ht : p.2 < 1) :
    (calibrate p).1^2 + (calibrate p).2^2 < 1 := by
  have im := sheetProfile_im_pos hs ht
  have key := one_sub_meridian_sq (q:=sheetProfile p) im.le
  have pos : 0 < 4*(sheetProfile p).im/Complex.normSq (sheetProfile p + Complex.I) :=
    div_pos (by linarith) (normSq_add_I_pos im.le)
  unfold calibrate
  linarith

theorem calibrateInv_mem {P : ℝ × ℝ} (h : P.1^2 + P.2^2 < 1) :
    -1 < (calibrateInv P).1 ∧ (calibrateInv P).2 < 1 := by
  have im := meridianInv_im_pos h
  constructor
  · change -1 < (meridianInv P).im/(modulus (meridianInv P) - (meridianInv P).re) - 1
    linarith [div_pos im (modulus_sub_re_pos im)]
  · change 1 - modulus (meridianInv P) < 1
    linarith [modulus_pos im]

theorem calibrateInv_snd_nonneg {P : ℝ × ℝ} (h : P.1^2 + P.2^2 < 1) (hT : 0 ≤ P.2) :
    0 ≤ (calibrateInv P).2 := by
  have im := meridianInv_im_pos h
  have back := congrArg Prod.snd (meridian_meridianInv (inv_ne h))
  rw [meridian_snd] at back
  have pos := normSq_add_I_pos im.le
  have num : 0 ≤ 1 - (meridianInv P).re^2 - (meridianInv P).im^2 := by
    by_contra neg
    have : (1 - (meridianInv P).re^2 - (meridianInv P).im^2) /
        Complex.normSq (meridianInv P + Complex.I) < 0 := div_neg_of_neg_of_pos (not_le.mp neg) pos
    linarith
  change 0 ≤ 1 - modulus (meridianInv P)
  have le : modulus (meridianInv P) ≤ 1 := by
    have mono := Real.sqrt_le_sqrt
      (show (meridianInv P).re^2 + (meridianInv P).im^2 ≤ 1 by linarith)
    rwa [Real.sqrt_one] at mono
  linarith

/-! ### Smoothness -/

theorem contDiff_sheetProfile : ContDiff ℝ ∞ sheetProfile := by
  have den : ∀ p : ℝ × ℝ, (1+p.1)^2+1 ≠ 0 := fun p => by positivity
  have r : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1+p.1 := contDiff_const.add contDiff_fst
  have d : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1+p.1)^2+1 := (r.pow 2).add contDiff_const
  have l : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1-p.2 := contDiff_const.sub contDiff_snd
  have re : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1-p.2)*(((1+p.1)^2-1)/((1+p.1)^2+1)) :=
    l.mul ((((r.pow 2).sub contDiff_const)).div d den)
  have im : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1-p.2)*(2*(1+p.1)/((1+p.1)^2+1)) :=
    l.mul ((contDiff_const.mul r).div d den)
  exact Complex.equivRealProdCLM.symm.contDiff.comp (re.prodMk im)

/-- The calibration is smooth on the sheet. -/
theorem smooth_calibrate {p : ℝ × ℝ} (hs : -1 ≤ p.1) (ht : p.2 ≤ 1) :
    ContDiffAt ℝ ∞ calibrate p :=
  (smooth_meridian (sheetProfile_add_I_ne hs ht)).comp p contDiff_sheetProfile.contDiffAt

theorem smooth_sheetCoord {w : ℂ} (him : 0 < w.im) : ContDiffAt ℝ ∞ sheetCoord w := by
  have re : ContDiffAt ℝ ∞ (fun z : ℂ => z.re) w := Complex.reCLM.contDiff.contDiffAt
  have im : ContDiffAt ℝ ∞ (fun z : ℂ => z.im) w := Complex.imCLM.contDiff.contDiffAt
  have pos : w.re^2 + w.im^2 ≠ 0 := by nlinarith [sq_nonneg w.re,mul_pos him him]
  have md : ContDiffAt ℝ ∞ modulus w := ((re.pow 2).add (im.pow 2)).sqrt pos
  exact ((im.div (md.sub re) (modulus_sub_re_pos him).ne').sub contDiffAt_const).prodMk
    (contDiffAt_const.sub md)

/-- The inverse of the calibration is smooth on the open unit disk. -/
theorem smooth_calibrateInv {P : ℝ × ℝ} (h : P.1^2 + P.2^2 < 1) :
    ContDiffAt ℝ ∞ calibrateInv P :=
  (smooth_sheetCoord (meridianInv_im_pos h)).comp P (smooth_meridianInv (inv_ne h))

end CollarCalibration
end ExtendibilityPaper.SectionNine.BridgeSlitRim
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.CollarCalibration.calibrateInv_calibrate,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.CollarCalibration.calibrate_calibrateInv,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.CollarCalibration.calibrate_boundary,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.CollarCalibration.calibrate_snd,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.CollarCalibration.calibrate_mem_disk,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.CollarCalibration.calibrateInv_mem,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.CollarCalibration.smooth_calibrate,
      ``ExtendibilityPaper.SectionNine.BridgeSlitRim.CollarCalibration.smooth_calibrateInv] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
