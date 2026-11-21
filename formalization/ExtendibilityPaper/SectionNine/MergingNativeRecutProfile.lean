import ExtendibilityPaper.SectionNine.MergingSmoothMin

/-!
# The drop profile of the re-cut of an end disk

A smooth function of one variable used to lower the cut of a rounded end
disk along the height of a cut collar.

* `rampTwo x = softPlus x - softPlus (x - 2)`: a smooth monotone ramp, zero
  for `x ≤ -1`, two for `3 ≤ x`, with derivative in `[0,1]`.
* `recutDrop k w ℓ`: zero for `t ≤ -(k + 4w)` and for `k + 4w ≤ t`, equal to
  `ℓ` on `[-k,k]`, with values in `[0,ℓ]` and derivative at most `7/8` when
  `ℓ ≤ 7w/4`.

For `0 ≤ θ ≤ 1` the map `t ↦ t - θ * recutDrop k w ℓ t` is then strictly
increasing with derivative at least `1/8`
(`recutShift_strictMono`, `hasDerivAt_recutShift`).
-/
noncomputable section
open Set Function
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

/-- A smooth monotone ramp from zero to two. -/
def rampTwo (x : ℝ) : ℝ := softPlus x - softPlus (x - 2)

theorem rampTwo_of_le {x : ℝ} (hx : x ≤ -1) : rampTwo x = 0 := by
  unfold rampTwo
  rw [softPlus_of_le hx,softPlus_of_le (by linarith),sub_zero]

theorem rampTwo_of_ge {x : ℝ} (hx : 3 ≤ x) : rampTwo x = 2 := by
  unfold rampTwo
  rw [softPlus_of_ge (by linarith),softPlus_of_ge (by linarith)]
  ring

theorem hasDerivAt_rampTwo (x : ℝ) :
    HasDerivAt rampTwo (softStep x - softStep (x - 2)) x := by
  have inner : HasDerivAt (fun x : ℝ => softPlus (x - 2)) (softStep (x - 2)) x := by
    have h := HasDerivAt.comp x (hasDerivAt_softPlus (x - 2)) ((hasDerivAt_id' x).sub_const 2)
    rw [mul_one] at h
    exact h
  exact (hasDerivAt_softPlus x).sub inner

theorem rampTwo_slope_nonneg (x : ℝ) : 0 ≤ softStep x - softStep (x - 2) :=
  sub_nonneg.mpr (monotone_softStep (by linarith))

theorem rampTwo_slope_le_one (x : ℝ) : softStep x - softStep (x - 2) ≤ 1 := by
  linarith [softStep_le_one x,softStep_nonneg (x - 2)]

theorem contDiff_rampTwo : ContDiff ℝ ∞ rampTwo :=
  contDiff_softPlus.sub (contDiff_softPlus.comp (contDiff_id.sub contDiff_const))

theorem monotone_rampTwo : Monotone rampTwo :=
  monotone_of_deriv_nonneg (contDiff_rampTwo.differentiable (by simp)) fun x => by
    rw [(hasDerivAt_rampTwo x).deriv]
    exact rampTwo_slope_nonneg x

theorem rampTwo_nonneg (x : ℝ) : 0 ≤ rampTwo x := by
  rcases le_total x (-1) with h | h
  · rw [rampTwo_of_le h]
  · exact (rampTwo_of_le le_rfl).symm.le.trans (monotone_rampTwo h)

theorem rampTwo_le_two (x : ℝ) : rampTwo x ≤ 2 := by
  rcases le_total x 3 with h | h
  · exact (monotone_rampTwo h).trans (rampTwo_of_ge le_rfl).le
  · rw [rampTwo_of_ge h]

/-- The drop: a smooth plateau of height `ℓ` on `[-k,k]`, zero outside
`(-(k + 4w),k + 4w)`, with ramps of scale `w`. -/
def recutDrop (k w ℓ t : ℝ) : ℝ :=
  ℓ/2 * (rampTwo ((t + k + 3*w)/w) - rampTwo ((t - k - w)/w))

theorem contDiff_recutDrop (k w ℓ : ℝ) : ContDiff ℝ ∞ (recutDrop k w ℓ) :=
  contDiff_const.mul
    ((contDiff_rampTwo.comp (((contDiff_id.add contDiff_const).add contDiff_const).div_const w)).sub
      (contDiff_rampTwo.comp (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const w)))

section Drop
variable {k w ℓ : ℝ} (hw : 0 < w) (hk : 0 ≤ k)
include hw hk

theorem recutDrop_of_le {t : ℝ} (ht : t ≤ -(k + 4*w)) : recutDrop k w ℓ t = 0 := by
  unfold recutDrop
  rw [rampTwo_of_le ((div_le_iff₀ hw).mpr (by linarith)),
    rampTwo_of_le ((div_le_iff₀ hw).mpr (by linarith))]
  ring

theorem recutDrop_of_ge {t : ℝ} (ht : k + 4*w ≤ t) : recutDrop k w ℓ t = 0 := by
  unfold recutDrop
  rw [rampTwo_of_ge ((le_div_iff₀ hw).mpr (by linarith)),
    rampTwo_of_ge ((le_div_iff₀ hw).mpr (by linarith))]
  ring

omit hk in
theorem recutDrop_of_mem {t : ℝ} (lo : -k ≤ t) (hi : t ≤ k) : recutDrop k w ℓ t = ℓ := by
  unfold recutDrop
  rw [rampTwo_of_ge ((le_div_iff₀ hw).mpr (by linarith)),
    rampTwo_of_le ((div_le_iff₀ hw).mpr (by linarith))]
  ring

theorem recutDrop_nonneg (hℓ : 0 ≤ ℓ) (t : ℝ) : 0 ≤ recutDrop k w ℓ t := by
  unfold recutDrop
  apply mul_nonneg (by linarith)
  rcases le_total t k with h | h
  · rw [rampTwo_of_le (x := (t - k - w)/w) ((div_le_iff₀ hw).mpr (by linarith)),sub_zero]
    exact rampTwo_nonneg _
  · rw [rampTwo_of_ge (x := (t + k + 3*w)/w) ((le_div_iff₀ hw).mpr (by linarith))]
    linarith [rampTwo_le_two ((t - k - w)/w)]

omit hw hk in
theorem recutDrop_le (hℓ : 0 ≤ ℓ) (t : ℝ) : recutDrop k w ℓ t ≤ ℓ := by
  unfold recutDrop
  have h1 := rampTwo_le_two ((t + k + 3*w)/w)
  have h2 := rampTwo_nonneg ((t - k - w)/w)
  nlinarith

/-- The slope of the drop. -/
def recutSlope (k w ℓ t : ℝ) : ℝ :=
  ℓ/2 * ((softStep ((t + k + 3*w)/w) - softStep ((t + k + 3*w)/w - 2))/w -
    (softStep ((t - k - w)/w) - softStep ((t - k - w)/w - 2))/w)

omit hw hk in
theorem hasDerivAt_recutDrop (t : ℝ) : HasDerivAt (recutDrop k w ℓ) (recutSlope k w ℓ t) t := by
  have a1 : HasDerivAt (fun t : ℝ => (t + k + 3*w)/w) (1/w) t :=
    (((hasDerivAt_id' t).add_const k).add_const (3*w)).div_const w
  have a2 : HasDerivAt (fun t : ℝ => (t - k - w)/w) (1/w) t :=
    (((hasDerivAt_id' t).sub_const k).sub_const w).div_const w
  have r1 := (hasDerivAt_rampTwo ((t + k + 3*w)/w)).comp t a1
  have r2 := (hasDerivAt_rampTwo ((t - k - w)/w)).comp t a2
  have h := (r1.sub r2).const_mul (ℓ/2)
  have eq : ℓ/2 * ((softStep ((t + k + 3*w)/w) - softStep ((t + k + 3*w)/w - 2)) * (1/w) -
      (softStep ((t - k - w)/w) - softStep ((t - k - w)/w - 2)) * (1/w)) = recutSlope k w ℓ t := by
    unfold recutSlope
    ring
  rw [eq] at h
  exact h

omit hk in
/-- The slope of the drop is at most `7/8` when the drop is at most `7/4`
of the ramp scale. -/
theorem recutSlope_le (hℓ : 0 ≤ ℓ) (hℓw : ℓ ≤ 7/4*w) (t : ℝ) : recutSlope k w ℓ t ≤ 7/8 := by
  unfold recutSlope
  have s1 := rampTwo_slope_le_one ((t + k + 3*w)/w)
  have s2 := rampTwo_slope_nonneg ((t - k - w)/w)
  have d1 : (softStep ((t + k + 3*w)/w) - softStep ((t + k + 3*w)/w - 2))/w ≤ 1/w :=
    div_le_div_of_nonneg_right s1 hw.le
  have d2 : 0 ≤ (softStep ((t - k - w)/w) - softStep ((t - k - w)/w - 2))/w := div_nonneg s2 hw.le
  have bound : ℓ/2 * ((softStep ((t + k + 3*w)/w) - softStep ((t + k + 3*w)/w - 2))/w -
      (softStep ((t - k - w)/w) - softStep ((t - k - w)/w - 2))/w) ≤ ℓ/2 * (1/w) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have last : ℓ/2 * (1/w) ≤ 7/8 := by
    rw [div_mul_div_comm,mul_one,div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact bound.trans last

omit hw hk in
/-- The shifted height: the height lowered by the fraction `θ` of the
drop. -/
theorem hasDerivAt_recutShift (θ t : ℝ) :
    HasDerivAt (fun t => t - θ * recutDrop k w ℓ t) (1 - θ * recutSlope k w ℓ t) t :=
  (hasDerivAt_id' t).sub ((hasDerivAt_recutDrop t).const_mul θ)

omit hk in
theorem recutShift_slope_pos (hℓ : 0 ≤ ℓ) (hℓw : ℓ ≤ 7/4*w) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (t : ℝ) : 1/8 ≤ 1 - θ * recutSlope k w ℓ t := by
  have bound := recutSlope_le (k := k) hw hℓ hℓw t
  by_cases neg : recutSlope k w ℓ t ≤ 0
  · nlinarith [mul_nonneg h0 (neg_nonneg.mpr neg)]
  · have pos : 0 ≤ recutSlope k w ℓ t := (lt_of_not_ge neg).le
    nlinarith [mul_le_mul_of_nonneg_right h1 pos]

omit hk in
theorem recutShift_strictMono (hℓ : 0 ≤ ℓ) (hℓw : ℓ ≤ 7/4*w) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    StrictMono (fun t => t - θ * recutDrop k w ℓ t) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_recutShift (k := k) (w := w) (ℓ := ℓ) θ t).deriv]
  linarith [recutShift_slope_pos (k := k) hw hℓ hℓw h0 h1 t]

end Drop

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.rampTwo_of_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.rampTwo_of_ge,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiff_recutDrop,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutDrop_of_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutDrop_of_ge,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutDrop_of_mem,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutDrop_nonneg,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutDrop_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.hasDerivAt_recutDrop,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutShift_slope_pos,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutShift_strictMono] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
