import ExtendibilityPaper.SectionNine.ShorteningLayers

/-! The new tube has a positive interior margin on the entire first
erosion strip, and every point outside the old tube lies within the
forward part of the final advanced normal offsets. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Set Metric Hairpin Real

theorem flat_strip {w p c len x : ℝ} (hp : 256 ≤ p) (hw : 64*p ≤ w) (hlen : 3*w ≤ len)
    (hx : stripStart w len-2 ≤ x) (hx' : x ≤ stripStart w len+9) :
    arm w p c len x = w/2-c/2 ∧ arm w p c (len-w/p) x = w/2-c := by
  have hp₀ : 0 < p := by linarith
  have hw₀ : 0 < w := by linarith
  have hχ : 1 ≤ 8/w*x-10 := by
    rw [show 8/w*x=8*x/w by ring]
    unfold stripStart at hx
    linarith [(le_div_iff₀ hw₀).mpr (show 11*w ≤ 8*x by linarith)]
  have hval : 2*p/w*(x-stripStart w len) = (2*p*(x-stripStart w len))/w := by ring
  have hlo : (2*p/w)*(x-stripStart w len)-1/2 ≤ 0 := by
    rw [hval]
    have h : 2*p*(x-stripStart w len) ≤ 18*p := by nlinarith [mul_nonneg hp₀.le (sub_nonneg.mpr hx')]
    linarith [(div_le_iff₀ hw₀).mpr (show 2*p*(x-stripStart w len) ≤ 1/2*w by linarith)]
  have hhi : 1 ≤ (2*p/w)*(x-stripStart w (len-w/p))-1/2 := by
    rw [show (2*p/w)*(x-stripStart w (len-w/p)) = (2*p/w)*(x-stripStart w len)+2 by
      unfold stripStart; field_simp; ring,hval]
    have h : -4*p ≤ 2*p*(x-stripStart w len) := by nlinarith [mul_nonneg hp₀.le (sub_nonneg.mpr hx)]
    linarith [(le_div_iff₀ hw₀).mpr (show -1/2*w ≤ 2*p*(x-stripStart w len) by linarith)]
  simp only [arm,smoothTransition.one_of_one_le hχ,smoothTransition.zero_of_nonpos hlo,smoothTransition.one_of_one_le hhi,mul_one,mul_zero,sub_zero]
  exact ⟨trivial,by ring⟩

private theorem radial_lipschitz (d : ℕ) (x z : Hairpin.Ambient d) (y : ℝ) :
    ‖z-plane d (z 0) y‖ ≤ ‖x-plane d (x 0) y‖+2*dist z x := by
  have hplane : ‖plane d (x 0) y-plane d (z 0) y‖ = |x 0-z 0| := by
    simp [plane,←sub_smul,norm_smul,Real.norm_eq_abs]
  have hj : z-plane d (z 0) y = (x-plane d (x 0) y)+(z-x)+(plane d (x 0) y-plane d (z 0) y) := by abel
  have hcoord := coordinate_clearance d x z 0
  rw [dist_comm] at hcoord
  rw [hj]
  linarith [norm_add_le (x-plane d (x 0) y) (z-x),
    norm_add_le ((x-plane d (x 0) y)+(z-x)) (plane d (x 0) y-plane d (z 0) y),
    dist_eq_norm z x]

theorem target_ball_in_old {d : ℕ} {r w p c len : ℝ} (hc : 0<c) (hc' : c≤1) (hp : 256 ≤ p)
    (hw : 64*p ≤ w) (hlen : 3*w ≤ len) {x : Hairpin.Ambient d}
    (hx : x ∈ tube d r w p c (len-w/p)) (hlo : stripStart w len-1 ≤ x 0)
    (hhi : x 0 ≤ stripStart w len+8) : ball x (c/4) ⊆ tube d r w p c len := by
  have hp₀ : 0<p := by linarith
  have hw₀ : 0<w := by linarith
  have hτ : w/p ≤ w/256 := (div_le_div_iff₀ hp₀ (by norm_num)).mpr
    (by nlinarith [mul_nonneg hw₀.le (sub_nonneg.mpr hp)])
  have hxarm : x ∈ arms d r w p c (len-w/p) := by
    rcases hx with h | ⟨z,hz,rfl⟩
    · exact h
    · have hz₀ : 0 ≤ z 0 := hz.2
      change (plane d (len-w/p) 0) 0+z 0 ≤ _ at hhi
      rw [plane_zero] at hhi
      unfold stripStart at hhi
      linarith
  obtain ⟨_,y,hy,hxy⟩ := hxarm
  have hRx := (flat_strip (c := c) hp hw hlen (by linarith : stripStart w len-2 ≤ x 0) (by linarith)).2
  rw [hRx] at hxy
  intro z hz
  have hd : dist z x < c/4 := hz
  have ⟨ha,hb⟩ := abs_lt.mp ((coordinate_clearance d z x 0).trans_lt hd)
  have hz₁ : stripStart w len-2 ≤ z 0 := by linarith
  have hz₂ : z 0 ≤ stripStart w len+9 := by linarith
  apply Or.inl
  refine ⟨⟨?_,?_⟩,y,hy,?_⟩
  · unfold stripStart at hz₁; linarith
  · unfold stripStart at hz₂; linarith
  · rw [(flat_strip hp hw hlen hz₁ hz₂).1]
    linarith [radial_lipschitz d x z y]

/-- Allow for both the normal height of the new point and the drift of the
last parallel boundary when testing the final axial cutoff. -/
theorem far_strip {w p c len : ℝ} (hc : 0<c) (hc' : c≤1) (hp : 256 ≤ p*c) (hw : 1024 ≤ w) :
    stripStart w len+8*(layerCount w p c : ℝ) + c*(layerCount w p c : ℝ) + 2*(w/p) ≤ len := by
  have hp₀ : 0 < p := lt_of_not_ge fun h => by nlinarith [mul_nonpos_of_nonpos_of_nonneg h hc.le]
  have hp' : 256 ≤ p := by nlinarith [mul_nonneg hp₀.le (sub_nonneg.mpr hc')]
  have hw₀ : 0 < w := by linarith
  have hτ : w/p ≤ w/256 := (div_le_div_iff₀ hp₀ (by norm_num)).mpr
    (by nlinarith [mul_nonneg hw₀.le (sub_nonneg.mpr hp')])
  have hk := (layer_separation hc hc' hp hw len).2.1
  have hck := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) (layerCount w p c))
  unfold stripStart
  linarith

end ExtendibilityPaper.SectionNine.Retraction
