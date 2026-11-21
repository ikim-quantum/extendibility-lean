import ExtendibilityPaper.SectionNine.NormalHairpin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The shell covering and erosion estimates in the elongation step

Lengths are measured in units of the local circuit radius. The explicit
large-width condition is sufficient for the scale separation in Lemma 9.8.
-/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open Real
open scoped RealInnerProductSpace

/-- A point beyond the initial end lies in one of the angularly truncated
shells of Lemma 9.8. The hypotheses bound the axial and transverse coordinates
of a point in the target capsule, outside the allowed base erasure. -/
theorem elongation_shell_cover {c W u x y ρ : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hW : 65536 ≤ c*W)
    (hu : W/2 ≤ u)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hρ : u < ρ)
    (hsq : ρ^2 = x^2+y^2) (hy' : y ≤ W/2+c/2)
    (htop : ρ ≤ c^2*W/4096+(W/2+c/2))
    (hkeep : 10 ≤ x ∨ y ≤ u-c/2) :
    ∃ m : ℕ, m < ⌊c*W/2048⌋₊ ∧ u+c*m < ρ ∧ ρ ≤ u+c*(m+1) ∧
      ρ * sin (8*(m+1)/W) ≤ x := by
  have hw : 0 < W := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le hn]
  have hw' : 65536 ≤ W := by nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hw.le]
  have hcW : c^2*W ≤ W := by
    nlinarith [mul_nonneg (show 0 ≤ 1-c^2 by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc1)]) hw.le]
  have hρW : ρ ≤ W := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hx10 : 10 ≤ x := by
    rcases hkeep with h | h
    · exact h
    by_contra! hsmall
    have hy2 := mul_nonneg (show 0 ≤ u-c/2-y by linarith) (show 0 ≤ u-c/2+y by linarith)
    have hρ2 := mul_pos (sub_pos.mpr hρ) (show 0 < ρ+u by linarith)
    have hxx := mul_pos (by linarith : 0 < 10-x) (by linarith : 0 < 10+x)
    nlinarith [mul_nonneg hc.le (show 0 ≤ u-W/2 by linarith),
      mul_nonneg hc.le (sub_nonneg.mpr hc1)]
  let z := (ρ-u)/c
  have hz : 0 < z := div_pos (sub_pos.mpr hρ) hc
  have hceil : 0 < ⌈z⌉₊ := Nat.one_le_ceil_iff.mpr hz
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hceil)
  have hmlo : (m:ℝ) < z := Nat.lt_ceil.mp (by omega)
  have hmhi := Nat.le_ceil z
  rw [hm, Nat.cast_succ] at hmhi
  have hlo := (lt_div_iff₀ hc).mp hmlo
  have hhi := (div_le_iff₀ hc).mp hmhi
  have hbound : (m:ℝ) < c*W/4096+1 := by
    apply (mul_lt_mul_iff_left₀ hc).mp
    nlinarith
  have hmN : m < ⌊c*W/2048⌋₊ := by
    have hf := Nat.lt_floor_add_one (c*W/2048)
    exact_mod_cast (show (m:ℝ) < (⌊c*W/2048⌋₊:ℕ) by linarith)
  have hmcut : (m:ℝ) < c*W/2048 := by
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hmN) (Nat.floor_le (by positivity))
  refine ⟨m,hmN,by linarith,by linarith,?_⟩
  have hx8 : 8*((m:ℝ)+1) ≤ x := by
    by_cases hm0 : m=0
    · subst m; norm_num; linarith
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm0)
    let U := W/2+c/2
    have hrU : c*m/2 ≤ ρ-U := by
      dsimp [U]; nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hm1)]
    have hpU : W ≤ ρ+U := by dsimp [U]; linarith
    have hrad := mul_le_mul hrU hpU hw.le ((by positivity : (0:ℝ) ≤ c*m/2).trans hrU)
    have hlat := mul_nonneg (show 0 ≤ U-y by exact sub_nonneg.mpr hy') (show 0 ≤ U+y by dsimp [U]; linarith)
    have hlarge := mul_nonneg (show 0 ≤ c*W-2048*m by linarith) (show 0 ≤ (m:ℝ) by positivity)
    have hm2 := mul_nonneg (show 0 ≤ (m:ℝ)-1 by linarith) (show 0 ≤ (m:ℝ)+1 by positivity)
    nlinarith [sq_nonneg (x-8*(m+1:ℝ)), mul_nonneg
      (show 0 ≤ x by exact hx) (show 0 ≤ 8*((m:ℝ)+1) by positivity)]
  have hθ : 0 ≤ 8*((m:ℝ)+1)/W := by positivity
  calc
    ρ*sin (8*(m+1)/W) ≤ ρ*(8*(m+1)/W) := mul_le_mul_of_nonneg_left (sin_le hθ) hρ0
    _ ≤ W*(8*(m+1)/W) := mul_le_mul_of_nonneg_right hρW hθ
    _ = 8*(m+1) := by field_simp
    _ ≤ x := hx8

def transverse (d : ℕ) (p : Ambient d) := p-plane d (p 0) 0

theorem norm_axial_split (d : ℕ) (p : Ambient d) :
    ‖p‖^2 = (p 0)^2 + ‖transverse d p‖^2 := by
  simp [transverse,plane,norm_sub_sq_real,real_inner_smul_right,
    EuclideanSpace.inner_single_right,norm_smul,Real.norm_eq_abs,sq_abs]
  ring

theorem transverse_sub_axis (d : ℕ) (p : Ambient d) (a : ℝ) :
    transverse d (p-plane d a 0) = transverse d p := by simp [transverse,plane,sub_smul]

theorem norm_sub_axis_sq (d : ℕ) (p : Ambient d) (a : ℝ) :
    ‖p-plane d a 0‖^2 = (p 0-a)^2+‖transverse d p‖^2 := by
  simpa [transverse_sub_axis] using norm_axial_split d (p-plane d a 0)

/-- Shell coverage for actual Euclidean points within the closed target capsule. -/
theorem capsule_shell_cover (d : ℕ) {c W u : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hW : 65536 ≤ c*W)
    (hu : W/2 ≤ u) (p : Ambient d) (hx : 0 ≤ p 0)
    (hcap : ∃ a : ℝ, 0 ≤ a ∧ a ≤ c^2*W/4096 ∧ dist p (plane d a 0) ≤ W/2+c/2)
    (hρ : u < ‖p‖) (hkeep : 10 ≤ p 0 ∨ ‖transverse d p‖ ≤ u-c/2) :
    ∃ m : ℕ, m < ⌊c*W/2048⌋₊ ∧ u+c*m < ‖p‖ ∧ ‖p‖ ≤ u+c*(m+1) ∧
      ‖p‖ * sin (8*(m+1)/W) ≤ p 0 := by
  obtain ⟨a,ha,ham,hap⟩ := hcap
  have ha0 : ‖plane d a 0‖ = a := by simp [plane,norm_smul,Real.norm_of_nonneg ha]
  have htop := dist_triangle p (plane d a 0) 0
  simp only [dist_zero_right] at htop
  rw [ha0] at htop
  have hdiff : transverse d (p-plane d a 0) = transverse d p := by
    simp [transverse,plane,sub_smul]
  have hh := norm_axial_split d (p-plane d a 0)
  rw [hdiff] at hh
  rw [dist_eq_norm] at hap htop
  have hperp : ‖transverse d p‖ ≤ ‖p-plane d a 0‖ := by
    nlinarith [sq_nonneg ((p-plane d a 0) 0),norm_nonneg (p-plane d a 0),
      norm_nonneg (transverse d p)]
  exact elongation_shell_cover hc hc1 hW hu hx (norm_nonneg _) hρ (norm_axial_split d p)
    (hperp.trans hap) (by linarith) hkeep

/-- Points in an angular boundary strip that could be removed lie in the stated
base erasure at the first step. All later erasures miss the target cylinder. -/
theorem elongation_erosion {c W u ρ θ : ℝ} {m : ℕ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hW : 65536 ≤ c*W)
    (hu : W/2 ≤ u) (hm : (m:ℝ) < c*W/2048)
    (hρ : u+c*m-c/3 < ρ) (hρW : ρ ≤ W) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ (8*m+7)/W) :
    ρ*sin θ ≤ 8*m+7 ∧
    (m = 0 → u-c/2 < ρ*cos θ) ∧ (0 < m → W/2+c/2 < ρ*cos θ) := by
  have hw : 0 < W := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le hn]
  have hw' : 65536 ≤ W := by nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hw.le]
  have hnat : 0 ≤ (m:ℝ) := by positivity
  have hcm := mul_nonneg hc.le hnat
  have hρ0 : 0 ≤ ρ := by linarith
  have hθW := (le_div_iff₀ hw).mp hθ'
  have hθW' : W*θ ≤ 8*m+7 := by linarith
  have hsin := mul_le_mul_of_nonneg_left (sin_le hθ) hρ0
  have hsin' := mul_le_mul_of_nonneg_right hρW hθ
  refine ⟨by linarith,?_⟩
  have hcθ := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := θ)) hρ0
  have h2 : (W*θ)^2 ≤ (8*(m+1:ℝ))^2 :=
    sq_le_sq' (by linarith [mul_nonneg hw.le hθ]) (by linarith)
  have h3 := mul_nonneg (sub_nonneg.mpr hρW) (sq_nonneg θ)
  have h4 : W*(W*θ^2/2) ≤ 32*(m+1:ℝ)^2 := by nlinarith
  have hpre : W*(u+c*m-c/3-ρ*cos θ) < 32*(m+1:ℝ)^2 := by
    have h := mul_lt_mul_of_pos_left (show u+c*m-c/3-ρ*cos θ < W*θ^2/2 by nlinarith) hw
    linarith
  constructor
  · rintro rfl
    norm_num at hpre ⊢
    nlinarith
  · intro hm0
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm0.ne')
    have hm2 : (m+1:ℝ)^2 ≤ 4*(m:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (show 0 ≤ 3*(m:ℝ)+1 by positivity)]
    have hcW := mul_nonneg (by linarith : 0 ≤ c*W-2048*m) hnat
    have hcW' := mul_nonneg (show 0 ≤ c*W by positivity) (sub_nonneg.mpr hm1)
    by_contra! hle
    have hup := mul_nonneg hw.le (sub_nonneg.mpr hle)
    have hbase := mul_nonneg hw.le (sub_nonneg.mpr hu)
    nlinarith

end ExtendibilityPaper.SectionNine.Hairpin
