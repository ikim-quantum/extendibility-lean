import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Arm profile and retraction-strip estimates of Lemma 9.9, in units
r₁ = 1. The profile is smooth and its two derivative bounds hold uniformly
over all positions of the bend. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Set Real Filter Metric
open scoped Topology ContDiff

def stripStart (w len : ℝ) := len - 3*w/16

/-- χ(x)=step(8x/w−10) and h(t)=step(2t−1/2) have exactly the two
specified plateau intervals. p is the (fixed) reciprocal step fraction. -/
def arm (w p c len x : ℝ) :=
  w/2 - c/2 * smoothTransition ((8/w)*x - 10) -
    c/2 * smoothTransition ((2*p/w)*(x-stripStart w len) - 1/2)

theorem smooth (w p c len : ℝ) : ContDiff ℝ ∞ (arm w p c len) := by
  unfold arm
  fun_prop

theorem bounds {w p c len x : ℝ} (hc : 0 ≤ c) :
    w/2-c ≤ arm w p c len x ∧ arm w p c len x ≤ w/2 := by
  dsimp only [arm]
  have h₁ := smoothTransition.nonneg ((8/w)*x-10)
  have h₂ := smoothTransition.le_one ((8/w)*x-10)
  have h₃ := smoothTransition.nonneg ((2*p/w)*(x-stripStart w len)-1/2)
  have h₄ := smoothTransition.le_one ((2*p/w)*(x-stripStart w len)-1/2)
  constructor <;> nlinarith [mul_nonneg hc h₁,mul_nonneg hc h₃,
    mul_nonneg hc (sub_nonneg.mpr h₂), mul_nonneg hc (sub_nonneg.mpr h₄)]

theorem shrink {w p c len x : ℝ} (hw : 0 < w) (hp : 0 < p) (hc : 0 ≤ c) :
    arm w p c (len-w/p) x ≤ arm w p c len x := by
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply smoothTransition.monotone
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp [stripStart]
  linarith [div_pos hw hp]

/-- Across the entire possible first-step erosion strip the old radius is
w/2−c/2 and the new radius w/2−c. The lost depth c/3 fits in the gap. -/
theorem erosion_strip {w p c len x : ℝ} (hw : 0 < w) (hp : 0 < p) (hc : 0 < c)
    (hlen : 3*w ≤ len) (hτ : 28*p ≤ w) (hx : stripStart w len ≤ x) (hx' : x ≤ stripStart w len + 7) :
    arm w p c len x = w/2-c/2 ∧ arm w p c (len-w/p) x = w/2-c ∧
      arm w p c (len-w/p) x < arm w p c len x - c/3 := by
  have hχ : 1 ≤ (8/w)*x-10 := by
    have hh : 11*w ≤ 8*x := by dsimp [stripStart] at hx; linarith
    have hxw : (8/w)*x = (8*x)/w := by ring
    rw [hxw]; linarith [(le_div_iff₀ hw).mpr hh]
  have hlo : (2*p/w)*(x-stripStart w len)-1/2 ≤ 0 := by
    have hh : 2*p*(x-stripStart w len) ≤ w/2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hx')]
    have ht : (2*p/w)*(x-stripStart w len) = (2*p*(x-stripStart w len))/w := by ring
    rw [ht]; linarith [(div_le_iff₀ hw).mpr (show 2*p*(x-stripStart w len) ≤ 1/2*w by linarith)]
  have hhi : 1 ≤ (2*p/w)*(x-stripStart w (len-w/p))-1/2 := by
    have hh : (2*p/w)*(x-stripStart w (len-w/p)) = (2*p/w)*(x-stripStart w len)+2 := by
      unfold stripStart; field_simp; ring
    rw [hh]; linarith [mul_nonneg (show 0 ≤ 2*p/w by positivity) (sub_nonneg.mpr hx)]
  simp only [arm,smoothTransition.one_of_one_le hχ,smoothTransition.zero_of_nonpos hlo,
    smoothTransition.one_of_one_le hhi,mul_one,mul_zero,sub_zero]
  exact ⟨trivial,by ring,by linarith⟩

theorem step_derivative_bounds : ∃ K : ℝ, 0 < K ∧ ∀ x,
    |deriv smoothTransition x| ≤ K ∧ |deriv (deriv smoothTransition) x| ≤ K := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hd : ContDiff ℝ ∞ (deriv smoothTransition) := (contDiff_infty_iff_deriv.mp hs).2
  have hdd : ContDiff ℝ ∞ (deriv (deriv smoothTransition)) := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨b,hb,hb'⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).image hd.continuous).isBounded.exists_pos_norm_le
  obtain ⟨e,he,he'⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).image hdd.continuous).isBounded.exists_pos_norm_le
  refine ⟨max b e, lt_of_lt_of_le hb (le_max_left _ _), ?_⟩
  intro x
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · exact ⟨(hb' _ ⟨x,hx,rfl⟩).trans (le_max_left _ _), (he' _ ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩
  have flat : ∃ k : ℝ, smoothTransition =ᶠ[𝓝 x] fun _ => k := by
    rcases lt_or_ge x 0 with h | h
    · exact ⟨0,(gt_mem_nhds h).mono fun z hz => smoothTransition.zero_of_nonpos hz.le⟩
    · have h' : 1 < x := lt_of_not_ge fun h'' => hx ⟨h,h''⟩
      exact ⟨1,(lt_mem_nhds h').mono fun z hz => smoothTransition.one_of_one_le hz.le⟩
  obtain ⟨k,hk⟩ := flat
  have h₁ := hk.deriv_eq
  have h₂ := hk.deriv.deriv_eq
  simp only [deriv_const'] at h₁ h₂
  rw [h₁,h₂,abs_zero]
  exact ⟨hb.le.trans (le_max_left _ _),he.le.trans (le_max_right _ _)⟩

private def slope (w p c len x : ℝ) :=
  -(c/2) * (deriv smoothTransition ((8/w)*x-10)*(8/w)) -
    (c/2) * (deriv smoothTransition ((2*p/w)*(x-stripStart w len)-1/2)*(2*p/w))

private def second (w p c len x : ℝ) :=
  -(c/2) * (deriv (deriv smoothTransition) ((8/w)*x-10)*(8/w)^2) -
    (c/2) * (deriv (deriv smoothTransition) ((2*p/w)*(x-stripStart w len)-1/2)*(2*p/w)^2)

private theorem derivatives (w p c len : ℝ) :
    deriv (arm w p c len) = slope w p c len ∧ deriv (slope w p c len) = second w p c len := by
  let f := smoothTransition
  have hd : Differentiable ℝ f := (contDiff_infty_iff_deriv.mp smoothTransition.contDiff).1
  have hdd : Differentiable ℝ (deriv f) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp smoothTransition.contDiff).2).1
  let a := 8/w
  let b := 2*p/w
  have h₁ (x : ℝ) : HasDerivAt (fun y => a*y-10) a x := by
    convert ((hasDerivAt_id x).const_mul a).sub_const 10 using 1 <;> simp
  have h₂ (x : ℝ) : HasDerivAt (fun y => b*(y-stripStart w len)-1/2) b x := by
    convert (((hasDerivAt_id x).sub_const (stripStart w len)).const_mul b).sub_const (1/2) using 1 <;> simp
  constructor
  · funext x
    have h := (((hasDerivAt_const x (w/2)).sub (((hd _).hasDerivAt.comp x (h₁ x)).const_mul (c/2))).sub
      (((hd _).hasDerivAt.comp x (h₂ x)).const_mul (c/2))).deriv
    convert h using 1 <;> first | rfl | (dsimp [slope,f,a,b]; ring)
  · funext x
    have h := (((((hdd _).hasDerivAt.comp x (h₁ x)).mul_const a).const_mul (-(c/2))).sub
      ((((hdd _).hasDerivAt.comp x (h₂ x)).mul_const b).const_mul (c/2))).deriv
    convert h using 1 <;> first | rfl | (dsimp [second,f,a,b]; ring)

private theorem two_terms {k h A B a b x y : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : |x| ≤ k) (hB : |y| ≤ k) (heA : A = h*(x*a)) (heB : B = h*(y*b)) :
    |-A-B| ≤ h*k*(a+b) := by
  calc
    |-A-B| = |A+B| := by rw [show -A-B = -(A+B) by ring, abs_neg]
    _ ≤ |A|+|B| := abs_add_le _ _
    _ ≤ h*(k*a) + h*(k*b) := by
      rw [heA,heB]
      simp only [abs_mul,abs_of_nonneg hh,abs_of_nonneg ha,abs_of_nonneg hb]
      gcongr
    _ = _ := by ring

/-- For every fixed p and growth constant c, all sufficiently wide arms
meet both derivative estimates of Eq. (profile_cond), uniformly in len. -/
theorem uniform_derivative_bounds {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    ∃ w₀ : ℝ, ∀ w ≥ w₀, ∀ len x, |deriv (arm w p c len) x| ≤ Real.sqrt (c/w) ∧
      |deriv (deriv (arm w p c len)) x| ≤ 1/w := by
  obtain ⟨K,hK,h⟩ := step_derivative_bounds
  let A := (c/2)*K*(8+2*p)
  let B := (c/2)*K*(64+4*p^2)
  refine ⟨max 1 (max (A^2/c) B),?_⟩
  intro w hw len x
  have hw' : 0 < w := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hw)
  have hA : A^2 ≤ c*w := by
    have hlow := (le_max_left (A^2/c) B).trans ((le_max_right _ _).trans hw)
    simpa [mul_comm] using (div_le_iff₀ hc).mp hlow
  have hB : B ≤ w := (le_max_right _ B).trans ((le_max_right _ _).trans hw)
  let t := (8/w)*x-10
  let z := (2*p/w)*(x-stripStart w len)-1/2
  rw [(derivatives w p c len).1,(derivatives w p c len).2]
  have h₁ : |slope w p c len x| ≤ A / w := by
    have ht := two_terms (h := c/2) (a := 8/w) (b := 2*p/w) (by positivity)
      (by positivity) (by positivity) (h t).1 (h z).1 rfl rfl
    dsimp [slope,A,t,z] at *
    convert ht using 1 <;> ring
  have h₂ : |second w p c len x| ≤ B / w^2 := by
    have ht := two_terms (h := c/2) (a := (8/w)^2) (b := (2*p/w)^2) (by positivity)
      (by positivity) (by positivity) (h t).2 (h z).2 rfl rfl
    dsimp [second,B,t,z] at *
    convert ht using 1 <;> ring
  refine ⟨h₁.trans ?_,h₂.trans ?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos hw') hw']
    nlinarith [mul_le_mul_of_nonneg_right hA hw'.le]
  · rw [div_le_div_iff₀ (sq_pos_of_pos hw') hw']
    nlinarith [mul_le_mul_of_nonneg_right hB hw'.le]

/-- Number of local growth layers needed in one shortening pass, in units r₁ = 1. -/
def layerCount (w p c : ℝ) : ℕ := ⌈2*(w/p)/c⌉₊

/-- Quantitative separation between the removal strips and the entire shortest
segment covering a point of the translated bend. -/
theorem layer_separation {w p c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hp : 256 ≤ p*c) (hw : 1024 ≤ w) (len : ℝ) :
    2*(w/p) ≤ c*(layerCount w p c : ℝ) ∧
    (layerCount w p c : ℝ) ≤ w/128+1 ∧
    stripStart w len + 8*(layerCount w p c : ℝ) + 7 + c/3 < len-3*(w/p) := by
  have hp' : 0 < p := lt_of_not_ge fun hn => by nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hc.le]
  have hlarge : 256 ≤ p := by nlinarith [mul_nonneg hp'.le (sub_nonneg.mpr hc')]
  have hw' : 0 < w := by linarith
  have hτ : w/p ≤ w/256 := (div_le_div_iff₀ hp' (by norm_num)).mpr
    (by nlinarith [mul_nonneg hw'.le (sub_nonneg.mpr hlarge)])
  have hm := Nat.le_ceil (2*(w/p)/c)
  have hm' := Nat.ceil_lt_add_one (show 0 ≤ 2*(w/p)/c by positivity)
  have hq : 2*(w/p)/c ≤ w/128 := by
    rw [show 2*(w/p) = 2*w/p by ring, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hw'.le (sub_nonneg.mpr hp)]
  change 2*(w/p) ≤ c*↑⌈2*(w/p)/c⌉₊ ∧ _
  refine ⟨by simpa [mul_comm] using (div_le_iff₀ hc).mp hm, ?_⟩
  unfold layerCount stripStart
  constructor <;> linarith

/-- Consecutive passes land at the prescribed terminal bend position exactly. -/
theorem terminal_length (n p : ℕ) (hn : 2 ≤ n) (hp : 0 < p) (w : ℝ) :
    ((n:ℝ)+1)*w - (((n-2)*p : ℕ):ℝ)*(w/p) = 3*w := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Nat.cast_mul,Nat.cast_sub hn]
  push_cast
  field_simp
  ring

end ExtendibilityPaper.SectionNine.Retraction
