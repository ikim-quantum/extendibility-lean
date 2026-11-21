import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.Bounded

/-! A universal C∞ one-sided flat profile and its genuine scaled derivatives.
These are analytic ingredients only; no geometric seam or host is assumed. -/
noncomputable section
open Set
open scoped ContDiff
namespace ExtendibilityPaper.Geometry.OneSidedFlatProfile

def profile : ℝ → ℝ := Real.smoothTransition

theorem contDiff_profile : ContDiff ℝ ∞ profile := Real.smoothTransition.contDiff

theorem profile_nonneg (s : ℝ) : 0≤profile s := Real.smoothTransition.nonneg s

theorem profile_le_one (s : ℝ) : profile s≤1 := Real.smoothTransition.le_one s

@[simp] theorem profile_zero_iff (s : ℝ) : profile s=0 ↔ s≤0 :=
  Real.smoothTransition.zero_iff_nonpos

theorem profile_pos {s : ℝ} (hs : 0<s) : 0<profile s := Real.smoothTransition.pos_of_pos hs

theorem profile_one {s : ℝ} (hs : 1≤s) : profile s=1 := Real.smoothTransition.one_of_one_le hs

theorem profile_monotone : Monotone profile := Real.smoothTransition.monotone

/-- The amplitude and horizontal length are scaled by the same positive a. -/
def scaled (a s : ℝ) : ℝ := a*profile (s/a)

theorem contDiff_scaled (a : ℝ) : ContDiff ℝ ∞ (scaled a) :=
  contDiff_const.mul (contDiff_profile.comp (contDiff_id.div_const a))

theorem scaled_nonneg {a : ℝ} (ha : 0<a) (s : ℝ) : 0≤scaled a s :=
  mul_nonneg ha.le (profile_nonneg _)

theorem scaled_le {a : ℝ} (ha : 0<a) (s : ℝ) : scaled a s≤a := by
  exact (mul_le_mul_of_nonneg_left (profile_le_one _) ha.le).trans_eq (mul_one a)

@[simp] theorem scaled_zero_iff {a : ℝ} (ha : 0<a) (s : ℝ) : scaled a s=0 ↔ s≤0 := by
  simp only [scaled,mul_eq_zero,ha.ne',false_or,profile_zero_iff ]
  simpa using (div_le_iff₀ ha : s/a≤0 ↔ s≤0*a)

theorem scaled_pos {a s : ℝ} (ha : 0<a) (hs : 0<s) : 0<scaled a s :=
  mul_pos ha (profile_pos (div_pos hs ha))

private theorem profile_deriv_smooth : ContDiff ℝ ∞ (deriv profile) := by
  simpa using contDiff_profile.iterate_deriv 1

/-- No derivative certificate is supplied: this is the chain rule for the
actual selected profile and actual rescaling. -/
theorem deriv_scaled {a : ℝ} (ha : 0<a) (s : ℝ) :
    deriv (scaled a) s=deriv profile (s/a) := by
  have hd := (((contDiff_profile.differentiable (by simp)).differentiableAt.hasDerivAt).comp s
    ((hasDerivAt_id s).div_const a)).const_mul a
  have he : a*(deriv profile (s/a)*(1/a))=deriv profile (s/a) := by field_simp
  change HasDerivAt (scaled a) (a*(deriv profile (s/a)*(1/a))) s at hd
  rw [he] at hd
  exact hd.deriv

theorem deriv_deriv_scaled {a : ℝ} (ha : 0<a) (s : ℝ) :
    deriv (deriv (scaled a)) s=deriv (deriv profile) (s/a)/a := by
  have he : deriv (scaled a)=(fun x => deriv profile (x/a)) := funext (deriv_scaled ha)
  rw [he]
  have hd := ((profile_deriv_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).comp s
    ((hasDerivAt_id s).div_const a)
  simpa only [mul_one_div,Function.comp_def,id_eq] using hd.deriv

/-- On each fixed normalized compact window, the first derivative has a
uniform bound and the second has the expected reciprocal-length bound.
The constant is chosen before the scale a and the evaluation point s. -/
theorem exists_scaled_derivative_bounds (W : ℝ) :
    ∃ K : ℝ, 0<K ∧ ∀ a : ℝ, 0<a → ∀ s : ℝ, |s|≤a*W →
      |deriv (scaled a) s|≤K ∧ |deriv (deriv (scaled a)) s|≤K/a := by
  have h2 : ContDiff ℝ ∞ (deriv (deriv profile)) := by
    simpa using contDiff_profile.iterate_deriv 2
  obtain ⟨K1,hK1⟩ := (isCompact_Icc : IsCompact (Icc (-W) W)).exists_bound_of_continuousOn
    profile_deriv_smooth.continuous.continuousOn
  obtain ⟨K2,hK2⟩ := (isCompact_Icc : IsCompact (Icc (-W) W)).exists_bound_of_continuousOn
    h2.continuous.continuousOn
  refine ⟨max 1 (max K1 K2),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro a ha s hs
  have hx : s/a∈Icc (-W) W := by
    constructor
    · apply (le_div_iff₀ ha).mpr
      nlinarith [(abs_le.mp hs).1]
    · apply (div_le_iff₀ ha).mpr
      nlinarith [(abs_le.mp hs).2]
  rw [deriv_scaled ha,deriv_deriv_scaled ha]
  constructor
  · have hh : |deriv profile (s/a)|≤K1 := by simpa only [Real.norm_eq_abs] using hK1 _ hx
    exact hh.trans ((le_max_left K1 K2).trans (le_max_right _ _))
  · rw [abs_div,abs_of_pos ha]
    apply div_le_div_of_nonneg_right _ ha.le
    have hh : |deriv (deriv profile) (s/a)|≤K2 := by simpa only [Real.norm_eq_abs] using hK2 _ hx
    exact hh.trans ((le_max_right K1 K2).trans (le_max_right _ _))

/-- Both actual derivatives vanish on either constant open halfline. -/
theorem profile_derivatives_zero_outside {s : ℝ} (hs : s<0 ∨ 1<s) :
    deriv profile s=0 ∧ deriv (deriv profile) s=0 := by
  rcases hs with hs | hs
  · have he : EqOn profile (fun _ : ℝ => (0:ℝ)) (Iio 0) :=
      fun x hx => (profile_zero_iff x).mpr hx.le
    have hd := he.deriv isOpen_Iio
    have hdd := hd.deriv isOpen_Iio
    exact ⟨by simpa using hd hs,by simpa using hdd hs⟩
  · have he : EqOn profile (fun _ : ℝ => (1:ℝ)) (Ioi 1) :=
      fun x hx => profile_one hx.le
    have hd := he.deriv isOpen_Ioi
    have hdd := hd.deriv isOpen_Ioi
    exact ⟨by simpa using hd hs,by simpa using hdd hs⟩

/-- A single universal bound valid at every point and every positive scale.
The boundary points of the constant regions are included by the compact
window estimate, so no one-sided derivative assumption is needed. -/
theorem exists_global_scaled_derivative_bounds :
    ∃ K : ℝ, 0<K ∧ ∀ a : ℝ, 0<a → ∀ s : ℝ,
      |deriv (scaled a) s|≤K ∧ |deriv (deriv (scaled a)) s|≤K/a := by
  obtain ⟨K,hK,hbound⟩ := exists_scaled_derivative_bounds 1
  refine ⟨K,hK,?_⟩
  intro a ha s
  by_cases hs : s<0
  · obtain ⟨h1,h2⟩ := profile_derivatives_zero_outside (s := s/a)
      (Or.inl (div_neg_of_neg_of_pos hs ha))
    rw [deriv_scaled ha,deriv_deriv_scaled ha,h1,h2,abs_zero,zero_div,abs_zero]
    exact ⟨hK.le,(div_pos hK ha).le⟩
  · by_cases has : a<s
    · obtain ⟨h1,h2⟩ := profile_derivatives_zero_outside (s := s/a)
        (Or.inr ((one_lt_div ha).mpr has))
      rw [deriv_scaled ha,deriv_deriv_scaled ha,h1,h2,abs_zero,zero_div,abs_zero]
      exact ⟨hK.le,(div_pos hK ha).le⟩
    · apply hbound a ha s
      rw [abs_of_nonneg (le_of_not_gt hs),mul_one]
      exact le_of_not_gt has

end ExtendibilityPaper.Geometry.OneSidedFlatProfile

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.OneSidedFlatProfile.contDiff_profile,
      ``ExtendibilityPaper.Geometry.OneSidedFlatProfile.profile_zero_iff,
      ``ExtendibilityPaper.Geometry.OneSidedFlatProfile.profile_pos,
      ``ExtendibilityPaper.Geometry.OneSidedFlatProfile.contDiff_scaled,
      ``ExtendibilityPaper.Geometry.OneSidedFlatProfile.deriv_scaled,
      ``ExtendibilityPaper.Geometry.OneSidedFlatProfile.deriv_deriv_scaled,
      ``ExtendibilityPaper.Geometry.OneSidedFlatProfile.exists_scaled_derivative_bounds,
      ``ExtendibilityPaper.Geometry.OneSidedFlatProfile.profile_derivatives_zero_outside,
      ``ExtendibilityPaper.Geometry.OneSidedFlatProfile.exists_global_scaled_derivative_bounds] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
