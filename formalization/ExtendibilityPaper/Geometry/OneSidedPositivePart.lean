import ExtendibilityPaper.Geometry.OneSidedFlatProfile

/-! A genuine smooth one-sided approximation to the positive part, equal
to the identity beyond the transition width, with global scaled bounds. -/
noncomputable section
open scoped ContDiff
namespace ExtendibilityPaper.Geometry.OneSidedPositivePart
open OneSidedFlatProfile

def cutoff (δ t : ℝ) : ℝ := t*profile (t/δ)

theorem contDiff_cutoff (δ : ℝ) : ContDiff ℝ ∞ (cutoff δ) :=
  contDiff_id.mul (contDiff_profile.comp (contDiff_id.div_const δ))

theorem cutoff_zero {δ t : ℝ} (hδ : 0<δ) (ht : t≤0) : cutoff δ t=0 := by
  unfold cutoff
  rw [(profile_zero_iff _).mpr ((div_le_iff₀ hδ).mpr (by simpa using ht)),mul_zero]

theorem cutoff_eq {δ t : ℝ} (hδ : 0<δ) (ht : δ≤t) : cutoff δ t=t := by
  unfold cutoff
  rw [profile_one ((le_div_iff₀ hδ).mpr (by simpa using ht)),mul_one]

theorem cutoff_nonneg {δ : ℝ} (hδ : 0<δ) (t : ℝ) : 0≤cutoff δ t := by
  by_cases ht : t≤0
  · rw [cutoff_zero hδ ht]
  · exact mul_nonneg (le_of_not_ge ht) (profile_nonneg _)

theorem cutoff_pos {δ t : ℝ} (hδ : 0<δ) (ht : 0<t) : 0<cutoff δ t :=
  mul_pos ht (profile_pos (div_pos ht hδ))

theorem cutoff_error {δ : ℝ} (hδ : 0<δ) (t : ℝ) :
    0≤max 0 t-cutoff δ t ∧ max 0 t-cutoff δ t≤δ := by
  by_cases ht : t≤0
  · rw [cutoff_zero hδ ht,max_eq_left ht,sub_self]
    exact ⟨le_rfl,hδ.le⟩
  · have ht0 : 0≤t := le_of_not_ge ht
    rw [max_eq_right ht0]
    by_cases hdt : δ≤t
    · rw [cutoff_eq hδ hdt,sub_self]
      exact ⟨le_rfl,hδ.le⟩
    · have h1 := mul_le_mul_of_nonneg_left (profile_le_one (t/δ)) ht0
      have h0 := cutoff_nonneg hδ t
      change 0≤t-cutoff δ t ∧ t-cutoff δ t≤δ
      change cutoff δ t≤t*1 at h1
      constructor <;> linarith

private theorem deriv_profile_smooth : ContDiff ℝ ∞ (deriv profile) := by
  simpa using contDiff_profile.iterate_deriv 1

theorem deriv_cutoff {δ : ℝ} (_hδ : 0<δ) (t : ℝ) :
    deriv (cutoff δ) t=profile (t/δ)+(t/δ)*deriv profile (t/δ) := by
  have hd := (hasDerivAt_id t).mul
    (((contDiff_profile.differentiable (by simp)).differentiableAt.hasDerivAt).comp t
      ((hasDerivAt_id t).div_const δ))
  change HasDerivAt (cutoff δ) (1*profile (t/δ)+t*(deriv profile (t/δ)*(1/δ))) t at hd
  rw [hd.deriv]
  ring

theorem deriv_deriv_cutoff {δ : ℝ} (hδ : 0<δ) (t : ℝ) :
    deriv (deriv (cutoff δ)) t=
      (2*deriv profile (t/δ)+(t/δ)*deriv (deriv profile) (t/δ))/δ := by
  have he : deriv (cutoff δ)=(fun x => profile (x/δ)+(x/δ)*deriv profile (x/δ)) :=
    funext (deriv_cutoff hδ)
  rw [he]
  have hdiv := (hasDerivAt_id t).div_const δ
  have hp := ((contDiff_profile.differentiable (by simp)).differentiableAt.hasDerivAt).comp t hdiv
  have hdp := ((deriv_profile_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).comp t hdiv
  have hd := hp.add (hdiv.mul hdp)
  change HasDerivAt (fun x => profile (x/δ)+(x/δ)*deriv profile (x/δ))
    (deriv profile (t/δ)*(1/δ)+
      (1/δ*deriv profile (t/δ)+(t/δ)*(deriv (deriv profile) (t/δ)*(1/δ)))) t at hd
  rw [hd.deriv]
  ring

/-- One constant precedes every transition width and point. -/
theorem exists_global_derivative_bounds :
    ∃ K : ℝ, 0<K ∧ ∀ δ : ℝ, 0<δ → ∀ t : ℝ,
      |deriv (cutoff δ) t|≤K ∧ |deriv (deriv (cutoff δ)) t|≤K/δ := by
  obtain ⟨B,hB,hbound⟩ := exists_global_scaled_derivative_bounds
  have hb (u : ℝ) : |deriv profile u|≤B ∧ |deriv (deriv profile) u|≤B := by
    have hh := hbound 1 (by norm_num) u
    rw [deriv_scaled (by norm_num : (0:ℝ)<1),deriv_deriv_scaled (by norm_num : (0:ℝ)<1)] at hh
    simpa using hh
  have hw (u : ℝ) : |u*deriv profile u|≤B ∧ |u*deriv (deriv profile) u|≤B := by
    by_cases hout : u<0 ∨ 1<u
    · obtain ⟨h1,h2⟩ := profile_derivatives_zero_outside hout
      simp only [h1,h2,mul_zero,abs_zero]
      exact ⟨hB.le,hB.le⟩
    · have hu : |u|≤1 := by
        push Not at hout
        rw [abs_of_nonneg hout.1]
        exact hout.2
      rw [abs_mul,abs_mul]
      exact ⟨(mul_le_of_le_one_left (abs_nonneg _) hu).trans (hb u).1,
        (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hb u).2⟩
  refine ⟨1+3*B,by linarith,?_⟩
  intro δ hδ t
  rw [deriv_cutoff hδ,deriv_deriv_cutoff hδ]
  constructor
  · have h1 := abs_add_le (profile (t/δ)) ((t/δ)*deriv profile (t/δ))
    rw [abs_of_nonneg (profile_nonneg _)] at h1
    linarith [(profile_le_one (t/δ)),(hw (t/δ)).1]
  · rw [abs_div,abs_of_pos hδ]
    apply div_le_div_of_nonneg_right _ hδ.le
    have h1 := abs_add_le (2*deriv profile (t/δ)) ((t/δ)*deriv (deriv profile) (t/δ))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h1
    linarith [(hb (t/δ)).1,(hw (t/δ)).2]

end ExtendibilityPaper.Geometry.OneSidedPositivePart

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.OneSidedPositivePart.contDiff_cutoff,
      ``ExtendibilityPaper.Geometry.OneSidedPositivePart.cutoff_zero,
      ``ExtendibilityPaper.Geometry.OneSidedPositivePart.cutoff_eq,
      ``ExtendibilityPaper.Geometry.OneSidedPositivePart.cutoff_error,
      ``ExtendibilityPaper.Geometry.OneSidedPositivePart.deriv_cutoff,
      ``ExtendibilityPaper.Geometry.OneSidedPositivePart.deriv_deriv_cutoff,
      ``ExtendibilityPaper.Geometry.OneSidedPositivePart.exists_global_derivative_bounds] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
