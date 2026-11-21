import ExtendibilityPaper.Geometry.RoundedLensVerticalStretch
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Smooth global radial dilation

A degree-zero smooth amplitude is switched off near the origin by the actual
monotone smooth transition. Positivity of the amplitude gives strictly
increasing radial profiles and an invertible derivative everywhere.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothRadial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coefficient (c : ℝ) (A : E → ℝ) (x : E) : ℝ :=
  c + Real.smoothTransition (4*‖x‖^2-1)*A x

def radialMap (c : ℝ) (A : E → ℝ) (x : E) : E := coefficient c A x • x

@[simp] theorem radialMap_zero (c : ℝ) (A : E → ℝ) : radialMap c A 0=0 := by
  simp [radialMap]

omit [InnerProductSpace ℝ E] in
theorem coefficient_small (c : ℝ) (A : E → ℝ) {x : E} (hx : ‖x‖≤1/2) :
    coefficient c A x=c := by
  have hsq : 4*‖x‖^2-1≤0 := by nlinarith [norm_nonneg x]
  simp [coefficient,Real.smoothTransition.zero_of_nonpos hsq]

omit [InnerProductSpace ℝ E] in
theorem coefficient_large (c : ℝ) (A : E → ℝ) {x : E} (hx : 1≤‖x‖) :
    coefficient c A x=c+A x := by
  have hsq : 1≤4*‖x‖^2-1 := by nlinarith
  simp [coefficient,Real.smoothTransition.one_of_one_le hsq]

omit [InnerProductSpace ℝ E] in
theorem coefficient_pos {c : ℝ} (hc : 0<c) {A : E → ℝ}
    (hA : ∀x≠0, 0≤A x) (x : E) : 0<coefficient c A x := by
  by_cases hx : x=0
  · subst x
    rw [coefficient_small c A (x:=0) (by simp)]
    exact hc
  · exact lt_of_lt_of_le hc (le_add_of_nonneg_right
      (mul_nonneg (Real.smoothTransition.nonneg _) (hA x hx)))

theorem contDiff_coefficient (c : ℝ) {A : E → ℝ}
    (hA : ∀x≠0, ContDiffAt ℝ ∞ A x) : ContDiff ℝ ∞ (coefficient c A) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:E) (by norm_num : (0:ℝ)<1/2)] with y hy
    exact coefficient_small c A (le_of_lt (by simpa using hy))
  · exact contDiffAt_const.add
      ((Real.smoothTransition.contDiffAt.comp x
        ((contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ)).sub contDiffAt_const)).mul (hA x hx))

theorem contDiff_radialMap (c : ℝ) {A : E → ℝ}
    (hA : ∀x≠0, ContDiffAt ℝ ∞ A x) : ContDiff ℝ ∞ (radialMap c A) :=
  (contDiff_coefficient c hA).smul contDiff_id

def profile (c a t : ℝ) : ℝ := (c+Real.smoothTransition (4*t^2-1)*a)*t

theorem profile_strictMonoOn {c a : ℝ} (hc : 0<c) (ha : 0≤a) :
    StrictMonoOn (profile c a) (Ici 0) := by
  intro s hs t ht hst
  change 0≤s at hs
  change 0≤t at ht
  have hχ := Real.smoothTransition.monotone (show 4*s^2-1≤4*t^2-1 by nlinarith)
  have hχs := Real.smoothTransition.nonneg (4*s^2-1)
  have hχt := Real.smoothTransition.nonneg (4*t^2-1)
  have hprod : Real.smoothTransition (4*s^2-1)*s ≤ Real.smoothTransition (4*t^2-1)*t :=
    mul_le_mul hχ hst.le hs hχt
  unfold profile
  nlinarith

theorem profile_continuous (c a : ℝ) : Continuous (profile c a) := by
  unfold profile
  fun_prop

theorem norm_radialMap {c : ℝ} (hc : 0<c) {A : E → ℝ}
    (hA : ∀x≠0, 0≤A x) (x : E) :
    ‖radialMap c A x‖=profile c (A x) ‖x‖ := by
  rw [radialMap,norm_smul,Real.norm_eq_abs,abs_of_pos (coefficient_pos hc hA x)]
  rfl

variable {c : ℝ} (hc : 0<c) {A : E → ℝ}
variable (hA : ∀x≠0, 0≤A x) (hhom : ∀(t:ℝ), 0<t → ∀x:E, A (t • x)=A x)

include hc hA hhom

theorem radialMap_injective : Function.Injective (radialMap c A) := by
  intro x y hxy
  have hcx := coefficient_pos hc hA x
  have hcy := coefficient_pos hc hA y
  have hdir : y=(coefficient c A x / coefficient c A y) • x := by
    apply (smul_right_injective E (ne_of_gt hcy))
    change coefficient c A y • y=coefficient c A y • ((coefficient c A x / coefficient c A y) • x)
    rw [smul_smul, show coefficient c A y*(coefficient c A x/coefficient c A y)=coefficient c A x by field_simp]
    exact hxy.symm
  have heA : A y=A x := by rw [hdir]; exact hhom _ (div_pos hcx hcy) x
  by_cases hx : x=0
  · subst x
    simpa using hdir.symm
  have hn : ‖x‖=‖y‖ := by
    apply (profile_strictMonoOn hc (hA x hx)).injOn (norm_nonneg _) (norm_nonneg _)
    simpa only [norm_radialMap hc hA,heA] using congrArg norm hxy
  have hec : coefficient c A x=coefficient c A y := by simp [coefficient,hn,heA]
  rw [radialMap,radialMap,←hec] at hxy
  exact smul_right_injective E (ne_of_gt hcx) hxy

theorem radialMap_surjective : Function.Surjective (radialMap c A) := by
  intro y
  by_cases hy : y=0
  · exact ⟨0,by simp [hy]⟩
  let u : E := ‖y‖⁻¹ • y
  have hny : 0<‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖u‖=1 := by simp [u,norm_smul,hny.ne']
  have hu0 : u≠0 := by intro h; simp [h] at hu
  have ha := hA u hu0
  let T : ℝ := ‖y‖/c
  have hT : 0<T := div_pos hny hc
  have hlo : profile c (A u) 0≤‖y‖ := by simp [profile]
  have hhi : ‖y‖≤profile c (A u) T := by
    have he : c*T=‖y‖ := by dsimp [T]; field_simp
    have hh := mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg (4*T^2-1)) ha) hT.le
    dsimp [profile]
    nlinarith
  obtain ⟨t,ht,hval⟩ := intermediate_value_Icc hT.le
    (profile_continuous c (A u)).continuousOn ⟨hlo,hhi⟩
  have htpos : 0<t := by
    apply lt_of_le_of_ne ht.1
    intro he
    subst t
    simp [profile] at hval
    exact hny.ne' hval.symm
  refine ⟨t • u,?_⟩
  have heA := hhom t htpos u
  have hnt : ‖t • u‖=t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos htpos,hu,mul_one]
  change coefficient c A (t • u) • (t • u)=y
  rw [coefficient,heA,hnt,smul_smul]
  change profile c (A u) t • u=y
  rw [hval]
  simp [u,smul_smul,hny.ne']

variable (hsmooth : ∀x≠0, ContDiffAt ℝ ∞ A x)
include hsmooth

omit hc in
/-- The directional coefficient has nonnegative derivative on each ray. -/
theorem coefficient_fderiv_self_nonneg (x : E) :
    0≤fderiv ℝ (coefficient c A) x x := by
  by_cases hx : x=0
  · simp [hx]
  let g : ℝ → ℝ := fun t => c+Real.smoothTransition (4*(max t 0*‖x‖)^2-1)*A x
  have hg : Monotone g := by
    intro s t hst
    have hst' : max s 0*‖x‖≤max t 0*‖x‖ := by gcongr
    have hs : 0≤max s 0*‖x‖ := mul_nonneg (le_max_right _ _) (norm_nonneg _)
    have ht : 0≤max t 0*‖x‖ := mul_nonneg (le_max_right _ _) (norm_nonneg _)
    have hχ := Real.smoothTransition.monotone (show
        4*(max s 0*‖x‖)^2-1≤4*(max t 0*‖x‖)^2-1 by nlinarith)
    have hh := mul_le_mul_of_nonneg_right hχ (hA x hx)
    dsimp [g]
    linarith
  have hd := ((contDiff_coefficient c hsmooth).differentiable (by simp) ((1:ℝ) • x)).hasFDerivAt.comp_hasDerivAt
    (1:ℝ) ((hasDerivAt_id (1:ℝ)).smul_const x)
  simp only [id_eq,one_smul] at hd
  have he : g =ᶠ[𝓝 (1:ℝ)] (fun t:ℝ => coefficient c A (t • x)) := by
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    dsimp [g,coefficient]
    rw [hhom t ht x,norm_smul,Real.norm_eq_abs,abs_of_pos ht,max_eq_left ht.le]
  exact (hd.congr_of_eventuallyEq he).nonneg_of_monotone hg

variable [FiniteDimensional ℝ E]

/-- A positive radial coefficient and its nonnegative radial derivative
make the actual rank-one perturbation of the derivative invertible. -/
theorem radialMap_fderiv_bijective (x : E) :
    Function.Bijective (fderiv ℝ (radialMap c A) x) := by
  let α := coefficient c A x
  let ℓ := fderiv ℝ (coefficient c A) x
  have hα : 0<α := coefficient_pos hc hA x
  have hℓ : 0≤ℓ x := coefficient_fderiv_self_nonneg hA hhom hsmooth x
  have hd := ((contDiff_coefficient c hsmooth).differentiable (by simp) x).hasFDerivAt.smul
    (hasFDerivAt_id x)
  have he (v:E) : fderiv ℝ (radialMap c A) x v=ℓ v • x+α • v := by
    change HasFDerivAt (radialMap c A) _ x at hd
    rw [hd.fderiv]
    simp only [add_apply,smul_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,id_eq]
    exact add_comm _ _
  have hi : Function.Injective (fderiv ℝ (radialMap c A) x) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change fderiv ℝ (radialMap c A) x v=0 at hv
    have hz := congrArg ℓ hv
    rw [he,map_add,map_smul,map_smul,map_zero] at hz
    change ℓ v*ℓ x+α*ℓ v=0 at hz
    have hzero : ℓ v=0 := by nlinarith
    rw [he,hzero,zero_smul,zero_add] at hv
    exact (smul_eq_zero.mp hv).resolve_left hα.ne'
  exact ⟨hi,(LinearMap.injective_iff_surjective (f:=(fderiv ℝ (radialMap c A) x).toLinearMap)).mp hi⟩


variable [CompleteSpace E]

def derivativeEquiv (x : E) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective (fderiv ℝ (radialMap c A) x).toLinearMap
    (radialMap_fderiv_bijective hc hA hhom hsmooth x)).toContinuousLinearEquivOfContinuous
      (fderiv ℝ (radialMap c A) x).continuous

def homeomorph : E ≃ₜ E :=
  (Equiv.ofBijective (radialMap c A)
    ⟨radialMap_injective hc hA hhom,radialMap_surjective hc hA hhom⟩).toHomeomorphOfContinuousOpen
    (contDiff_radialMap c hsmooth).continuous
    (isOpenMap_of_hasStrictFDerivAt_equiv (f' := derivativeEquiv hc hA hhom hsmooth)
      (fun x => (contDiff_radialMap c hsmooth).contDiffAt.hasStrictFDerivAt'
        ((contDiff_radialMap c hsmooth).differentiable (by simp) x).hasFDerivAt (by simp)))

theorem homeomorph_contDiff_symm : ContDiff ℝ ∞ (homeomorph hc hA hhom hsmooth).symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let e := homeomorph hc hA hhom hsmooth
  let D := derivativeEquiv hc hA hhom hsmooth (e.symm y)
  apply e.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := D) (by trivial)
  · exact ((contDiff_radialMap c hsmooth).differentiable (by simp) (e.symm y)).hasFDerivAt
  · exact (contDiff_radialMap c hsmooth).contDiffAt

/-- The actual radial map and its actual inverse are both smooth globally. -/
def diffeomorph : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞ where
  toEquiv := (homeomorph hc hA hhom hsmooth).toEquiv
  contMDiff_toFun := (contDiff_radialMap c hsmooth).contMDiff
  contMDiff_invFun := (homeomorph_contDiff_symm hc hA hhom hsmooth).contMDiff

@[simp] theorem diffeomorph_apply (x : E) :
    diffeomorph hc hA hhom hsmooth x=radialMap c A x := rfl

/-- Every point stays on its oriented ray, including the common origin. -/
theorem diffeomorph_ray (x : E) : ∃t:ℝ, 0<t ∧ diffeomorph hc hA hhom hsmooth x=t • x :=
  ⟨coefficient c A x,coefficient_pos hc hA x,rfl⟩

/-- All linear halfspaces through zero, including the equatorial hyperplane,
are preserved by the same global smooth map. -/
theorem diffeomorph_linear_nonneg_iff (ℓ : E →ₗ[ℝ] ℝ) (x : E) :
    0≤ℓ (diffeomorph hc hA hhom hsmooth x) ↔ 0≤ℓ x := by
  rw [diffeomorph_apply,radialMap,map_smul,smul_eq_mul]
  exact mul_nonneg_iff_of_pos_left (coefficient_pos hc hA x)

theorem diffeomorph_linear_zero_iff (ℓ : E →ₗ[ℝ] ℝ) (x : E) :
    ℓ (diffeomorph hc hA hhom hsmooth x)=0 ↔ ℓ x=0 := by
  rw [diffeomorph_apply,radialMap,map_smul,smul_eq_mul]
  exact mul_eq_zero_iff_left (coefficient_pos hc hA x).ne'

end ExtendibilityPaper.Geometry.SmoothRadial

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothRadial.contDiff_radialMap,
      ``ExtendibilityPaper.Geometry.SmoothRadial.radialMap_injective,
      ``ExtendibilityPaper.Geometry.SmoothRadial.radialMap_surjective,
      ``ExtendibilityPaper.Geometry.SmoothRadial.radialMap_fderiv_bijective,
      ``ExtendibilityPaper.Geometry.SmoothRadial.homeomorph_contDiff_symm,
      ``ExtendibilityPaper.Geometry.SmoothRadial.diffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothRadial.diffeomorph_ray,
      ``ExtendibilityPaper.Geometry.SmoothRadial.diffeomorph_linear_nonneg_iff,
      ``ExtendibilityPaper.Geometry.SmoothRadial.diffeomorph_linear_zero_iff] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
