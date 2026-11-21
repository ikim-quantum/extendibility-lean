import ExtendibilityPaper.Geometry.PositiveLevelCrossing
import ExtendibilityPaper.Geometry.UniqueLevelOrder
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The actual radial boundary of a smooth transverse sublevel

Compactness, a strictly negative value at the origin, and positive radial
derivative on the zero level construct the unique positive boundary point
on every ray. Convexity and a preselected radial parametrization are not
assumptions. Smoothness of the radius follows from the implicit function
theorem and the proved global uniqueness.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff
namespace ExtendibilityPaper.Geometry.SmoothStarRadialBoundary
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
  (hcompact : IsCompact {x | f x≤0}) (hzero : f 0<0)
  (hrad : ∀ x, f x=0 → 0<fderiv ℝ f x x)

include hcompact in
private theorem exists_large_ray_parameter {v : E} (hv : v≠0) (a : ℝ) :
    ∃ T : ℝ, 0<T ∧ a≤T ∧ 0<f (T • v) := by
  obtain ⟨B,hB,hbound⟩ := hcompact.isBounded.exists_pos_norm_le
  let T := max (a+1) ((B+1)/‖v‖)
  have hvn : 0<‖v‖ := norm_pos_iff.mpr hv
  have hT : 0<T := lt_of_lt_of_le (div_pos (by linarith) hvn) (le_max_right _ _)
  refine ⟨T,hT,by dsimp [T]; linarith [le_max_left (a+1) ((B+1)/‖v‖)],?_⟩
  by_contra hn
  have hh := hbound (T • v) (le_of_not_gt hn)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hT] at hh
  have hTb : B+1≤T*‖v‖ := (div_le_iff₀ hvn).mp (le_max_right _ _)
  linarith

include hf in
private theorem hasDerivAt_ray (v : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f (u • v)) (fderiv ℝ f (t • v) v) t := by
  simpa only [Function.comp_def,id_eq,one_smul] using
    ((hf.differentiable (by simp) (t • v)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const v))

include hzero hrad in
private theorem radial_crossing_pos {v : E} {t : ℝ} (ht : 0≤t) (he : f (t • v)=0) :
    0<fderiv ℝ f (t • v) v := by
  have ht0 : 0<t := lt_of_le_of_ne ht (by intro h; subst t; exact hzero.ne (by simpa using he))
  have hh := hrad (t • v) he
  rw [map_smul] at hh
  exact (mul_pos_iff_of_pos_left ht0).mp hh

include hf hzero hrad in
/-- Positive crossings can occur at most once, with no monotonicity premise. -/
theorem positive_radius_unique {v : E} {s t : ℝ}
    (hs : 0<s) (ht : 0<t) (hfs : f (s • v)=0) (hft : f (t • v)=0) : s=t := by
  let b := max s t
  apply PositiveLevelCrossing.eq_of_deriv_pos_at_level
    ((hf.continuous.comp (continuous_id.smul continuous_const)).continuousOn)
    (fun u _ => hasDerivAt_ray hf v u)
    (fun _ hu he => radial_crossing_pos hzero hrad hu.1 he)
    (a:=0) (b:=b) (w:=0)
    ⟨hs.le,le_max_left _ _⟩ ⟨ht.le,le_max_right _ _⟩ hfs hft

include hf hcompact hzero hrad in
/-- Every nonzero direction has one actual positive radial zero. -/
theorem existsUnique_positive_radius {v : E} (hv : v≠0) :
    ∃! t : ℝ, 0<t ∧ f (t • v)=0 := by
  obtain ⟨T,hT,_,hfT⟩ := exists_large_ray_parameter hcompact hv 0
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hT.le
    (hf.continuous.comp (continuous_id.smul continuous_const)).continuousOn
    (show 0∈Icc (f ((0:ℝ) • v)) (f (T • v)) by simpa using ⟨hzero.le,hfT.le⟩)
  have ht0 : 0<t := lt_of_le_of_ne ht.1 (by intro h; subst t; exact hzero.ne (by simpa using he))
  refine ⟨t,⟨ht0,he⟩,?_⟩
  intro s hs
  exact positive_radius_unique hf hzero hrad hs.1 ht0 hs.2 he

/-- The radius is specified by the actual unique radial crossing. -/
def radius (v : E) : ℝ := by
  classical
  exact if hv : v=0 then 0 else (existsUnique_positive_radius hf hcompact hzero hrad hv).choose

theorem radius_pos {v : E} (hv : v≠0) : 0<radius hf hcompact hzero hrad v := by
  rw [radius,dite_eq_right hv]
  exact (existsUnique_positive_radius hf hcompact hzero hrad hv).choose_spec.1.1

theorem radius_mem_level {v : E} (hv : v≠0) :
    f (radius hf hcompact hzero hrad v • v)=0 := by
  rw [radius,dite_eq_right hv]
  exact (existsUnique_positive_radius hf hcompact hzero hrad hv).choose_spec.1.2

theorem radius_unique {v : E} {t : ℝ} (hv : v≠0) (ht : 0<t)
    (he : f (t • v)=0) : t=radius hf hcompact hzero hrad v :=
  positive_radius_unique hf hzero hrad ht (radius_pos hf hcompact hzero hrad hv)
    he (radius_mem_level hf hcompact hzero hrad hv)

theorem ray_mem_sublevel_iff {v : E} (hv : v≠0) {t : ℝ} (ht : 0≤t) :
    f (t • v)≤0 ↔ t≤radius hf hcompact hzero hrad v := by
  obtain ⟨T,hT,hcap,hfT⟩ := exists_large_ray_parameter hcompact hv
    (max t (radius hf hcompact hzero hrad v))
  exact (compare_of_unique_level
    (hf.continuous.comp (continuous_id.smul continuous_const)).continuousOn
    (by simpa using hzero) hfT
    ⟨(radius_pos hf hcompact hzero hrad hv).le,(le_max_right _ _).trans hcap⟩
    (radius_mem_level hf hcompact hzero hrad hv)
    (fun s hs he => radius_unique hf hcompact hzero hrad hv
      (lt_of_le_of_ne hs.1 (by intro h; subst s; exact hzero.ne (by simpa using he))) he)
    ⟨ht,(le_max_left _ _).trans hcap⟩).1

theorem radius_smul {c : ℝ} (hc : 0<c) (v : E) :
    radius hf hcompact hzero hrad (c • v)=c⁻¹*radius hf hcompact hzero hrad v := by
  by_cases hv : v=0
  · simp [hv,radius]
  have hcv : c • v≠0 := smul_ne_zero hc.ne' hv
  apply (radius_unique hf hcompact hzero hrad hcv
    (mul_pos (inv_pos.mpr hc) (radius_pos hf hcompact hzero hrad hv)) ?_).symm
  rw [smul_smul,mul_assoc, mul_comm (radius hf hcompact hzero hrad v) c,
    ← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  exact radius_mem_level hf hcompact hzero hrad hv

variable [CompleteSpace E]

/-- Local implicit solutions agree with the globally unique radial zero. -/
theorem contDiffAt_radius {v : E} (hv : v≠0) :
    ContDiffAt ℝ ∞ (radius hf hcompact hzero hrad) v := by
  let r := radius hf hcompact hzero hrad v
  have hr : 0<r := radius_pos hf hcompact hzero hrad hv
  let F : E×ℝ → ℝ := fun p => f (p.2 • p.1)
  let p₀ : E×ℝ := (v,r)
  have hF : ContDiffAt ℝ ∞ F p₀ :=
    hf.contDiffAt.comp p₀ (contDiffAt_snd.smul contDiffAt_fst)
  have hlevel : F p₀=0 := radius_mem_level hf hcompact hzero hrad hv
  let c := fderiv ℝ f (r • v) v
  have hc : 0<c := radial_crossing_pos hzero hrad hr.le hlevel
  have hFd : fderiv ℝ F p₀ ∘L ContinuousLinearMap.inr ℝ E ℝ =
      c • ContinuousLinearMap.id ℝ ℝ := by
    have hd := (hf.differentiable (by simp) (r • v)).hasFDerivAt.comp p₀
      (((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt (x:=p₀)).smul
        ((ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt (x:=p₀)))
    change HasFDerivAt F _ p₀ at hd
    rw [hd.fderiv]
    ext
    simp [p₀,c,ContinuousLinearMap.comp_apply]
  have hinv : (fderiv ℝ F p₀ ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g:=c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext; simp [hFd,smul_smul,hc.ne']
    · ext; simp [hFd,smul_smul,hc.ne']
  let ψ : E → ℝ := hF.implicitFunction (by simp) hinv
  have hψ : ContDiffAt ℝ ∞ ψ v := hF.contDiffAt_implicitFunction (by simp) hinv
  have hψv : ψ v=r := hF.implicitFunction_apply_self (by simp) hinv
  have hpos : ∀ᶠ u in 𝓝 v, 0<ψ u :=
    hψ.continuousAt.eventually (Ioi_mem_nhds (by rw [hψv]; exact hr))
  have he : ψ =ᶠ[𝓝 v] radius hf hcompact hzero hrad := by
    filter_upwards [hpos,hF.eventually_apply_implicitFunction (by simp) hinv,
      isOpen_compl_singleton.mem_nhds hv] with u hu hFu hu0
    exact radius_unique hf hcompact hzero hrad hu0 hu (hFu.trans hlevel)
  exact hψ.congr_of_eventuallyEq he.symm

omit [CompleteSpace E] in
/-- A positive common inner radius follows from actual interiority at zero. -/
theorem exists_uniform_radius_lower : ∃ a : ℝ, 0<a ∧
    ∀ v : E, ‖v‖=1 → a≤radius hf hcompact hzero hrad v := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt hf.continuous continuous_const).mem_nhds hzero)
  refine ⟨ε/2,by positivity,?_⟩
  intro v hv
  have hv0 : v≠0 := by intro he; rw [he,norm_zero] at hv; norm_num at hv
  have hr := radius_pos hf hcompact hzero hrad hv0
  by_contra hn
  have hx : radius hf hcompact hzero hrad v • v∈ball (0:E) ε := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one]
    linarith [lt_of_not_ge hn]
  have hh := hball hx
  change f (radius hf hcompact hzero hrad v • v)<0 at hh
  rw [radius_mem_level hf hcompact hzero hrad hv0] at hh
  exact lt_irrefl _ hh

end ExtendibilityPaper.Geometry.SmoothStarRadialBoundary
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothStarRadialBoundary.positive_radius_unique,
      ``ExtendibilityPaper.Geometry.SmoothStarRadialBoundary.existsUnique_positive_radius,
      ``ExtendibilityPaper.Geometry.SmoothStarRadialBoundary.radius,
      ``ExtendibilityPaper.Geometry.SmoothStarRadialBoundary.radius_pos,
      ``ExtendibilityPaper.Geometry.SmoothStarRadialBoundary.radius_mem_level,
      ``ExtendibilityPaper.Geometry.SmoothStarRadialBoundary.radius_unique,
      ``ExtendibilityPaper.Geometry.SmoothStarRadialBoundary.ray_mem_sublevel_iff,
      ``ExtendibilityPaper.Geometry.SmoothStarRadialBoundary.radius_smul,
      ``ExtendibilityPaper.Geometry.SmoothStarRadialBoundary.contDiffAt_radius,
      ``ExtendibilityPaper.Geometry.SmoothStarRadialBoundary.exists_uniform_radius_lower] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
