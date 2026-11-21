import ExtendibilityPaper.Geometry.SmoothMaximumStrict
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Maps.Proper.Basic

/-! # The actual zero profile of the compact-kernel smooth maximum -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped ContDiff
namespace ExtendibilityPaper.Geometry

private theorem profile_integrable_kernel_mul (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun t => smoothMaximumKernel.normed volume t * f t) :=
  (smoothMaximumKernel.continuous_normed.mul hf).integrable_of_hasCompactSupport
    smoothMaximumKernel.hasCompactSupport_normed.mul_right

theorem smoothAbs_convexOn {η : ℝ} (hη : 0 < η) :
    ConvexOn ℝ univ (smoothAbs η) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  rw [smoothAbs_integral hη, smoothAbs_integral hη, smoothAbs_integral hη,
    ← integral_const_mul, ← integral_const_mul, ← integral_add]
  · apply integral_mono
    · exact profile_integrable_kernel_mul _ (by fun_prop)
    · exact (profile_integrable_kernel_mul _ (by fun_prop)).const_mul a |>.add
        ((profile_integrable_kernel_mul _ (by fun_prop)).const_mul b)
    · intro t
      have he : a*x+b*y-η*t = a*(x-η*t)+b*(y-η*t) := by
        linear_combination η*t*hab
      have hh := abs_add_le (a*(x-η*t)) (b*(y-η*t))
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at hh
      dsimp only
      rw [he]
      have hk := smoothMaximumKernel.nonneg_normed (μ := volume) t
      nlinarith
  · exact (profile_integrable_kernel_mul _ (by fun_prop)).const_mul a
  · exact (profile_integrable_kernel_mul _ (by fun_prop)).const_mul b

theorem smoothMaximum_convexOn_right {η : ℝ} (hη : 0 < η) (s : ℝ) :
    ConvexOn ℝ univ (smoothMaximum η s) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hh := (smoothAbs_convexOn hη).2 (mem_univ (s-x)) (mem_univ (s-y)) ha hb hab
  simp only [smul_eq_mul] at hh ⊢
  rw [show a*(s-x)+b*(s-y)=s-(a*x+b*y) by linear_combination s*hab] at hh
  unfold smoothMaximum
  nlinarith [congrArg (fun q : ℝ => q*s) hab]

theorem smoothMaximum_exists_zero {η s : ℝ} (hη : 0 < η) (hs : s ≤ 0) :
    ∃ w ∈ Icc (-η) 0, smoothMaximum η s w = 0 := by
  have hlow : smoothMaximum η s (-η) ≤ 0 := by
    have hh := smoothMaximum_monotone_left hη (-η) hs
    dsimp only at hh
    rw [smoothMaximum_eq_left hη (by linarith : η ≤ 0-(-η))] at hh
    exact hh
  have hhigh : 0 ≤ smoothMaximum η s 0 :=
    (le_max_right s 0).trans (max_le_smoothMaximum hη s 0)
  exact intermediate_value_Icc (by linarith : -η ≤ 0)
    ((smoothMaximum_contDiff η).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    ⟨hlow, hhigh⟩

private theorem smoothMaximum_pos_after_zero {η s v w : ℝ} (hη : 0 < η)
    (hs : s < 0) (hv : smoothMaximum η s v = 0) (hvw : v < w) :
    0 < smoothMaximum η s w := by
  have hstart : smoothMaximum η s (s-η) = s :=
    smoothMaximum_eq_left hη (by linarith)
  have hsv : s-η < v := by
    by_contra hnot
    have hh := smoothMaximum_monotone_right hη s (le_of_not_gt hnot)
    rw [hstart, hv] at hh
    linarith
  have hh := (smoothMaximum_convexOn_right hη s).slope_mono_adjacent
    (mem_univ (s-η)) (mem_univ w) hsv hvw
  rw [hstart, hv, sub_zero, zero_sub] at hh
  have hp : 0 < -s / (v-(s-η)) := div_pos (by linarith) (by linarith)
  have hq : 0 < smoothMaximum η s w / (w-v) := hp.trans_le hh
  exact (div_pos_iff_of_pos_right (by linarith : 0 < w-v)).mp hq

theorem smoothMaximum_zero_unique_of_neg {η s v w : ℝ} (hη : 0 < η)
    (hs : s < 0) (hv : smoothMaximum η s v = 0) (hw : smoothMaximum η s w = 0) :
    v = w := by
  rcases lt_trichotomy v w with hlt | heq | hgt
  · have hh := smoothMaximum_pos_after_zero hη hs hv hlt
    linarith
  · exact heq
  · have hh := smoothMaximum_pos_after_zero hη hs hw hgt
    linarith

theorem smoothMaximum_zero_unique {η s v w : ℝ} (hη : 0 < η)
    (hs : s ≤ 0) (hvη : -η ≤ v) (hwη : -η ≤ w)
    (hv : smoothMaximum η s v = 0) (hw : smoothMaximum η s w = 0) :
    v = w := by
  rcases hs.lt_or_eq with hs | rfl
  · exact smoothMaximum_zero_unique_of_neg hη hs hv hw
  · have hv' := (smoothMaximum_zero_eq_zero_iff hη).mp hv
    have hw' := (smoothMaximum_zero_eq_zero_iff hη).mp hw
    linarith

/-- The unique zero in the fixed compact interval, constructed by IVT from
the actual smooth maximum. There is no supplied threshold certificate. -/
def smoothMaximumZeroProfile (η : ℝ) (hη : 0 < η) (s : Iic (0 : ℝ)) :
    Icc (-η) 0 :=
  ⟨(smoothMaximum_exists_zero hη s.property).choose,
    (smoothMaximum_exists_zero hη s.property).choose_spec.1⟩

@[simp] theorem smoothMaximumZeroProfile_spec {η : ℝ} (hη : 0 < η)
    (s : Iic (0 : ℝ)) :
    smoothMaximum η s (smoothMaximumZeroProfile η hη s) = 0 :=
  (smoothMaximum_exists_zero hη s.property).choose_spec.2

/-- Compact-target closed-graph continuity includes the limiting point s=0,
where the zero interval of the smooth maximum changes shape. -/
theorem smoothMaximumZeroProfile_continuous {η : ℝ} (hη : 0 < η) :
    Continuous (smoothMaximumZeroProfile η hη) := by
  apply continuous_of_isClosed_graph
  have he : (smoothMaximumZeroProfile η hη).graph =
      {p : Iic (0 : ℝ) × Icc (-η) 0 | smoothMaximum η p.1 p.2 = 0} := by
    ext p
    change smoothMaximumZeroProfile η hη p.1 = p.2 ↔ smoothMaximum η p.1 p.2 = 0
    constructor
    · intro hp
      rw [← hp]
      exact smoothMaximumZeroProfile_spec hη p.1
    · intro hp
      apply Subtype.ext
      exact smoothMaximum_zero_unique hη p.1.property
        (smoothMaximumZeroProfile η hη p.1).property.1 p.2.property.1
        (smoothMaximumZeroProfile_spec hη p.1) hp
  rw [he]
  exact isClosed_eq ((smoothMaximum_contDiff η).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) continuous_const

theorem smoothMaximumZeroProfile_eq_zero {η : ℝ} (hη : 0 < η)
    (s : Iic (0 : ℝ)) (hs : (s : ℝ) ≤ -η) :
    (smoothMaximumZeroProfile η hη s : ℝ) = 0 := by
  apply smoothMaximum_zero_unique hη s.property
    (smoothMaximumZeroProfile η hη s).property.1 (by linarith)
    (smoothMaximumZeroProfile_spec hη s)
  exact smoothMaximum_eq_right hη (by linarith)

@[simp] theorem smoothMaximumZeroProfile_at_zero {η : ℝ} (hη : 0 < η) :
    (smoothMaximumZeroProfile η hη ⟨0, by norm_num⟩ : ℝ) = -η := by
  apply le_antisymm
  · exact (smoothMaximum_zero_eq_zero_iff hη).mp
      (smoothMaximumZeroProfile_spec hη ⟨0, by norm_num⟩)
  · exact (smoothMaximumZeroProfile η hη ⟨0, by norm_num⟩).property.1

theorem smoothMaximumZeroProfile_nonpos_iff {η : ℝ} (hη : 0 < η)
    (s : Iic (0 : ℝ)) (w : ℝ) :
    smoothMaximum η s w ≤ 0 ↔ w ≤ smoothMaximumZeroProfile η hη s := by
  constructor
  · intro hw
    by_contra hn
    have hlt := lt_of_not_ge hn
    rcases (show (s : ℝ) ≤ 0 from s.property).lt_or_eq with hs | hs
    · have hh := smoothMaximum_pos_after_zero hη hs
        (smoothMaximumZeroProfile_spec hη s) hlt
      linarith
    · have hz : s = ⟨0, by norm_num⟩ := Subtype.ext hs
      subst s
      rw [smoothMaximumZeroProfile_at_zero hη] at hlt
      have hh := smoothMaximum_zero_pos hη hlt
      exact (not_lt_of_ge hw) hh
  · intro hw
    exact (smoothMaximum_monotone_right hη s hw).trans_eq
      (smoothMaximumZeroProfile_spec hη s)

/-- A convenient total continuous extension; positive inputs are clamped to
zero. On the disk-defining sublevel it is the actual zero threshold. -/
def smoothMaximumZeroThreshold (η : ℝ) (hη : 0 < η) (s : ℝ) : ℝ :=
  smoothMaximumZeroProfile η hη ⟨min s 0, by exact min_le_right s 0⟩

theorem smoothMaximumZeroThreshold_continuous {η : ℝ} (hη : 0 < η) :
    Continuous (smoothMaximumZeroThreshold η hη) :=
  continuous_subtype_val.comp ((smoothMaximumZeroProfile_continuous hη).comp
    ((continuous_id.min continuous_const).subtype_mk _))

theorem smoothMaximumZeroThreshold_mem {η : ℝ} (hη : 0 < η) (s : ℝ) :
    smoothMaximumZeroThreshold η hη s ∈ Icc (-η) 0 :=
  (smoothMaximumZeroProfile η hη ⟨min s 0, by exact min_le_right s 0⟩).property

theorem smoothMaximumZeroThreshold_nonpos_iff {η s : ℝ} (hη : 0 < η)
    (hs : s ≤ 0) (w : ℝ) :
    smoothMaximum η s w ≤ 0 ↔ w ≤ smoothMaximumZeroThreshold η hη s := by
  simpa only [smoothMaximumZeroThreshold, min_eq_left hs] using
    smoothMaximumZeroProfile_nonpos_iff hη ⟨s, hs⟩ w

theorem smoothMaximumZeroThreshold_eq_zero {η s : ℝ} (hη : 0 < η)
    (hs : s ≤ -η) : smoothMaximumZeroThreshold η hη s = 0 := by
  exact smoothMaximumZeroProfile_eq_zero hη _ ((min_le_left s 0).trans hs)

@[simp] theorem smoothMaximumZeroThreshold_at_zero {η : ℝ} (hη : 0 < η) :
    smoothMaximumZeroThreshold η hη 0 = -η := by
  simpa only [smoothMaximumZeroThreshold, min_self] using smoothMaximumZeroProfile_at_zero hη

/-- Exact vertical fibers for the nested maximum used to round a thickened
graph lens. Even near its vertical midpoint the original smooth maximum is
used, rather than replaced by a piecewise formula. -/
theorem smoothMaximumZeroThreshold_nested_nonpos_iff {η s H : ℝ}
    (hη : 0 < η) (hs : s ≤ 0) (hH : 2*η ≤ H) (t : ℝ) :
    smoothMaximum η s (smoothMaximum η (-t-H) (t-H)) ≤ 0 ↔
      |t| ≤ H + smoothMaximumZeroThreshold η hη s := by
  rw [smoothMaximumZeroThreshold_nonpos_iff hη hs]
  have hm : max (-t-H) (t-H) = |t|-H := by
    rcases le_total 0 t with ht | ht
    · rw [max_eq_right (by linarith), abs_of_nonneg ht]
    · rw [max_eq_left (by linarith), abs_of_nonpos ht]
  constructor
  · intro hh
    have hb := max_le_smoothMaximum hη (-t-H) (t-H)
    rw [hm] at hb
    linarith
  · intro hh
    by_cases ht : η ≤ |(-t-H)-(t-H)|
    · rw [smoothMaximum_eq_max hη ht, hm]
      linarith
    · have ht' : 2*|t| < η := by
        have he : |(-t-H)-(t-H)| = 2*|t| := by
          rw [show (-t-H)-(t-H) = -(2*t) by ring, abs_neg, abs_mul]
          norm_num
        rw [he] at ht
        exact lt_of_not_ge ht
      have hb := smoothMaximum_le_max_add hη (-t-H) (t-H)
      rw [hm] at hb
      have hθ := (smoothMaximumZeroThreshold_mem hη s).1
      linarith

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.smoothAbs_convexOn,
      ``ExtendibilityPaper.Geometry.smoothMaximum_convexOn_right,
      ``ExtendibilityPaper.Geometry.smoothMaximum_exists_zero,
      ``ExtendibilityPaper.Geometry.smoothMaximum_zero_unique,
      ``ExtendibilityPaper.Geometry.smoothMaximumZeroProfile_continuous,
      ``ExtendibilityPaper.Geometry.smoothMaximumZeroProfile_eq_zero,
      ``ExtendibilityPaper.Geometry.smoothMaximumZeroProfile_at_zero,
      ``ExtendibilityPaper.Geometry.smoothMaximumZeroProfile_nonpos_iff,
      ``ExtendibilityPaper.Geometry.smoothMaximumZeroThreshold_continuous,
      ``ExtendibilityPaper.Geometry.smoothMaximumZeroThreshold_mem,
      ``ExtendibilityPaper.Geometry.smoothMaximumZeroThreshold_nonpos_iff,
      ``ExtendibilityPaper.Geometry.smoothMaximumZeroThreshold_eq_zero,
      ``ExtendibilityPaper.Geometry.smoothMaximumZeroThreshold_at_zero,
      ``ExtendibilityPaper.Geometry.smoothMaximumZeroThreshold_nested_nonpos_iff] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
