import ExtendibilityPaper.Geometry.SmoothDistance
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Exact comparison for the convolution of the raw patch-distance maximum

A normalized nonnegative convolution of a maximum dominates both separately
smoothed inputs. For two 1-Lipschitz inputs, a smoothed gap of at least four
kernel radii forces a fixed ordering on the entire translated kernel support.
The convolution of the maximum then equals the larger smoothed input exactly.
A strict gap gives equality on a neighborhood, hence equality of derivatives.
No regular-level or nonvanishing-gradient conclusion is assumed or asserted.
-/

noncomputable section
open Set Filter Metric MeasureTheory Topology ContinuousLinearMap
open scoped Convolution ContDiff NNReal

namespace ExtendibilityPaper.Geometry

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Positivity of the actual normalized kernel preserves pointwise order. -/
theorem normalizedConvolution_mono_of_locallyIntegrable (φ : ContDiffBump (0 : E)) {f g : E → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hfg : ∀ x, f x ≤ g x) (x : E) :
    normalizedConvolution φ f x ≤ normalizedConvolution φ g x := by
  have hfi : Integrable (fun t => φ.normed volume t * f (x-t)) volume := by
    simpa only [lsmul_apply,smul_eq_mul] using
      (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        φ.continuous_normed hf x).integrable
  have hgi : Integrable (fun t => φ.normed volume t * g (x-t)) volume := by
    simpa only [lsmul_apply,smul_eq_mul] using
      (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        φ.continuous_normed hg x).integrable
  exact integral_mono hfi hgi (fun t => mul_le_mul_of_nonneg_left (hfg (x-t)) (φ.nonneg_normed t))

/-- Only equality on the translated kernel support is needed for exact
convolution equality; no conditions outside that support are imposed. -/
theorem normalizedConvolution_eq_of_translated_support (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} {x : E} (hfg : ∀ t ∈ ball (0 : E) φ.rOut, f (x-t) = g (x-t)) :
    normalizedConvolution φ f x = normalizedConvolution φ g x := by
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ ball (0 : E) φ.rOut
  · simp only [lsmul_apply,smul_eq_mul,hfg t ht]
  · have hzero : φ.normed volume t = 0 := by
      apply Function.notMem_support.mp
      rwa [φ.support_normed_eq]
    simp only [lsmul_apply,hzero,zero_smul]

theorem normalizedConvolution_le_convolution_max_left (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) (x : E) :
    normalizedConvolution φ f x ≤ normalizedConvolution φ (fun y => max (f y) (g y)) x :=
  normalizedConvolution_mono_of_locallyIntegrable φ hf.locallyIntegrable (hf.max hg).locallyIntegrable
    (fun _ => le_max_left _ _) x

theorem normalizedConvolution_le_convolution_max_right (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) (x : E) :
    normalizedConvolution φ g x ≤ normalizedConvolution φ (fun y => max (f y) (g y)) x :=
  normalizedConvolution_mono_of_locallyIntegrable φ hg.locallyIntegrable (hf.max hg).locallyIntegrable
    (fun _ => le_max_right _ _) x

/-- The discrepancy between averaging the maximum and taking the maximum
of the two averages is bounded by twice the kernel radius. -/
theorem normalizedConvolution_max_le_max_add (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) (x : E) :
    normalizedConvolution φ (fun y => max (f y) (g y)) x ≤
      max (normalizedConvolution φ f x) (normalizedConvolution φ g x) + 2*φ.rOut := by
  have hmax : LipschitzWith 1 (fun y => max (f y) (g y)) := by simpa using hf.max hg
  have herr := dist_normalizedConvolution_le φ hmax x
  have hfe := dist_normalizedConvolution_le φ hf x
  have hge := dist_normalizedConvolution_le φ hg x
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at herr hfe hge
  have hm : max (f x) (g x) ≤
      max (normalizedConvolution φ f x) (normalizedConvolution φ g x)+φ.rOut := by
    apply max_le
    · linarith [(abs_le.mp hfe).1,le_max_left (normalizedConvolution φ f x) (normalizedConvolution φ g x)]
    · linarith [(abs_le.mp hge).1,le_max_right (normalizedConvolution φ f x) (normalizedConvolution φ g x)]
  linarith [(abs_le.mp herr).2]

/-- A four-radius gap in the actual smoothed values forces ordering on every
point sampled by the same translated kernel. -/
theorem translated_support_order_of_convolution_gap (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) {x : E}
    (hgap : 4*φ.rOut ≤ normalizedConvolution φ f x-normalizedConvolution φ g x)
    {t : E} (ht : t ∈ ball (0 : E) φ.rOut) : g (x-t) ≤ f (x-t) := by
  have hfe := dist_normalizedConvolution_le φ hf x
  have hge := dist_normalizedConvolution_le φ hg x
  have hft := hf.dist_le_mul (x-t) x
  have hgt := hg.dist_le_mul (x-t) x
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hfe hge
  have hdist : dist (x-t) x = ‖t‖ := by simp
  rw [hdist] at hft hgt
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hft hgt
  have ht' : ‖t‖ < φ.rOut := mem_ball_zero_iff.mp ht
  linarith [(abs_le.mp hfe).2,(abs_le.mp hge).1,
    (abs_le.mp hft).1,(abs_le.mp hgt).2]

/-- Exact equality holds already at a non-strict four-radius separation. -/
theorem normalizedConvolution_max_eq_left_of_gap (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) {x : E}
    (hgap : 4*φ.rOut ≤ normalizedConvolution φ f x-normalizedConvolution φ g x) :
    normalizedConvolution φ (fun y => max (f y) (g y)) x = normalizedConvolution φ f x := by
  apply normalizedConvolution_eq_of_translated_support φ
  intro t ht
  exact max_eq_left (translated_support_order_of_convolution_gap φ hf hg hgap ht)

theorem normalizedConvolution_max_eq_right_of_gap (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) {x : E}
    (hgap : 4*φ.rOut ≤ normalizedConvolution φ g x-normalizedConvolution φ f x) :
    normalizedConvolution φ (fun y => max (f y) (g y)) x = normalizedConvolution φ g x := by
  simpa only [max_comm] using normalizedConvolution_max_eq_left_of_gap φ hg hf hgap

/-- Strict separation gives exact equality of the actual functions on a neighborhood. -/
theorem normalizedConvolution_max_eventuallyEq_left_of_gap (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) {x : E}
    (hgap : 4*φ.rOut < normalizedConvolution φ f x-normalizedConvolution φ g x) :
    normalizedConvolution φ (fun y => max (f y) (g y)) =ᶠ[𝓝 x] normalizedConvolution φ f := by
  have hopen : IsOpen {y | 4*φ.rOut < normalizedConvolution φ f y-normalizedConvolution φ g y} :=
    isOpen_lt continuous_const
      ((normalizedConvolution_lipschitz φ hf).continuous.sub (normalizedConvolution_lipschitz φ hg).continuous)
  filter_upwards [hopen.mem_nhds hgap] with y hy
  exact normalizedConvolution_max_eq_left_of_gap φ hf hg hy.le

theorem normalizedConvolution_max_eventuallyEq_right_of_gap (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) {x : E}
    (hgap : 4*φ.rOut < normalizedConvolution φ g x-normalizedConvolution φ f x) :
    normalizedConvolution φ (fun y => max (f y) (g y)) =ᶠ[𝓝 x] normalizedConvolution φ g := by
  simpa only [max_comm] using normalizedConvolution_max_eventuallyEq_left_of_gap φ hg hf hgap

theorem fderiv_normalizedConvolution_max_eq_left_of_gap (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) {x : E}
    (hgap : 4*φ.rOut < normalizedConvolution φ f x-normalizedConvolution φ g x) :
    fderiv ℝ (normalizedConvolution φ (fun y => max (f y) (g y))) x =
      fderiv ℝ (normalizedConvolution φ f) x :=
  (normalizedConvolution_max_eventuallyEq_left_of_gap φ hf hg hgap).fderiv_eq

theorem fderiv_normalizedConvolution_max_eq_right_of_gap (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) {x : E}
    (hgap : 4*φ.rOut < normalizedConvolution φ g x-normalizedConvolution φ f x) :
    fderiv ℝ (normalizedConvolution φ (fun y => max (f y) (g y))) x =
      fderiv ℝ (normalizedConvolution φ g) x :=
  (normalizedConvolution_max_eventuallyEq_right_of_gap φ hf hg hgap).fderiv_eq

end General

section Distance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The comparison specializes to literal patch distances without compactness,
reach, nonemptiness, or regularity assumptions. -/
theorem smoothDistance_le_smoothed_rawMax (S T : Set E) (ρ : ℝ) (hρ : 0 < ρ) (x : E) :
    smoothDistance S ρ hρ x ≤ normalizedConvolution (distanceMollifier ρ hρ)
        (fun y => max (infDist y S) (infDist y T)) x ∧
      smoothDistance T ρ hρ x ≤ normalizedConvolution (distanceMollifier ρ hρ)
        (fun y => max (infDist y S) (infDist y T)) x :=
  ⟨normalizedConvolution_le_convolution_max_left _ (continuous_infDist_pt S) (continuous_infDist_pt T) x,
    normalizedConvolution_le_convolution_max_right _ (continuous_infDist_pt S) (continuous_infDist_pt T) x⟩

theorem smoothed_rawMax_eq_left_of_gap (S T : Set E) (ρ : ℝ) (hρ : 0 < ρ) {x : E}
    (hgap : 4*ρ ≤ smoothDistance S ρ hρ x-smoothDistance T ρ hρ x) :
    normalizedConvolution (distanceMollifier ρ hρ) (fun y => max (infDist y S) (infDist y T)) x =
      smoothDistance S ρ hρ x :=
  normalizedConvolution_max_eq_left_of_gap _ (lipschitz_infDist_pt S) (lipschitz_infDist_pt T) hgap

theorem smoothed_rawMax_eq_right_of_gap (S T : Set E) (ρ : ℝ) (hρ : 0 < ρ) {x : E}
    (hgap : 4*ρ ≤ smoothDistance T ρ hρ x-smoothDistance S ρ hρ x) :
    normalizedConvolution (distanceMollifier ρ hρ) (fun y => max (infDist y S) (infDist y T)) x =
      smoothDistance T ρ hρ x :=
  normalizedConvolution_max_eq_right_of_gap _ (lipschitz_infDist_pt S) (lipschitz_infDist_pt T) hgap

theorem smoothed_rawMax_eventuallyEq_left_of_gap (S T : Set E) (ρ : ℝ) (hρ : 0 < ρ) {x : E}
    (hgap : 4*ρ < smoothDistance S ρ hρ x-smoothDistance T ρ hρ x) :
    normalizedConvolution (distanceMollifier ρ hρ) (fun y => max (infDist y S) (infDist y T)) =ᶠ[𝓝 x]
      smoothDistance S ρ hρ :=
  normalizedConvolution_max_eventuallyEq_left_of_gap _ (lipschitz_infDist_pt S) (lipschitz_infDist_pt T) hgap

theorem smoothed_rawMax_eventuallyEq_right_of_gap (S T : Set E) (ρ : ℝ) (hρ : 0 < ρ) {x : E}
    (hgap : 4*ρ < smoothDistance T ρ hρ x-smoothDistance S ρ hρ x) :
    normalizedConvolution (distanceMollifier ρ hρ) (fun y => max (infDist y S) (infDist y T)) =ᶠ[𝓝 x]
      smoothDistance T ρ hρ :=
  normalizedConvolution_max_eventuallyEq_right_of_gap _ (lipschitz_infDist_pt S) (lipschitz_infDist_pt T) hgap


/-- Sharp enough value control for the actual common defining function. -/
theorem smoothed_rawMax_bounds (S T : Set E) (ρ : ℝ) (hρ : 0 < ρ) (x : E) :
    max (smoothDistance S ρ hρ x) (smoothDistance T ρ hρ x) ≤
        normalizedConvolution (distanceMollifier ρ hρ) (fun y => max (infDist y S) (infDist y T)) x ∧
      normalizedConvolution (distanceMollifier ρ hρ) (fun y => max (infDist y S) (infDist y T)) x ≤
        max (smoothDistance S ρ hρ x) (smoothDistance T ρ hρ x) + 2*ρ := by
  obtain ⟨hS,hT⟩ := smoothDistance_le_smoothed_rawMax S T ρ hρ x
  exact ⟨max_le hS hT,normalizedConvolution_max_le_max_add _
    (lipschitz_infDist_pt S) (lipschitz_infDist_pt T) x⟩

theorem fderiv_smoothed_rawMax_eq_left_of_gap (S T : Set E) (ρ : ℝ) (hρ : 0 < ρ) {x : E}
    (hgap : 4*ρ < smoothDistance S ρ hρ x-smoothDistance T ρ hρ x) :
    fderiv ℝ (normalizedConvolution (distanceMollifier ρ hρ)
      (fun y => max (infDist y S) (infDist y T))) x = fderiv ℝ (smoothDistance S ρ hρ) x :=
  (smoothed_rawMax_eventuallyEq_left_of_gap S T ρ hρ hgap).fderiv_eq

theorem fderiv_smoothed_rawMax_eq_right_of_gap (S T : Set E) (ρ : ℝ) (hρ : 0 < ρ) {x : E}
    (hgap : 4*ρ < smoothDistance T ρ hρ x-smoothDistance S ρ hρ x) :
    fderiv ℝ (normalizedConvolution (distanceMollifier ρ hρ)
      (fun y => max (infDist y S) (infDist y T))) x = fderiv ℝ (smoothDistance T ρ hρ) x :=
  (smoothed_rawMax_eventuallyEq_right_of_gap S T ρ hρ hgap).fderiv_eq

end Distance
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.normalizedConvolution_mono_of_locallyIntegrable,
    ``ExtendibilityPaper.Geometry.normalizedConvolution_eq_of_translated_support,
    ``ExtendibilityPaper.Geometry.normalizedConvolution_le_convolution_max_left,
    ``ExtendibilityPaper.Geometry.normalizedConvolution_le_convolution_max_right,
    ``ExtendibilityPaper.Geometry.normalizedConvolution_max_le_max_add,
    ``ExtendibilityPaper.Geometry.translated_support_order_of_convolution_gap,
    ``ExtendibilityPaper.Geometry.normalizedConvolution_max_eq_left_of_gap,
    ``ExtendibilityPaper.Geometry.normalizedConvolution_max_eq_right_of_gap,
    ``ExtendibilityPaper.Geometry.normalizedConvolution_max_eventuallyEq_left_of_gap,
    ``ExtendibilityPaper.Geometry.normalizedConvolution_max_eventuallyEq_right_of_gap,
    ``ExtendibilityPaper.Geometry.fderiv_normalizedConvolution_max_eq_left_of_gap,
    ``ExtendibilityPaper.Geometry.fderiv_normalizedConvolution_max_eq_right_of_gap,
    ``ExtendibilityPaper.Geometry.smoothDistance_le_smoothed_rawMax,
    ``ExtendibilityPaper.Geometry.smoothed_rawMax_eq_left_of_gap,
    ``ExtendibilityPaper.Geometry.smoothed_rawMax_eq_right_of_gap,
    ``ExtendibilityPaper.Geometry.smoothed_rawMax_eventuallyEq_left_of_gap,
    ``ExtendibilityPaper.Geometry.smoothed_rawMax_eventuallyEq_right_of_gap,
    ``ExtendibilityPaper.Geometry.smoothed_rawMax_bounds,
    ``ExtendibilityPaper.Geometry.fderiv_smoothed_rawMax_eq_left_of_gap,
    ``ExtendibilityPaper.Geometry.fderiv_smoothed_rawMax_eq_right_of_gap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
