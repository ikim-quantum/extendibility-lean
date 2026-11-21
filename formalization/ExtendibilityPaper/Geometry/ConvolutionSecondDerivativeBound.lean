import ExtendibilityPaper.Geometry.NormalizedConvolutionLipschitz
import ExtendibilityPaper.Geometry.SmoothRegion

/-! Quantitative second derivative control for genuine mollification of
Lipschitz functions. Derivatives fall on the compact smooth kernel, so no
derivative or differentiability of the original function is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory ContinuousLinearMap
open scoped Convolution NNReal ContDiff

namespace ExtendibilityPaper.Geometry
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The exact L¹ norm of the derivative of the normalized fixed kernel. -/
def kernelDerivativeMass (φ : ContDiffBump (0 : E)) : ℝ≥0 :=
  ⟨∫ t, ‖fderiv ℝ (φ.normed volume) t‖,integral_nonneg (fun _ => norm_nonneg _)⟩

theorem integrable_norm_fderiv_kernel (φ : ContDiffBump (0 : E)) :
    Integrable (fun t => ‖fderiv ℝ (φ.normed volume) t‖) volume :=
  ((φ.contDiff_normed (n := 1)).continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
    (φ.hasCompactSupport_normed.fderiv ℝ).norm

omit [CompleteSpace F] in
/-- Actual kernel differentiation, valid for every locally integrable input. -/
theorem fderiv_normalizedConvolution_kernel (φ : ContDiffBump (0 : E))
    {f : E → F} (hf : LocallyIntegrable f volume) (x : E) :
    fderiv ℝ (normalizedConvolution φ f) x =
      (fderiv ℝ (φ.normed volume) ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E] f) x :=
  (φ.hasCompactSupport_normed.hasFDerivAt_convolution_left (lsmul ℝ ℝ)
    (φ.contDiff_normed (n := 1)) hf x).fderiv

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [CompleteSpace F] in
private theorem kernelBilinear_norm_le (D : E →L[ℝ] ℝ) (v : F) :
    ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E D v‖ ≤ ‖D‖*‖v‖ := by
  apply opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  simp only [precompL_apply,lsmul_apply,norm_smul]
  calc
    ‖D z‖*‖v‖ ≤ (‖D‖*‖z‖)*‖v‖ :=
      mul_le_mul_of_nonneg_right (D.le_opNorm z) (norm_nonneg _)
    _ = (‖D‖*‖v‖)*‖z‖ := by ring

omit [CompleteSpace F] in
/-- The derivative of the genuine convolution is globally Lipschitz, with
constant K times the exact integral norm of the kernel derivative. -/
theorem fderiv_normalizedConvolution_lipschitz (φ : ContDiffBump (0 : E))
    {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith (K*kernelDerivativeMass φ) (fderiv ℝ (normalizedConvolution φ f)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E
  have hkc : HasCompactSupport (fderiv ℝ (φ.normed volume)) :=
    φ.hasCompactSupport_normed.fderiv ℝ
  have hkd : Continuous (fderiv ℝ (φ.normed volume)) :=
    (φ.contDiff_normed (n := 1)).continuous_fderiv (by simp)
  have hix := (hkc.convolutionExists_left (μ := volume) L hkd hf.continuous.locallyIntegrable x).integrable
  have hiy := (hkc.convolutionExists_left (μ := volume) L hkd hf.continuous.locallyIntegrable y).integrable
  rw [fderiv_normalizedConvolution_kernel φ hf.continuous.locallyIntegrable x,
    fderiv_normalizedConvolution_kernel φ hf.continuous.locallyIntegrable y,dist_eq_norm]
  change ‖(∫ t,L (fderiv ℝ (φ.normed volume) t) (f (x-t))) -
    (∫ t,L (fderiv ℝ (φ.normed volume) t) (f (y-t)))‖ ≤ _
  rw [← integral_sub hix hiy]
  calc
    _ ≤ ∫ t, ‖fderiv ℝ (φ.normed volume) t‖*((K : ℝ)*dist x y) := by
      apply norm_integral_le_of_norm_le ((integrable_norm_fderiv_kernel φ).mul_const _)
      filter_upwards with t
      rw [← map_sub]
      apply (kernelBilinear_norm_le _ _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [dist_eq_norm,sub_sub_sub_cancel_right] using hf.dist_le_mul (x-t) (y-t)
    _ = ↑(K*kernelDerivativeMass φ)*dist x y := by
      rw [integral_mul_const]
      change (∫ t,‖fderiv ℝ (φ.normed volume) t‖)*((K : ℝ)*dist x y) =
        ((K : ℝ)*(∫ t,‖fderiv ℝ (φ.normed volume) t‖))*dist x y
      ring


/-- Convolution with the same fixed kernel dilated to physical scale ρ.
The integral formula below makes the actual physical support explicit. -/
def scaledNormalizedConvolution (φ : ContDiffBump (0 : E)) (ρ : ℝ) (f : E → F) (x : E) : F :=
  normalizedConvolution φ (fun y => f (ρ • y)) (ρ⁻¹ • x)

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [CompleteSpace F] in
theorem scaledNormalizedConvolution_integral (φ : ContDiffBump (0 : E))
    {ρ : ℝ} (hρ : 0 < ρ) (f : E → F) (x : E) :
    scaledNormalizedConvolution φ ρ f x = ∫ t,φ.normed volume t • f (x-ρ • t) := by
  simp only [scaledNormalizedConvolution,normalizedConvolution,convolution_def,lsmul_apply,
    smul_sub,smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]

omit [CompleteSpace F] in
theorem scaledNormalizedConvolution_contDiff (φ : ContDiffBump (0 : E))
    (ρ : ℝ) {f : E → F} (hf : Continuous f) :
    ContDiff ℝ ∞ (scaledNormalizedConvolution φ ρ f) :=
  (normalizedConvolution_contDiff φ
    (hf.comp (continuous_const.smul continuous_id)).locallyIntegrable).comp
      (contDiff_const.smul contDiff_id)

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [CompleteSpace F] in
theorem fderiv_scaledNormalizedConvolution (φ : ContDiffBump (0 : E))
    (ρ : ℝ) (f : E → F) (x : E) :
    fderiv ℝ (scaledNormalizedConvolution φ ρ f) x =
      ρ⁻¹ • fderiv ℝ (normalizedConvolution φ (fun y => f (ρ • y))) (ρ⁻¹ • x) :=
  fderiv_comp_smul ρ⁻¹

omit [CompleteSpace F] in
/-- The scaling is exact: one fixed kernel constant times K/ρ controls
all derivative differences of the smoothed raw Lipschitz function. -/
theorem fderiv_scaledNormalizedConvolution_lipschitz (φ : ContDiffBump (0 : E))
    {ρ : ℝ} (hρ : 0 < ρ) {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith (K*kernelDerivativeMass φ/⟨ρ,hρ.le⟩)
      (fderiv ℝ (scaledNormalizedConvolution φ ρ f)) := by
  have hfρ : LipschitzWith (K*‖ρ‖₊) (fun y => f (ρ • y)) :=
    hf.comp (lipschitzWith_smul ρ)
  have hg := (lipschitzWith_smul (ρ⁻¹ : ℝ)).comp
    ((fderiv_normalizedConvolution_lipschitz φ hfρ).comp (lipschitzWith_smul (ρ⁻¹ : ℝ)))
  have hnorm : ‖ρ‖₊ = (⟨ρ,hρ.le⟩ : ℝ≥0) := Subtype.ext (Real.norm_of_nonneg hρ.le)
  have hn : (⟨ρ,hρ.le⟩ : ℝ≥0) ≠ 0 := by
    intro he
    exact hρ.ne' (congrArg NNReal.toReal he)
  rw [show fderiv ℝ (scaledNormalizedConvolution φ ρ f) =
    (fun x => ρ⁻¹ • fderiv ℝ (normalizedConvolution φ (fun y => f (ρ • y))) (ρ⁻¹ • x)) from
      funext (fderiv_scaledNormalizedConvolution φ ρ f)]
  convert hg using 1
  · simp only [nnnorm_inv,hnorm]
    field_simp [hn]
  · rfl

omit [CompleteSpace F] in
/-- Dilating the kernel preserves the input Lipschitz constant exactly. -/
theorem scaledNormalizedConvolution_lipschitz (φ : ContDiffBump (0 : E))
    {ρ : ℝ} (hρ : 0 < ρ) {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (scaledNormalizedConvolution φ ρ f) := by
  have hg := (normalizedConvolution_lipschitz φ
    (hf.comp (lipschitzWith_smul ρ))).comp (lipschitzWith_smul (ρ⁻¹ : ℝ))
  have hn : ‖ρ‖₊ ≠ 0 := nnnorm_ne_zero_iff.mpr hρ.ne'
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Function.comp_def,nnnorm_inv,mul_assoc,mul_inv_cancel₀ hn,mul_one,scaledNormalizedConvolution]
    using hg.dist_le_mul x y

/-- Quantitative value approximation for the same scaled smooth function. -/
theorem dist_scaledNormalizedConvolution_le (φ : ContDiffBump (0 : E))
    {ρ : ℝ} (hρ : 0 < ρ) {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) (x : E) :
    dist (scaledNormalizedConvolution φ ρ f x) (f x) ≤ (K : ℝ)*ρ*φ.rOut := by
  have h := dist_normalizedConvolution_le φ (hf.comp (lipschitzWith_smul ρ)) (ρ⁻¹ • x)
  simpa only [Function.comp_def,smul_smul,mul_inv_cancel₀ hρ.ne',one_smul,NNReal.coe_mul,
    NNReal.coe_mk,coe_nnnorm,Real.norm_of_nonneg hρ.le,scaledNormalizedConvolution] using h


omit [CompleteSpace F] in
/-- A pointwise operator-norm estimate for the genuine second derivative. -/
theorem norm_second_fderiv_scaledNormalizedConvolution_le (φ : ContDiffBump (0 : E))
    {ρ : ℝ} (hρ : 0 < ρ) {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (scaledNormalizedConvolution φ ρ f)) x‖ ≤
      (K : ℝ)*(kernelDerivativeMass φ : ℝ)/ρ := by
  have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := x)
    (fderiv_scaledNormalizedConvolution_lipschitz φ hρ hf)
  exact h

/-- One fixed unit-radius bump, independent of f, K and the smoothing radius. -/
def convolutionUnitBump (E : Type*) [NormedAddCommGroup E] : ContDiffBump (0 : E) where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- This positive coefficient depends only on the ambient Euclidean dimension
and its canonical fixed normalized unit kernel. -/
def mollifierSecondDerivativeConstant (d : ℕ) : ℝ≥0 :=
  1+kernelDerivativeMass (convolutionUnitBump (Ambient d))

theorem mollifierSecondDerivativeConstant_pos (d : ℕ) :
    0 < mollifierSecondDerivativeConstant d := by
  unfold mollifierSecondDerivativeConstant
  positivity

/-- The actual unit-kernel convolution at physical radius ρ. -/
def dimensionMollification (d : ℕ) (ρ : ℝ) (f : Ambient d → F) : Ambient d → F :=
  scaledNormalizedConvolution (convolutionUnitBump (Ambient d)) ρ f

/-- Smoothness, original Lipschitz control, value error, Lipschitz derivative,
and pointwise second-derivative bound all hold for the SAME concrete map.
The coefficient is fixed before choosing the function or smoothing scale. -/
theorem dimensionMollification_spec (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {f : Ambient d → F} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ContDiff ℝ ∞ (dimensionMollification d ρ f) ∧
      LipschitzWith K (dimensionMollification d ρ f) ∧
      (∀ x,dist (dimensionMollification d ρ f x) (f x) ≤ (K : ℝ)*ρ) ∧
      LipschitzWith (K*mollifierSecondDerivativeConstant d/⟨ρ,hρ.le⟩)
        (fderiv ℝ (dimensionMollification d ρ f)) ∧
      (∀ x,‖fderiv ℝ (fderiv ℝ (dimensionMollification d ρ f)) x‖ ≤
        (K : ℝ)*(mollifierSecondDerivativeConstant d : ℝ)/ρ) := by
  let φ := convolutionUnitBump (Ambient d)
  have hm : kernelDerivativeMass φ ≤ mollifierSecondDerivativeConstant d := by
    change kernelDerivativeMass φ ≤ 1+kernelDerivativeMass φ
    exact le_add_of_nonneg_left zero_le_one
  have hD : LipschitzWith (K*mollifierSecondDerivativeConstant d/⟨ρ,hρ.le⟩)
      (fderiv ℝ (dimensionMollification d ρ f)) :=
    (fderiv_scaledNormalizedConvolution_lipschitz φ hρ hf).weaken
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity))
  refine ⟨scaledNormalizedConvolution_contDiff φ ρ hf.continuous,
    scaledNormalizedConvolution_lipschitz φ hρ hf,?_,hD,?_⟩
  · intro x
    change dist (scaledNormalizedConvolution φ ρ f x) (f x) ≤ _
    have h := dist_scaledNormalizedConvolution_le φ hρ hf x
    change dist (scaledNormalizedConvolution φ ρ f x) (f x) ≤ (K : ℝ)*ρ*1 at h
    simpa only [mul_one] using h
  · intro x
    exact norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hD

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.integrable_norm_fderiv_kernel,
      ``ExtendibilityPaper.Geometry.fderiv_normalizedConvolution_kernel,
      ``ExtendibilityPaper.Geometry.fderiv_normalizedConvolution_lipschitz,
      ``ExtendibilityPaper.Geometry.scaledNormalizedConvolution_integral,
      ``ExtendibilityPaper.Geometry.scaledNormalizedConvolution_contDiff,
      ``ExtendibilityPaper.Geometry.fderiv_scaledNormalizedConvolution,
      ``ExtendibilityPaper.Geometry.fderiv_scaledNormalizedConvolution_lipschitz,
      ``ExtendibilityPaper.Geometry.scaledNormalizedConvolution_lipschitz,
      ``ExtendibilityPaper.Geometry.dist_scaledNormalizedConvolution_le,
      ``ExtendibilityPaper.Geometry.norm_second_fderiv_scaledNormalizedConvolution_le,
      ``ExtendibilityPaper.Geometry.mollifierSecondDerivativeConstant_pos,
      ``ExtendibilityPaper.Geometry.dimensionMollification_spec] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
