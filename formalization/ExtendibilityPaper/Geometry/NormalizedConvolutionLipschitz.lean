import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Lean.Util.CollectAxioms

/-!
# Quantitative normalized bump convolution

A nonnegative bump of integral one preserves Lipschitz constants under
convolution. The local statement needs control only on the two translated
kernel supports, and does not impose global continuity of the input.
The same concrete convolution is infinitely smooth and has approximation
error bounded by the original Lipschitz constant times the bump radius.
-/

noncomputable section
open Set Metric MeasureTheory ContinuousLinearMap
open scoped Convolution NNReal ContDiff

namespace ExtendibilityPaper.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The actual convolution against the nonnegative bump normalized to have
integral one, using the ambient Haar volume. -/
def normalizedConvolution (φ : ContDiffBump (0 : E)) (g : E → F) : E → F :=
  φ.normed volume ⋆[lsmul ℝ ℝ] g

omit [CompleteSpace F] in
/-- The pairwise estimate only uses the two existing integrals and control
on translated points in the actual kernel support. -/
theorem normalizedConvolution_dist_le_of_support_control
    (φ : ContDiffBump (0 : E)) {g : E → F} {x y : E} {K : ℝ≥0}
    (hx : ConvolutionExistsAt (φ.normed volume) g x (lsmul ℝ ℝ) volume)
    (hy : ConvolutionExistsAt (φ.normed volume) g y (lsmul ℝ ℝ) volume)
    (hcontrol : ∀ t ∈ ball (0 : E) φ.rOut,
      dist (g (x - t)) (g (y - t)) ≤ (K : ℝ) * dist x y) :
    dist (normalizedConvolution φ g x) (normalizedConvolution φ g y) ≤
      (K : ℝ) * dist x y := by
  have hix : Integrable (fun t => φ.normed volume t • g (x - t)) volume := by
    simpa only [lsmul_apply] using hx.integrable
  have hiy : Integrable (fun t => φ.normed volume t • g (y - t)) volume := by
    simpa only [lsmul_apply] using hy.integrable
  have hbound (t : E) :
      ‖φ.normed volume t • g (x - t) - φ.normed volume t • g (y - t)‖ ≤
        φ.normed volume t * ((K : ℝ) * dist x y) := by
    by_cases ht : t ∈ ball (0 : E) φ.rOut
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using hcontrol t ht) (φ.nonneg_normed t)
    · have hz : φ.normed volume t = 0 := by
        apply Function.notMem_support.mp
        rwa [φ.support_normed_eq]
      simp only [hz, zero_smul, sub_self, norm_zero, zero_mul, le_refl]
  simp only [normalizedConvolution, convolution_def, lsmul_apply, dist_eq_norm]
  rw [← integral_sub hix hiy]
  calc
    _ ≤ ∫ t, φ.normed volume t * ((K : ℝ) * dist x y) :=
      norm_integral_le_of_norm_le ((φ.integrable_normed (μ := volume)).mul_const _)
        (Filter.Eventually.of_forall hbound)
    _ = (K : ℝ) * ‖x - y‖ := by
      rw [integral_mul_const, φ.integral_normed, one_mul, dist_eq_norm]

omit [CompleteSpace F] in
/-- Local Lipschitz preservation on any set whose translated kernel
supports remain inside the region of known Lipschitz control. -/
theorem normalizedConvolution_lipschitzOn
    (φ : ContDiffBump (0 : E)) {g : E → F} {U V : Set E} {K : ℝ≥0}
    (hg : LocallyIntegrable g volume) (hLip : LipschitzOnWith K g U)
    (htranslate : ∀ x ∈ V, ∀ t ∈ ball (0 : E) φ.rOut, x - t ∈ U) :
    LipschitzOnWith K (normalizedConvolution φ g) V := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  apply normalizedConvolution_dist_le_of_support_control φ
    (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hg x)
    (φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hg y)
  intro t ht
  simpa only [dist_sub_right] using
    hLip.dist_le_mul (x - t) (htranslate x hx t ht) (y - t) (htranslate y hy t ht)

omit [CompleteSpace F] in
/-- A radius-`ρ` kernel preserves a local Lipschitz constant after shrinking
the controlled ball by exactly `ρ`. -/
theorem normalizedConvolution_lipschitzOn_ball
    (φ : ContDiffBump (0 : E)) {g : E → F} {c : E} {r : ℝ} {K : ℝ≥0}
    (hg : LocallyIntegrable g volume) (hLip : LipschitzOnWith K g (ball c r)) :
    LipschitzOnWith K (normalizedConvolution φ g) (ball c (r - φ.rOut)) := by
  apply normalizedConvolution_lipschitzOn φ hg hLip
  intro x hx t ht
  have hxt : dist (x - t) x = ‖t‖ := by simp
  have htri := dist_triangle (x - t) x c
  rw [hxt] at htri
  change dist x c < r - φ.rOut at hx
  have htn : ‖t‖ < φ.rOut := by simpa only [mem_ball, dist_zero_right] using ht
  change dist (x - t) c < r
  linarith

omit [CompleteSpace F] in
/-- In particular, a global Lipschitz constant is unchanged by normalized
convolution with the actual bump. -/
theorem normalizedConvolution_lipschitz
    (φ : ContDiffBump (0 : E)) {g : E → F} {K : ℝ≥0} (hLip : LipschitzWith K g) :
    LipschitzWith K (normalizedConvolution φ g) := by
  rw [← lipschitzOnWith_univ]
  exact normalizedConvolution_lipschitzOn φ hLip.continuous.locallyIntegrable
    hLip.lipschitzOnWith (fun _ _ _ _ => mem_univ _)

/-- The local approximation error is controlled by the bump radius and
the Lipschitz bound on a neighborhood of the evaluation point. -/
theorem dist_normalizedConvolution_le_of_lipschitzOn
    (φ : ContDiffBump (0 : E)) {g : E → F} {U : Set E} {K : ℝ≥0} {x : E}
    (hg : AEStronglyMeasurable g volume) (hLip : LipschitzOnWith K g U)
    (hx : x ∈ U) (hball : ball x φ.rOut ⊆ U) :
    dist (normalizedConvolution φ g x) (g x) ≤ (K : ℝ) * φ.rOut := by
  apply φ.dist_normed_convolution_le hg
  intro z hz
  exact (hLip.dist_le_mul z (hball hz) x hx).trans
    (mul_le_mul_of_nonneg_left (le_of_lt hz) K.coe_nonneg)

/-- Global quantitative value approximation by this particular smooth
convolution, with no existential approximation map. -/
theorem dist_normalizedConvolution_le
    (φ : ContDiffBump (0 : E)) {g : E → F} {K : ℝ≥0} (hLip : LipschitzWith K g) (x : E) :
    dist (normalizedConvolution φ g x) (g x) ≤ (K : ℝ) * φ.rOut :=
  dist_normalizedConvolution_le_of_lipschitzOn φ hLip.continuous.aestronglyMeasurable
    hLip.lipschitzOnWith (mem_univ x) (subset_univ _)

omit [CompleteSpace F] in
/-- Compact smooth kernel support gives actual infinite smoothness for
every locally integrable input. -/
theorem normalizedConvolution_contDiff (φ : ContDiffBump (0 : E)) {g : E → F}
    (hg : LocallyIntegrable g volume) : ContDiff ℝ ∞ (normalizedConvolution φ g) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed hg

/-- A concrete smooth approximation retaining the original Lipschitz
constant and the explicit value-error bound. -/
theorem normalizedConvolution_smooth_lipschitz_approx
    (φ : ContDiffBump (0 : E)) {g : E → F} {K : ℝ≥0} (hLip : LipschitzWith K g) :
    ContDiff ℝ ∞ (normalizedConvolution φ g) ∧
      LipschitzWith K (normalizedConvolution φ g) ∧
      ∀ x, dist (normalizedConvolution φ g x) (g x) ≤ (K : ℝ) * φ.rOut :=
  ⟨normalizedConvolution_contDiff φ hLip.continuous.locallyIntegrable,
    normalizedConvolution_lipschitz φ hLip, dist_normalizedConvolution_le φ hLip⟩

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.normalizedConvolution,
      ``ExtendibilityPaper.Geometry.normalizedConvolution_dist_le_of_support_control,
      ``ExtendibilityPaper.Geometry.normalizedConvolution_lipschitzOn,
      ``ExtendibilityPaper.Geometry.normalizedConvolution_lipschitzOn_ball,
      ``ExtendibilityPaper.Geometry.normalizedConvolution_lipschitz,
      ``ExtendibilityPaper.Geometry.dist_normalizedConvolution_le_of_lipschitzOn,
      ``ExtendibilityPaper.Geometry.dist_normalizedConvolution_le,
      ``ExtendibilityPaper.Geometry.normalizedConvolution_contDiff,
      ``ExtendibilityPaper.Geometry.normalizedConvolution_smooth_lipschitz_approx] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
