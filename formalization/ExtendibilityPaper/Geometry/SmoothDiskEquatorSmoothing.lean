import ExtendibilityPaper.Geometry.SmoothDiskEquatorDistance
import ExtendibilityPaper.Geometry.SmoothDistance

/-!
# A common smooth equator defining function

Convolving the maximum of the two raw hemisphere distance functions is
exactly the smoothed equator distance wherever the entire kernel remains
in the reach tube. Equality holds locally, hence also for the actual
derivatives. This supplies a common function for later compatible gluing;
it does not identify the two independently smoothed hemisphere functions.
-/

noncomputable section
open Set Metric MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff

namespace ExtendibilityPaper.Geometry

section LocalConvolution
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Only values on the translated kernel support affect normalized
convolution at a point. No global equality is required. -/
theorem normalizedConvolution_congr_on_support (φ : ContDiffBump (0 : E))
    {f g : E → V} {x : E}
    (hfg : ∀ t ∈ ball (0 : E) φ.rOut, f (x-t) = g (x-t)) :
    normalizedConvolution φ f x = normalizedConvolution φ g x := by
  simp only [normalizedConvolution,convolution_def,lsmul_apply]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ ball (0 : E) φ.rOut
  · rw [hfg t ht]
  · have hz : φ.normed volume t = 0 := by
      apply Function.notMem_support.mp
      rwa [φ.support_normed_eq]
    simp only [hz,zero_smul]

end LocalConvolution

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- One concrete common smooth function, formed before any microscopic
choices, using the same compact mollifier as smooth distance. -/
def smoothedPatchMaximum (ρ : ℝ) (hρ : 0 < ρ) : Ambient d → ℝ :=
  normalizedConvolution (distanceMollifier ρ hρ)
    (fun x => max (infDist x (F.lowerPatch i)) (infDist x (F.upperPatch i)))

theorem contDiff_smoothedPatchMaximum (ρ : ℝ) (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (F.smoothedPatchMaximum i ρ hρ) :=
  normalizedConvolution_contDiff _
    (((continuous_infDist_pt _).max (continuous_infDist_pt _)).locallyIntegrable)

variable {R ρ : ℝ} (htame : F.IsTameBoundary R) (hρ : 0 < ρ)

include htame in
/-- The common convolution is exactly smoothed equator distance on the
smaller tube. The kernel radius is explicitly subtracted from the domain. -/
theorem smoothedPatchMaximum_eq_smoothEquator {z : Ambient d}
    (hz : z ∈ thickening (R-ρ) (F.equator i)) :
    F.smoothedPatchMaximum i ρ hρ z = smoothDistance (F.equator i) ρ hρ z := by
  apply normalizedConvolution_congr_on_support
  intro t ht
  have htn : ‖t‖ < ρ := by simpa only [distanceMollifier,mem_ball,dist_zero_right] using ht
  obtain ⟨q,hq,hzq⟩ := mem_thickening_iff.mp hz
  have hzt : dist (z-t) z = ‖t‖ := by simp
  have htri := dist_triangle (z-t) z q
  rw [hzt] at htri
  exact (F.infDist_equator_eq_max_of_mem i htame
    (mem_thickening_iff.mpr ⟨q,hq,by linarith⟩)).symm

include htame in
theorem eventually_smoothedPatchMaximum_eq_smoothEquator {z : Ambient d}
    (hz : z ∈ thickening (R-ρ) (F.equator i)) :
    F.smoothedPatchMaximum i ρ hρ =ᶠ[nhds z] smoothDistance (F.equator i) ρ hρ := by
  filter_upwards [isOpen_thickening.mem_nhds hz] with y hy
  exact F.smoothedPatchMaximum_eq_smoothEquator i htame hρ hy

include htame in
theorem fderiv_smoothedPatchMaximum_eq_smoothEquator {z : Ambient d}
    (hz : z ∈ thickening (R-ρ) (F.equator i)) :
    fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) z =
      fderiv ℝ (smoothDistance (F.equator i) ρ hρ) z :=
  (F.eventually_smoothedPatchMaximum_eq_smoothEquator i htame hρ hz).fderiv_eq

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.normalizedConvolution_congr_on_support,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_smoothedPatchMaximum,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedPatchMaximum_eq_smoothEquator,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.eventually_smoothedPatchMaximum_eq_smoothEquator,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_smoothedPatchMaximum_eq_smoothEquator] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
