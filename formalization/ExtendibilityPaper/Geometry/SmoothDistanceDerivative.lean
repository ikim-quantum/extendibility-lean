import ExtendibilityPaper.Geometry.SmoothDistance
import ExtendibilityPaper.Geometry.LocalConvolutionDerivative
import ExtendibilityPaper.Geometry.NearestPointDistanceRegularity
import ExtendibilityPaper.Geometry.NearestPointLocalControl

/-!
# Derivative bounds for the actual smoothed distance

The derivative of normalized distance convolution is the normalized average
of the actual distance derivative wherever the translated kernel stays in
the positive reach tube. Reach supplies the local Lipschitz bound on this
derivative; averaging preserves it and controls the gradient error. Thus the
literal smooth distance has an explicit second-derivative bound, without any
assumed regularity of its levels or any assumed smoothing output.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
/-- The whole closed translated kernel lies in the ball on which the
distance derivative has its quantitative Lipschitz bound. -/
theorem distanceMollifier_translate_mem_closedBall {x z t : E} {w ρ : ℝ}
    (hw : 0 < w) (hρw : ρ ≤ w/16)
    (hz : z ∈ closedBall x (w/16)) (ht : t ∈ closedBall (0 : E) ρ) :
    z-t ∈ closedBall x (w/4) := by
  have htri := dist_triangle (z-t) z x
  have hzt : dist (z-t) z = ‖t‖ := by simp
  rw [hzt] at htri
  change dist z x ≤ w/16 at hz
  have htn : ‖t‖ ≤ ρ := by simpa only [mem_closedBall,dist_zero_right] using ht
  change dist (z-t) x ≤ w/4
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
/-- The closed kernel support around a nearby level point lies strictly
inside the positive reach tube. -/
theorem distanceMollifier_translate_mem_positive_tube {x z t : E} {w R ρ : ℝ}
    (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (hρw : ρ ≤ w/16) (hz : z ∈ closedBall x (w/16))
    (ht : t ∈ closedBall (0 : E) ρ) :
    0 < infDist (z-t) S ∧ z-t ∈ thickening R S := by
  have hA := NearestPoint.closedBall_subset_distanceAnnulus hw hwR hx
    (distanceMollifier_translate_mem_closedBall hw hρw hz ht)
  exact ⟨(half_pos hw).trans_le hA.1,
    NearestPoint.distanceAnnulus_subset_thickening (by linarith) (half_pos hw) hA⟩

/-- Exact differentiation of this particular distance mollifier follows
from local C¹ regularity on its entire translated support. -/
theorem fderiv_smoothDistance_eq_normalizedConvolution (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E, p ∈ S ∧ dist z p = infDist z S)
    {x z : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/16) (hz : z ∈ closedBall x (w/16)) :
    fderiv ℝ (smoothDistance S ρ hρ) z =
      normalizedConvolution (distanceMollifier ρ hρ)
        (fderiv ℝ (fun y : E => infDist y S)) z := by
  apply fderiv_normalizedConvolution_of_contDiffOn (distanceMollifier ρ hρ)
    (NearestPoint.isOpen_positive_distance_tube S R)
    (NearestPoint.contDiffOn_one_infDist hS R hreach)
  intro t ht
  exact distanceMollifier_translate_mem_positive_tube hw hwR hx hρw hz ht

/-- Uniform gradient approximation on the actual small neighborhood of a
distance-level point, with error proportional to the kernel radius. -/
theorem fderiv_smoothDistance_error_le (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E, p ∈ S ∧ dist z p = infDist z S)
    {x z : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/16) (hz : z ∈ closedBall x (w/16)) :
    ‖fderiv ℝ (smoothDistance S ρ hρ) z -
      fderiv ℝ (fun y : E => infDist y S) z‖ ≤ 4*ρ/w := by
  rw [fderiv_smoothDistance_eq_normalizedConvolution hS R hreach hw hwR hx ρ hρ hρw hz]
  have hLip := NearestPoint.lipschitzOnWith_fderiv_infDist_closedBall hS R hreach hw hwR hx
  have hz' : z ∈ closedBall x (w/4) :=
    closedBall_subset_closedBall (by linarith : w/16 ≤ w/4) hz
  have hball : ball z ρ ⊆ closedBall x (w/4) := by
    intro y hy
    have htri := dist_triangle y z x
    change dist y z < ρ at hy
    change dist z x ≤ w/16 at hz
    change dist y x ≤ w/4
    linarith
  have hbound := dist_normalizedConvolution_le_of_lipschitzOn (distanceMollifier ρ hρ)
    (NearestPoint.aestronglyMeasurable_fderiv_infDist S volume) hLip hz' hball
  rw [dist_eq_norm] at hbound
  change ‖normalizedConvolution (distanceMollifier ρ hρ)
    (fderiv ℝ (fun y : E => infDist y S)) z -
    fderiv ℝ (fun y : E => infDist y S) z‖ ≤ (4/w)*ρ at hbound
  exact hbound.trans_eq (by ring)

/-- Averaging the local distance derivative preserves its `4/w` Lipschitz
constant on the smaller closed ball. -/
theorem lipschitzOnWith_fderiv_smoothDistance (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E, p ∈ S ∧ dist z p = infDist z S)
    {x : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/16) :
    LipschitzOnWith ⟨4/w,by positivity⟩
      (fderiv ℝ (smoothDistance S ρ hρ)) (closedBall x (w/16)) := by
  have hLip := normalizedConvolution_lipschitzOn (distanceMollifier ρ hρ)
    (NearestPoint.locallyIntegrable_fderiv_infDist S volume)
    (NearestPoint.lipschitzOnWith_fderiv_infDist_closedBall hS R hreach hw hwR hx)
    (V := closedBall x (w/16))
    (fun z hz t ht => distanceMollifier_translate_mem_closedBall hw hρw hz
      (ball_subset_closedBall ht))
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz y hy
  rw [fderiv_smoothDistance_eq_normalizedConvolution hS R hreach hw hwR hx ρ hρ hρw hz,
    fderiv_smoothDistance_eq_normalizedConvolution hS R hreach hw hwR hx ρ hρ hρw hy]
  exact hLip.dist_le_mul z hz y hy

/-- The actual second Fréchet derivative has the same explicit bound on
the open neighborhood; the underlying function is already C∞. -/
theorem norm_second_fderiv_smoothDistance_le (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! p : E, p ∈ S ∧ dist z p = infDist z S)
    {x z : E} {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4) (hx : infDist x S = w)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/16) (hz : z ∈ ball x (w/16)) :
    ‖fderiv ℝ (fderiv ℝ (smoothDistance S ρ hρ)) z‖ ≤ 4/w :=
  norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hz)
    ((lipschitzOnWith_fderiv_smoothDistance hS R hreach hw hwR hx ρ hρ hρw).mono
      ball_subset_closedBall)

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.distanceMollifier_translate_mem_closedBall,
      ``ExtendibilityPaper.Geometry.distanceMollifier_translate_mem_positive_tube,
      ``ExtendibilityPaper.Geometry.fderiv_smoothDistance_eq_normalizedConvolution,
      ``ExtendibilityPaper.Geometry.fderiv_smoothDistance_error_le,
      ``ExtendibilityPaper.Geometry.lipschitzOnWith_fderiv_smoothDistance,
      ``ExtendibilityPaper.Geometry.norm_second_fderiv_smoothDistance_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
