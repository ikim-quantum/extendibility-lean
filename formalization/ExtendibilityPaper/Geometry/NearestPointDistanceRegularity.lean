import ExtendibilityPaper.Geometry.NearestPointLevel
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Actual distance regularity and globally measurable derivatives

Ordinary distance is C¹ on the positive part of a compact set's reach
neighborhood. Separately, its total Fréchet derivative is globally Borel
measurable and bounded by one for every set. In finite dimensions it is
therefore locally integrable, including outside the reach neighborhood.
No globally smooth extension of the distance function is assumed.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.NearestPoint

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}

omit [InnerProductSpace ℝ E] in
/-- The positive portion of the open reach tube is an actual open set. -/
theorem isOpen_positive_distance_tube (S : Set E) (R : ℝ) :
    IsOpen {x : E | 0 < infDist x S ∧ x ∈ thickening R S} :=
  (isOpen_lt continuous_const (continuous_infDist_pt S)).inter isOpen_thickening

/-- Taking the positive square root of the proved C¹ squared-distance
function gives C¹ regularity of ordinary distance on the positive tube. -/
theorem contDiffOn_one_infDist (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S) :
    ContDiffOn ℝ 1 (fun z : E => infDist z S)
      {x : E | 0 < infDist x S ∧ x ∈ thickening R S} := by
  have hs : ContDiffOn ℝ 1 (fun z : E => infDist z S ^ 2)
      {x : E | 0 < infDist x S ∧ x ∈ thickening R S} :=
    (contDiffOn_one_infDist_sq hS R hreach).mono (fun _ hx => hx.2)
  have hroot := hs.sqrt (fun _ hx => pow_ne_zero 2 hx.1.ne')
  simpa only [Real.sqrt_sq infDist_nonneg] using hroot

/-- Pointwise C¹ regularity throughout the same genuine open tube. -/
theorem contDiffAt_one_infDist (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {x : E} (hx : 0 < infDist x S) (hxR : x ∈ thickening R S) :
    ContDiffAt ℝ 1 (fun z : E => infDist z S) x :=
  (contDiffOn_one_infDist hS R hreach x ⟨hx,hxR⟩).contDiffAt
    ((isOpen_positive_distance_tube S R).mem_nhds ⟨hx,hxR⟩)

end Regularity

section GlobalDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The total derivative of distance is bounded by one everywhere. This
uses only global metric Lipschitz continuity, not reach or differentiability. -/
theorem norm_fderiv_infDist_le_one (S : Set E) (x : E) :
    ‖fderiv ℝ (fun z : E => infDist z S) x‖ ≤ 1 :=
  norm_fderiv_le_of_lipschitz ℝ (lipschitz_infDist_pt S)

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The literal total distance derivative is globally Borel measurable. -/
theorem measurable_fderiv_infDist (S : Set E) :
    Measurable (fderiv ℝ (fun z : E => infDist z S)) :=
  measurable_fderiv ℝ _

variable [FiniteDimensional ℝ E]

/-- In finite dimensions the actual derivative is strongly measurable for
every ambient measure, including away from the reach neighborhood. -/
theorem aestronglyMeasurable_fderiv_infDist (S : Set E) (μ : Measure E) :
    AEStronglyMeasurable (fderiv ℝ (fun z : E => infDist z S)) μ :=
  (measurable_fderiv_infDist S).aestronglyMeasurable

/-- Global boundedness and measurability give local integrability of the
actual total derivative, suitable for compact-kernel convolution. -/
theorem locallyIntegrable_fderiv_infDist (S : Set E) (μ : Measure E)
    [IsLocallyFiniteMeasure μ] :
    LocallyIntegrable (fderiv ℝ (fun z : E => infDist z S)) μ :=
  (memLp_top_of_bound (aestronglyMeasurable_fderiv_infDist S μ) 1
    (Filter.Eventually.of_forall (norm_fderiv_infDist_le_one S))).locallyIntegrable le_top

end GlobalDerivative

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.isOpen_positive_distance_tube,
      ``ExtendibilityPaper.Geometry.NearestPoint.contDiffOn_one_infDist,
      ``ExtendibilityPaper.Geometry.NearestPoint.contDiffAt_one_infDist,
      ``ExtendibilityPaper.Geometry.NearestPoint.norm_fderiv_infDist_le_one,
      ``ExtendibilityPaper.Geometry.NearestPoint.measurable_fderiv_infDist,
      ``ExtendibilityPaper.Geometry.NearestPoint.aestronglyMeasurable_fderiv_infDist,
      ``ExtendibilityPaper.Geometry.NearestPoint.locallyIntegrable_fderiv_infDist] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
