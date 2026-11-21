import ExtendibilityPaper.Geometry.SmoothDistanceSublevel
import ExtendibilityPaper.Geometry.SmoothDistanceReach
import ExtendibilityPaper.Geometry.SmoothDistanceLevelHomeomorph

/-!
# A concrete smoothing chosen before the microscopic scale

At geometric scale `a`, smooth the quarter-neighborhood using the fixed
mollifier radius `a/4096`. This construction depends on no later microscopic
radius or Hamiltonian. Its actual boundary has reach at least `a/512`, and
its normal derivative is at most `128/a`.
-/

noncomputable section
open Set Metric MeasureTheory Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.QuarterNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)]

def radius (a : ℝ) : ℝ := a/4096

theorem radius_pos {a : ℝ} (ha : 0 < a) : 0 < radius a := by
  dsimp [radius]
  positivity

def definingFunction (S : Set E) (a : ℝ) (ha : 0 < a) : E → ℝ :=
  smoothDistance S (radius a) (radius_pos ha)

def region (S : Set E) (a : ℝ) (ha : 0 < a) : Set E :=
  smoothDistanceSublevel S (a/4) (radius a) (radius_pos ha)

theorem contDiff_definingFunction (S : Set E) (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (definingFunction S a ha) :=
  contDiff_smoothDistance S (radius a) (radius_pos ha)

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem region_eq (S : Set E) (a : ℝ) (ha : 0 < a) :
    region S a ha = {x | definingFunction S a ha x ≤ a/4} := rfl

theorem isCompact_region {S : Set E} (hS : IsCompact S) (hne : S.Nonempty)
    (a : ℝ) (ha : 0 < a) : IsCompact (region S a ha) :=
  isCompact_smoothDistanceSublevel hS hne (a/4) (radius a) (radius_pos ha)

theorem region_trapping {S : Set E} (hS : IsCompact S) (hne : S.Nonempty)
    (a : ℝ) (ha : 0 < a) :
    cthickening (a/4-a/4096) S ⊆ region S a ha ∧
      region S a ha ⊆ cthickening (a/4+a/4096) S := by
  exact ⟨cthickening_subset_smoothDistanceSublevel hS (a/4) (radius a)
    (radius_pos ha) (by dsimp [radius]; linarith),
    smoothDistanceSublevel_subset_cthickening hS hne (a/4) (radius a) (radius_pos ha)⟩

variable {S : Set E} (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
  {a : ℝ} (ha : 0 < a) (haR : a ≤ R/2)

include hS R hreach haR in
theorem interior_region :
    interior (region S a ha) = {x | definingFunction S a ha x < a/4} :=
  interior_smoothDistanceSublevel hS R hreach (by positivity : 0 < a/4)
    (by linarith) (radius a) (radius_pos ha) (by dsimp [radius]; linarith)

include hS R hreach haR in
theorem frontier_region :
    frontier (region S a ha) = {x | definingFunction S a ha x = a/4} :=
  frontier_smoothDistanceSublevel hS R hreach (by positivity : 0 < a/4)
    (by linarith) (radius a) (radius_pos ha) (by dsimp [radius]; linarith)

include hS R hreach haR in
theorem frontier_regular {x : E} (hx : x ∈ frontier (region S a ha)) :
    (1/2 : ℝ) ≤ ‖fderiv ℝ (definingFunction S a ha) x‖ ∧
      ‖SmoothLevel.normal (definingFunction S a ha) x‖ = 1 ∧
      ‖fderiv ℝ (SmoothLevel.normal (definingFunction S a ha)) x‖ ≤ 128/a := by
  rw [frontier_region hS R hreach ha haR] at hx
  have h := smoothDistance_level_regular hS R hreach (by positivity : 0 < a/4)
    (by linarith) (radius a) (radius_pos ha) (by dsimp [radius]; linarith) hx
  simpa only [definingFunction, show 32/(a/4) = 128/a by ring] using h

include hS R hreach haR in
theorem frontier_reach (hne : S.Nonempty) :
    ∀ z ∈ thickening (a/512) (frontier (region S a ha)),
      ∃! p : E, p ∈ frontier (region S a ha) ∧
        dist z p = infDist z (frontier (region S a ha)) := by
  rw [frontier_region hS R hreach ha haR]
  have h := smoothDistance_level_reach hS hne R hreach (by positivity : 0 < a/4)
    (by linarith) (radius a) (radius_pos ha) (by dsimp [radius]; linarith)
  simpa only [definingFunction, mem_ofPred_eq, show a/4/128 = a/512 by ring] using h

/-- The level homeomorphism is the actual normal graph, selected without a
microscopic scale. Its codomain is the literal boundary of the new region. -/
def frontierHomeomorph :
    {x : E | infDist x S = a/4} ≃ₜ frontier (region S a ha) :=
  (smoothDistanceLevelHomeomorph hS R hreach (by positivity : 0 < a/4)
    (by linarith) (radius a) (radius_pos ha) (by dsimp [radius]; linarith)).trans
      (Homeomorph.setCongr (frontier_region hS R hreach ha haR).symm)

theorem frontierHomeomorph_displacement_le (x : {x : E | infDist x S = a/4}) :
    dist (frontierHomeomorph hS R hreach ha haR x).val x.val ≤ a/4096 := by
  exact smoothDistanceLevelHomeomorph_displacement_le hS R hreach
    (by positivity : 0 < a/4) (by linarith) (radius a) (radius_pos ha)
    (by dsimp [radius]; linarith) x

omit hS R hreach haR in
/-- Even the whole closed `2r` buffer avoids the smoothed closed region.
The positive margin absorbs the smoothing error uniformly. -/
theorem readout_buffer_disjoint (hne : S.Nonempty) {A : Set E} (hA : IsCompact A)
    (havoid : A ⊆ (thickening (a/2) S)ᶜ) {r : ℝ} (hr : 0 ≤ r) (hra : 16*r ≤ a) :
    Disjoint (cthickening (2*r) A) (region S a ha) := by
  apply cthickening_disjoint_smoothDistanceSublevel (radius a) (radius_pos ha) hne hA havoid
    (by positivity : 0 ≤ 2*r)
  dsimp [radius]
  linarith

end ExtendibilityPaper.Geometry.QuarterNeighborhood

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.contDiff_definingFunction,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.isCompact_region,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.region_trapping,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.interior_region,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.frontier_region,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.frontier_regular,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.frontier_reach,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.frontierHomeomorph,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.frontierHomeomorph_displacement_le,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.readout_buffer_disjoint] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
