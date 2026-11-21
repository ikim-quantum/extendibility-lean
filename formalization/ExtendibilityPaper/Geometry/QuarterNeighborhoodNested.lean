import ExtendibilityPaper.Geometry.QuarterNeighborhoodSmoothing

/-!
# Buffered containments between actual smoothed complements

This compares the two independently constructed smooth regions themselves.
The larger complement retains a whole closed metric buffer in the smaller
complement, with a strict margin accounting for both smoothing errors.
No reach or manifold hypothesis is needed for these metric containments.
-/

noncomputable section
open Set Metric MeasureTheory Topology

namespace ExtendibilityPaper.Geometry.QuarterNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}

theorem inner_thickening_subset_interior (a : ℝ) (ha : 0 < a) :
    thickening (a/4-a/4096) S ⊆ interior (region S a ha) := by
  have hi : {x | definingFunction S a ha x < a/4} ⊆ interior (region S a ha) := by
    apply interior_maximal
      (fun x hx => show definingFunction S a ha x ≤ a/4 from (show _ < _ from hx).le)
      (isOpen_lt (contDiff_definingFunction S a ha).continuous continuous_const)
  exact (thickening_subset_smoothDistance_sublevel S (radius a) (radius_pos ha) (a/4)).trans hi

theorem exterior_avoids_inner_thickening (a : ℝ) (ha : 0 < a) :
    (interior (region S a ha))ᶜ ⊆ (thickening (a/4-a/4096) S)ᶜ :=
  compl_subset_compl.mpr (inner_thickening_subset_interior a ha)

/-- The entire smaller closed region lies strictly inside the larger
smoothed region; this is stronger than weak monotonicity. -/
theorem region_subset_interior_double (hS : IsCompact S) (hne : S.Nonempty)
    {a : ℝ} (ha : 0 < a) :
    region S a ha ⊆ interior (region S (2*a) (by positivity)) := by
  exact (region_trapping hS hne a ha).2.trans
    ((cthickening_subset_thickening' (by linarith : 0 < (2*a)/4-(2*a)/4096)
      (by linarith : a/4+a/4096 < (2*a)/4-(2*a)/4096) S).trans
        (inner_thickening_subset_interior (2*a) (by positivity)))

/-- Both smoothing errors are explicitly deducted from the original
distance gap before taking the complete closed buffer. -/
theorem exterior_buffer_disjoint (hne : S.Nonempty)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {A : Set E} (hA : IsCompact A)
    (havoid : A ⊆ (interior (region S b hb))ᶜ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmargin : a/4+a/4096+δ < b/4-b/4096) :
    Disjoint (cthickening δ A) (region S a ha) := by
  exact cthickening_disjoint_smoothDistanceSublevel (radius a) (radius_pos ha) hne hA
    (havoid.trans (exterior_avoids_inner_thickening b hb)) hδ hmargin

/-- The half-scale smoothed readout fits, with its full `2r` buffer,
outside the quarter-scale smoothed hole whenever `16r ≤ a`. -/
theorem half_exterior_buffer_disjoint (hne : S.Nonempty)
    {a : ℝ} (ha : 0 < a) {A : Set E} (hA : IsCompact A)
    (havoid : A ⊆ (interior (region S (2*a) (by positivity)))ᶜ)
    {r : ℝ} (hr : 0 ≤ r) (hra : 16*r ≤ a) :
    Disjoint (cthickening (2*r) A) (region S a ha) :=
  exterior_buffer_disjoint hne ha (by positivity : 0 < 2*a) hA havoid
    (by positivity) (by linarith)

theorem half_exterior_buffer_subset_quarter_exterior (hne : S.Nonempty)
    {a : ℝ} (ha : 0 < a) {X0 : Set E} (hX : IsCompact X0)
    {r : ℝ} (hr : 0 ≤ r) (hra : 16*r ≤ a) :
    X0 ∩ cthickening (2*r) (X0 \ interior (region S (2*a) (by positivity))) ⊆
      X0 \ interior (region S a ha) := by
  have hd := half_exterior_buffer_disjoint hne ha (hX.diff isOpen_interior)
    (fun _ hx => hx.2) hr hra
  intro x hx
  exact ⟨hx.1,fun hxi => disjoint_left.mp hd hx.2 (interior_subset hxi)⟩

end ExtendibilityPaper.Geometry.QuarterNeighborhood

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.inner_thickening_subset_interior,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.exterior_avoids_inner_thickening,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.region_subset_interior_double,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.exterior_buffer_disjoint,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.half_exterior_buffer_disjoint,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.half_exterior_buffer_subset_quarter_exterior] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
