import ExtendibilityPaper.Geometry.SmoothDistanceRegularLevel
import ExtendibilityPaper.Geometry.SmoothSublevelFrontier
import ExtendibilityPaper.Geometry.NeighborhoodComplementMargin

/-!
# The actual compact regions bounded by smoothed distance levels

The closed sublevel of the concrete mollified distance is compact and lies
between explicit closed metric neighborhoods. Reach proves its boundary is
exactly the regular level. Quantitative complement margins apply to these
literal regions, including their boundaries.
-/

noncomputable section
open Set Metric MeasureTheory Topology

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}

def smoothDistanceSublevel (S : Set E) (w ρ : ℝ) (hρ : 0 < ρ) : Set E :=
  {x | smoothDistance S ρ hρ x ≤ w}

theorem isClosed_smoothDistanceSublevel (S : Set E) (w ρ : ℝ) (hρ : 0 < ρ) :
    IsClosed (smoothDistanceSublevel S w ρ hρ) :=
  isClosed_le (contDiff_smoothDistance S ρ hρ).continuous continuous_const

theorem smoothDistanceSublevel_subset_cthickening (hS : IsCompact S) (hne : S.Nonempty)
    (w ρ : ℝ) (hρ : 0 < ρ) :
    smoothDistanceSublevel S w ρ hρ ⊆ cthickening (w+ρ) S := by
  intro x hx
  have he := (abs_le.mp (smoothDistance_error_le S ρ hρ x)).1
  obtain ⟨p,hp,hpdist⟩ := hS.exists_infDist_eq_dist hne x
  apply mem_cthickening_of_dist_le x p (w+ρ) S hp
  change smoothDistance S ρ hρ x ≤ w at hx
  rw [← hpdist]
  linarith

theorem cthickening_subset_smoothDistanceSublevel (hS : IsCompact S)
    (w ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w) :
    cthickening (w-ρ) S ⊆ smoothDistanceSublevel S w ρ hρ := by
  rw [hS.cthickening_eq_biUnion_closedBall (sub_nonneg.mpr hρw)]
  intro x hx
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
  have hd := (infDist_le_dist_of_mem hp).trans (mem_closedBall.mp hxp)
  have he := (abs_le.mp (smoothDistance_error_le S ρ hρ x)).2
  change smoothDistance S ρ hρ x ≤ w
  linarith

theorem isCompact_smoothDistanceSublevel (hS : IsCompact S) (hne : S.Nonempty)
    (w ρ : ℝ) (hρ : 0 < ρ) : IsCompact (smoothDistanceSublevel S w ρ hρ) :=
  hS.cthickening.of_isClosed_subset (isClosed_smoothDistanceSublevel S w ρ hρ)
    (smoothDistanceSublevel_subset_cthickening hS hne w ρ hρ)

variable (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
  {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
  (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)

include hS R hreach hw hwR hρw in
theorem interior_smoothDistanceSublevel :
    interior (smoothDistanceSublevel S w ρ hρ) = {x | smoothDistance S ρ hρ x < w} := by
  apply SmoothLevel.interior_closedSublevel (contDiff_smoothDistance S ρ hρ).continuous
  intro x hx hz
  have hb := (smoothDistance_level_regular hS R hreach hw hwR ρ hρ hρw hx).1
  rw [hz,norm_zero] at hb
  norm_num at hb

include hS R hreach hw hwR hρw in
theorem frontier_smoothDistanceSublevel :
    frontier (smoothDistanceSublevel S w ρ hρ) = {x | smoothDistance S ρ hρ x = w} := by
  apply SmoothLevel.frontier_closedSublevel (contDiff_smoothDistance S ρ hρ).continuous
  intro x hx hz
  have hb := (smoothDistance_level_regular hS R hreach hw hwR ρ hρ hρw hx).1
  rw [hz,norm_zero] at hb
  norm_num at hb

omit hS R hreach hw hwR hρw in
/-- A closed buffer of a compact readout avoids the entire smoothed closed
region when the original distance margin strictly exceeds the smoothing error. -/
theorem cthickening_disjoint_smoothDistanceSublevel (hne : S.Nonempty)
    {A : Set E} (hA : IsCompact A)
    {b δ : ℝ} (havoid : A ⊆ (thickening b S)ᶜ) (hδ : 0 ≤ δ)
    (hmargin : w+ρ+δ < b) :
    Disjoint (cthickening δ A) (smoothDistanceSublevel S w ρ hρ) := by
  apply disjoint_left.mpr
  intro x hx hxS
  rw [hA.cthickening_eq_biUnion_closedBall hδ] at hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
  have hav := havoid hy
  have hnear : x ∈ thickening (b-δ) S := by
    apply (mem_thickening_iff_infDist_lt hne).mpr
    have he := (abs_le.mp (smoothDistance_error_le S ρ hρ x)).1
    change smoothDistance S ρ hρ x ≤ w at hxS
    linarith
  exact NeighborhoodComplement.not_mem_thickening_of_dist_le hav
    (mem_closedBall.mp hxy) (by linarith : (b-δ)+δ ≤ b) hnear

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.isCompact_smoothDistanceSublevel,
      ``ExtendibilityPaper.Geometry.cthickening_subset_smoothDistanceSublevel,
      ``ExtendibilityPaper.Geometry.smoothDistanceSublevel_subset_cthickening,
      ``ExtendibilityPaper.Geometry.interior_smoothDistanceSublevel,
      ``ExtendibilityPaper.Geometry.frontier_smoothDistanceSublevel,
      ``ExtendibilityPaper.Geometry.cthickening_disjoint_smoothDistanceSublevel] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
