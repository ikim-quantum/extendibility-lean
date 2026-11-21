import ExtendibilityPaper.Geometry.SmoothDistanceReferenceCoverage

/-! # Coverage for a prescribed smoothed-distance kernel

The target kernel σ is retained unchanged. An arbitrarily fine reference
kernel η covers its whole level by actual normal coordinates, and the two
sublevels have the same side outside the reference tube. Coverage follows
from the proved raw-normal intermediate-value argument with radius σ/11.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDistanceKernel
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume:Measure E)]
variable {S:Set E} (hS:IsCompact S) (hne:S.Nonempty) (R:ℝ)
  (hreach:∀z∈thickening R S,∃!p:E,p∈S ∧ dist z p=infDist z S)
  {w σ η:ℝ} (hw:0<w) (hwR:w≤R/8)
  (hσ:0<σ) (hσw:σ≤w/1024) (hη:0<η) (hησ:η≤σ/32)

include hS hreach hw hwR hσ hσw hησ in
/-- The whole target error band lies in the actual finer-kernel normal tube. -/
theorem mem_reference_tube_of_band {z:E} (hz:|infDist z S-w|≤σ) :
    z∈thickening (w/128) {x:E|smoothDistance S η hη x=w} :=
  SmoothDistanceReference.mem_reference_tube hS R hreach hw hwR
    (by positivity : 0<σ/11) (by linarith : σ/11≤w/4096) hη
    (by linarith : η≤σ/11) (by linarith : |infDist z S-w|≤11*(σ/11))

include hS hne hreach hw hwR hσ hσw hησ in
/-- The actual nearest reference point has normal height at most 12σ/11. -/
theorem reference_coordinates_of_band {z:E} (hz:|infDist z S-w|≤σ) :
    ∃x:{x:E|smoothDistance S η hη x=w},∃t:ℝ,
      |t|≤12*σ/11 ∧ z=x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val := by
  obtain ⟨x,t,ht,he⟩:=SmoothDistanceReference.exists_reference_normal_coordinates
    hS R hreach hw hwR (by positivity : 0<σ/11) (by linarith : σ/11≤w/4096)
    hη (by linarith : η≤σ/11) hne (by linarith : |infDist z S-w|≤11*(σ/11))
  exact ⟨x,t,by linarith,he⟩

include hS hreach hw hwR hσw hησ in
/-- Every point of the unchanged σ-level is covered by the η-normal chart. -/
theorem target_level_mem_reference_tube {z:E} (hz:smoothDistance S σ hσ z=w) :
    z∈thickening (w/128) {x:E|smoothDistance S η hη x=w} := by
  have hb:|infDist z S-w|≤σ:=by
    have hh:=smoothDistance_error_le S σ hσ z
    rw [hz] at hh
    simpa only [abs_sub_comm] using hh
  exact mem_reference_tube_of_band hS R hreach hw hwR hσ hσw hη hησ hb

include hS hne hreach hw hwR hσ hσw hησ in
/-- Genuine target-level coordinates with both the crossing-height and
full normal-tube bounds needed by the actual graph deformation. -/
theorem target_level_reference_coordinates {z:E} (hz:smoothDistance S σ hσ z=w) :
    ∃x:{x:E|smoothDistance S η hη x=w},∃t:ℝ,
      |t|<2*σ ∧ |t|<w/128 ∧
      z=x.val+t • SmoothLevel.normal (smoothDistance S η hη) x.val := by
  have hb:|infDist z S-w|≤σ:=by
    have hh:=smoothDistance_error_le S σ hσ z
    rw [hz] at hh
    simpa only [abs_sub_comm] using hh
  obtain ⟨x,t,ht,he⟩:=reference_coordinates_of_band hS hne R hreach hw hwR hσ hσw hη hησ hb
  exact ⟨x,t,by linarith,by linarith,he⟩

include hS hreach hw hwR hσw hησ in
/-- A disagreement of either closed or strict sublevel signs would put the
raw distance in the already covered band, so both sides agree off the tube. -/
theorem sublevel_iff_outside_tube {z:E}
    (hz:z∉thickening (w/128) {x:E|smoothDistance S η hη x=w}) :
    (smoothDistance S σ hσ z≤w↔smoothDistance S η hη z≤w) ∧
    (smoothDistance S σ hσ z<w↔smoothDistance S η hη z<w) := by
  have hs:=abs_le.mp (smoothDistance_error_le S σ hσ z)
  have he:=abs_le.mp (smoothDistance_error_le S η hη z)
  have hnot:¬|infDist z S-w|≤σ:=fun h=>hz
    (mem_reference_tube_of_band hS R hreach hw hwR hσ hσw hη hησ h)
  constructor <;> constructor <;> intro h <;> by_contra hn
  all_goals apply hnot; apply abs_le.mpr; constructor <;> push Not at hn <;> linarith

end ExtendibilityPaper.Geometry.SmoothDistanceKernel
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.mem_reference_tube_of_band,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.reference_coordinates_of_band,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.target_level_mem_reference_tube,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.target_level_reference_coordinates,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.sublevel_iff_outside_tube] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
