import ExtendibilityPaper.Geometry.SmoothDistanceReferenceSublevel
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyTransfer
import ExtendibilityPaper.Geometry.SmoothDistanceSublevel

/-! # Actual small shifts of a smoothed-distance level

A fixed tiny kernel is retained while the level moves upward by a small
positive step. The shifted scalar function has the required value and
levelwise derivative bounds by direct convolution estimates. The resulting
actual smooth isotopy identifies both entire closed and strict sublevels,
and transfers roundifiability without changing the physical center.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDistanceLevelShift
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume:Measure E)]
variable {S:Set E} (hS:IsCompact S) (hne:S.Nonempty) (R:ℝ)
  (hreach:∀z∈thickening R S,∃!p:E,p∈S ∧ dist z p=infDist z S)
  {v a b η:ℝ} (hv:0<v) (hva:v≤a) (hab:a≤b) (hbR:b≤R/8)
  (hba:b-a≤v/32768) (hη:0<η) (hηv:η≤v/32768)

/-- The new level is expressed as the old level of this literal shifted function. -/
def shifted (S:Set E) (a b η:ℝ) (hη:0<η) (z:E) : ℝ :=
  smoothDistance S η hη z-(b-a)

theorem contDiff_shifted : ContDiff ℝ ∞ (shifted S a b η hη) :=
  (contDiff_smoothDistance S η hη).sub contDiff_const

include hab hba hηv in
/-- The total value perturbation is at most one auxiliary correction radius,
and therefore satisfies the reference-isotopy budget. -/
theorem shifted_value_error (z:E) :
    |shifted S a b η hη z-infDist z S|≤11*(v/16384) := by
  have he:=abs_le.mp (smoothDistance_error_le S η hη z)
  unfold shifted
  apply abs_le.mpr
  constructor <;> linarith [he.1,he.2]

include hva hab hba hηv in
/-- Every point of the shifted level lies in the proved derivative band
around the original level a. -/
theorem shifted_level_mem_band {z:E} (hz:shifted S a b η hη z=a) :
    z∈distanceLevelBand S a := by
  have he:=abs_le.mp (smoothDistance_error_le S η hη z)
  unfold shifted at hz
  constructor <;> linarith [he.1,he.2]

include hS hreach hv hva hab hbR hba hηv in
/-- The derivative is unchanged by the scalar level shift. Comparing its
actual mollifier with the auxiliary one gives the required error directly. -/
theorem shifted_derivative_error {z:E} (hz:shifted S a b η hη z=a) :
    ‖fderiv ℝ (shifted S a b η hη) z-
      fderiv ℝ (smoothDistance S (v/16384) (by positivity)) z‖≤(5/16:ℝ) := by
  have ha:0<a:=hv.trans_le hva
  have haR:a≤R/8:=hab.trans hbR
  have hband:=shifted_level_mem_band hva hab hba hη hηv hz
  have h1:=fderiv_smoothDistance_error_le_on_band hS R hreach ha haR η hη
    (by linarith : η≤a/64) hband
  have h2:=fderiv_smoothDistance_error_le_on_band hS R hreach ha haR
    (v/16384) (by positivity) (by linarith : v/16384≤a/64) hband
  have hd:fderiv ℝ (shifted S a b η hη) z=fderiv ℝ (smoothDistance S η hη) z := by
    exact (((contDiff_smoothDistance S η hη).differentiable (by simp) z).hasFDerivAt.sub_const (b-a)).fderiv
  rw [hd]
  calc
    _ ≤ ‖fderiv ℝ (smoothDistance S η hη) z-fderiv ℝ (fun y=>infDist y S) z‖+
        ‖fderiv ℝ (fun y=>infDist y S) z-fderiv ℝ (smoothDistance S (v/16384) (by positivity)) z‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 8*η/a+8*(v/16384)/a := add_le_add h1 (by simpa only [norm_sub_rev] using h2)
    _ ≤ 5/16 := by
      rw [←add_div]
      apply (div_le_iff₀ ha).mpr
      linarith

/-- The constructed global all-time level-shift isotopy. -/
def isotopy (u:ℝ) : E ≃ₘ[ℝ] E :=
  SmoothDistanceReference.isotopy hS hne R hreach (hv.trans_le hva) (hab.trans hbR)
    (by positivity : 0<v/16384) (by linarith : v/16384≤a/16384)
    hη (by linarith : η≤v/16384) (contDiff_shifted (S:=S) (a:=a) (b:=b) hη)
    (shifted_value_error hab hba hη hηv)
    (fun _ hz=>shifted_derivative_error hS R hreach hv hva hab hbR hba hη hηv hz) u

theorem contDiff_isotopy :
    ContDiff ℝ ∞ (fun p:ℝ×E=>isotopy hS hne R hreach hv hva hab hbR hba hη hηv p.1 p.2) :=
  SmoothDistanceReference.contDiff_isotopy _ _ _ _ _ _ _ _ _ _ _ _ _

theorem contDiff_isotopy_symm :
    ContDiff ℝ ∞ (fun p:ℝ×E=>(isotopy hS hne R hreach hv hva hab hbR hba hη hηv p.1).symm p.2) :=
  SmoothDistanceReference.contDiff_isotopy_symm _ _ _ _ _ _ _ _ _ _ _ _ _

theorem isotopy_zero (z:E) :
    isotopy hS hne R hreach hv hva hab hbR hba hη hηv 0 z=z :=
  SmoothDistanceReference.isotopy_zero _ _ _ _ _ _ _ _ _ _ _ _ _ z

/-- A common physical support for the whole step, expressed using the original set. -/
theorem isotopy_fixed (u:ℝ) {z:E} (hz:z∉cthickening (2*a) S) :
    isotopy hS hne R hreach hv hva hab hbR hba hη hηv u z=z :=
  SmoothDistanceReference.isotopy_fixed_outside_patch _ _ _ _ _ _ _ _ _ _ _ _ _ u hz

/-- Exact image of the full closed sublevel under the same actual map. -/
theorem isotopy_one_image_sublevel :
    isotopy hS hne R hreach hv hva hab hbR hba hη hηv 1 ''
      smoothDistanceSublevel S a η hη=smoothDistanceSublevel S b η hη := by
  have hh:=SmoothDistanceReference.isotopy_one_image_sublevel hS hne R hreach
    (hv.trans_le hva) (hab.trans hbR) (by positivity : 0<v/16384)
    (by linarith : v/16384≤a/16384) hη (by linarith : η≤v/16384)
    (contDiff_shifted (S:=S) (a:=a) (b:=b) hη)
    (shifted_value_error hab hba hη hηv)
    (fun _ hz=>shifted_derivative_error hS R hreach hv hva hab hbR hba hη hηv hz)
  calc
    _ = {z:E | shifted S a b η hη z ≤ a} := hh
    _ = smoothDistanceSublevel S b η hη := by
      ext z
      change smoothDistance S η hη z-(b-a)≤a ↔ smoothDistance S η hη z≤b
      constructor <;> intro h <;> linarith

/-- Exact strict-sublevel image; no frontier or interior convention is lost. -/
theorem isotopy_one_image_strictSublevel :
    isotopy hS hne R hreach hv hva hab hbR hba hη hηv 1 ''
      {z:E|smoothDistance S η hη z<a}={z:E|smoothDistance S η hη z<b} := by
  have hh:=SmoothDistanceReference.isotopy_one_image_strictSublevel hS hne R hreach
    (hv.trans_le hva) (hab.trans hbR) (by positivity : 0<v/16384)
    (by linarith : v/16384≤a/16384) hη (by linarith : η≤v/16384)
    (contDiff_shifted (S:=S) (a:=a) (b:=b) hη)
    (shifted_value_error hab hba hη hηv)
    (fun _ hz=>shifted_derivative_error hS R hreach hv hva hab hbR hba hη hηv hz)
  calc
    _ = {z:E | shifted S a b η hη z < a} := hh
    _ = {z:E | smoothDistance S η hη z < b} := by
      ext z
      change smoothDistance S η hη z-(b-a)<a ↔ smoothDistance S η hη z<b
      constructor <;> intro h <;> linarith

include hS hne hreach hv hva hab hbR hba hηv in
/-- A small upward step preserves actual exact roundifiability, at the
same physical center, by a constructed compactly supported smooth isotopy. -/
theorem roundifiable {c:E}
    (hround:SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel S a η hη)
      {z:E|smoothDistance S η hη z<a} c) :
    SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel S b η hη)
      {z:E|smoothDistance S η hη z<b} c :=
  SmoothRoundIsotopy.of_image hround (isotopy hS hne R hreach hv hva hab hbR hba hη hηv)
    (contDiff_isotopy hS hne R hreach hv hva hab hbR hba hη hηv)
    (isotopy_zero hS hne R hreach hv hva hab hbR hba hη hηv)
    (hS.cthickening (r:=2*a))
    (fun u _z hz=>isotopy_fixed hS hne R hreach hv hva hab hbR hba hη hηv u hz)
    (isotopy_one_image_sublevel hS hne R hreach hv hva hab hbR hba hη hηv)
    (isotopy_one_image_strictSublevel hS hne R hreach hv hva hab hbR hba hη hηv)

end ExtendibilityPaper.Geometry.SmoothDistanceLevelShift

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.shifted,
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.contDiff_shifted,
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.shifted_value_error,
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.shifted_level_mem_band,
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.shifted_derivative_error,
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.isotopy,
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.contDiff_isotopy,
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.contDiff_isotopy_symm,
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.isotopy_zero,
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.isotopy_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.isotopy_one_image_sublevel,
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.isotopy_one_image_strictSublevel,
      ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.roundifiable] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
