import ExtendibilityPaper.Geometry.NearestPointNestedComparison
import ExtendibilityPaper.Geometry.SmoothDistanceRegularLevel

/-!
# Comparing the actual smoothed distance derivatives of nested sets

The raw comparison follows from reach and nearest-point geometry. The
concrete convolution derivative differs from the raw distance derivative by
at most `8ρ/w` on each positive band. A gap between the two actual smoothed
distances therefore suffices to control their actual derivatives.
-/

noncomputable section
open Set Metric MeasureTheory

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S T : Set E}

/-- Uniform convolution errors turn a smoothed-distance gap into a raw
distance gap. This elementary bound does not itself require reach or nesting. -/
theorem infDist_gap_le_of_smoothDistance_gap (ρ : ℝ) (hρ : 0 < ρ)
    {z : E} {δ : ℝ}
    (hgap : smoothDistance S ρ hρ z-smoothDistance T ρ hρ z ≤ δ) :
    infDist z S-infDist z T ≤ δ+2*ρ := by
  have hS := abs_le.mp (smoothDistance_error_le S ρ hρ z)
  have hT := abs_le.mp (smoothDistance_error_le T ρ hρ z)
  linarith

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
/-- The actual distance derivatives are close when nested-set distances
have a sufficiently small relative gap inside their common positive band. -/
theorem fderiv_infDist_nested_norm_le_on_band (hS : IsCompact S) (hT : IsCompact T)
    (R : ℝ)
    (hreachS : ∀ x ∈ thickening R S,
      ∃! q : E,q ∈ S ∧ dist x q = infDist x S)
    (hreachT : ∀ x ∈ thickening R T,
      ∃! q : E,q ∈ T ∧ dist x q = infDist x T)
    (hST : S ⊆ T) {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    {z : E} (hzS : z ∈ distanceLevelBand S w) (hzT : z ∈ distanceLevelBand T w)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : infDist z S-infDist z T ≤ ε^2*infDist z T/4) :
    ‖fderiv ℝ (fun x => infDist x S) z-fderiv ℝ (fun x => infDist x T) z‖ ≤ ε := by
  have hneS : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · have hh := hzS.1
      simp only [he,infDist_empty] at hh
      linarith
    · exact hne
  have horder : infDist z T ≤ infDist z S := infDist_le_infDist_of_subset hST hneS
  have hdT : 0 < infDist z T := (half_pos hw).trans_le hzT.1
  have hsq := NearestPoint.fderiv_infDist_nested_sq_le hS hT
    (by linarith : 0 < R) hreachS hreachT hST hdT horder (by linarith [hzS.2])
  have hb : 4*(infDist z S-infDist z T)/infDist z T ≤ ε^2 := by
    apply (div_le_iff₀ hdT).mpr
    linarith
  have hh := hsq.trans hb
  nlinarith [norm_nonneg
    (fderiv ℝ (fun x => infDist x S) z-fderiv ℝ (fun x => infDist x T) z)]

/-- The two concrete convolution derivatives inherit the raw comparison,
with the sum of the two proved smoothing errors. -/
theorem fderiv_smoothDistance_nested_le_of_raw_gap (hS : IsCompact S) (hT : IsCompact T)
    (R : ℝ)
    (hreachS : ∀ x ∈ thickening R S,
      ∃! q : E,q ∈ S ∧ dist x q = infDist x S)
    (hreachT : ∀ x ∈ thickening R T,
      ∃! q : E,q ∈ T ∧ dist x q = infDist x T)
    (hST : S ⊆ T) {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : E} (hzS : z ∈ distanceLevelBand S w) (hzT : z ∈ distanceLevelBand T w)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : infDist z S-infDist z T ≤ ε^2*infDist z T/4) :
    ‖fderiv ℝ (smoothDistance S ρ hρ) z-fderiv ℝ (smoothDistance T ρ hρ) z‖ ≤
      ε+16*ρ/w := by
  have hraw := fderiv_infDist_nested_norm_le_on_band hS hT R hreachS hreachT
    hST hw hwR hzS hzT hε hgap
  have herrorS := fderiv_smoothDistance_error_le_on_band hS R hreachS hw hwR ρ hρ hρw hzS
  have herrorT := fderiv_smoothDistance_error_le_on_band hT R hreachT hw hwR ρ hρ hρw hzT
  have htri1 := dist_triangle (fderiv ℝ (smoothDistance S ρ hρ) z)
    (fderiv ℝ (fun x => infDist x S) z) (fderiv ℝ (smoothDistance T ρ hρ) z)
  have htri2 := dist_triangle (fderiv ℝ (fun x => infDist x S) z)
    (fderiv ℝ (fun x => infDist x T) z) (fderiv ℝ (smoothDistance T ρ hρ) z)
  simp only [dist_eq_norm] at htri1 htri2
  rw [norm_sub_rev (fderiv ℝ (fun x => infDist x T) z)
    (fderiv ℝ (smoothDistance T ρ hρ) z)] at htri2
  rw [show 16*ρ/w = 8*ρ/w+8*ρ/w by ring]
  linarith

/-- The hypotheses involve only the actual smoothed distances, the
specified positive band and the proved reach of the two nested sets. -/
theorem fderiv_smoothDistance_nested_le_of_smooth_gap (hS : IsCompact S) (hT : IsCompact T)
    (R : ℝ)
    (hreachS : ∀ x ∈ thickening R S,
      ∃! q : E,q ∈ S ∧ dist x q = infDist x S)
    (hreachT : ∀ x ∈ thickening R T,
      ∃! q : E,q ∈ T ∧ dist x q = infDist x T)
    (hST : S ⊆ T) {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : E} (hzS : z ∈ distanceLevelBand S w) (hzT : z ∈ distanceLevelBand T w)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hgap : smoothDistance S ρ hρ z-smoothDistance T ρ hρ z ≤ δ)
    (hbudget : δ+2*ρ ≤ ε^2*w/8) :
    ‖fderiv ℝ (smoothDistance S ρ hρ) z-fderiv ℝ (smoothDistance T ρ hρ) z‖ ≤
      ε+16*ρ/w := by
  apply fderiv_smoothDistance_nested_le_of_raw_gap hS hT R hreachS hreachT
    hST hw hwR ρ hρ hρw hzS hzT hε
  have hb := infDist_gap_le_of_smoothDistance_gap ρ hρ hgap
  have hm := mul_le_mul_of_nonneg_left hzT.1 (sq_nonneg ε)
  linarith

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.infDist_gap_le_of_smoothDistance_gap,
      ``ExtendibilityPaper.Geometry.fderiv_infDist_nested_norm_le_on_band,
      ``ExtendibilityPaper.Geometry.fderiv_smoothDistance_nested_le_of_raw_gap,
      ``ExtendibilityPaper.Geometry.fderiv_smoothDistance_nested_le_of_smooth_gap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
