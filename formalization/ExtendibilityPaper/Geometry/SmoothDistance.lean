import ExtendibilityPaper.Geometry.NormalizedConvolutionLipschitz
import ExtendibilityPaper.Geometry.NearestPointLevelTube

/-!
# A concrete smooth approximation of distance

A normalized compact bump of radius `ρ` smooths the global distance function.
The resulting function is C∞, remains 1-Lipschitz, and differs from distance
by at most `ρ`. Its levels are quantitatively trapped near the original
distance levels. Reach supplies actual crossings of each original normal
ray; uniqueness and curvature control require derivative estimates separately.
-/

noncomputable section
open Set Metric MeasureTheory Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A literal bump with inner radius `ρ/2` and support radius `ρ`. -/
def distanceMollifier (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : E) where
  rIn := ρ/2
  rOut := ρ
  rIn_pos := half_pos hρ
  rIn_lt_rOut := by linarith

/-- Smooth distance is this particular normalized convolution. -/
def smoothDistance (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) : E → ℝ :=
  normalizedConvolution (distanceMollifier ρ hρ) (fun x => infDist x S)

theorem contDiff_smoothDistance (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (smoothDistance S ρ hρ) :=
  normalizedConvolution_contDiff _ (continuous_infDist_pt S).locallyIntegrable

theorem lipschitz_smoothDistance (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) :
    LipschitzWith 1 (smoothDistance S ρ hρ) :=
  normalizedConvolution_lipschitz _ (lipschitz_infDist_pt S)

theorem smoothDistance_error_le (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) (x : E) :
    |smoothDistance S ρ hρ x - infDist x S| ≤ ρ := by
  have hh := dist_normalizedConvolution_le (distanceMollifier ρ hρ)
    (lipschitz_infDist_pt S) x
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, distanceMollifier, smoothDistance] using hh

theorem thickening_subset_smoothDistance_sublevel (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) (w : ℝ) :
    thickening (w-ρ) S ⊆ {x | smoothDistance S ρ hρ x < w} := by
  intro x hx
  obtain ⟨q,hq,hxq⟩ := mem_thickening_iff.mp hx
  have hd := (infDist_le_dist_of_mem hq).trans_lt hxq
  have he := (abs_le.mp (smoothDistance_error_le S ρ hρ x)).2
  change smoothDistance S ρ hρ x < w
  linarith

theorem smoothDistance_sublevel_subset_thickening {S : Set E} (hne : S.Nonempty)
    (ρ : ℝ) (hρ : 0 < ρ) (w : ℝ) :
    {x | smoothDistance S ρ hρ x < w} ⊆ thickening (w+ρ) S := by
  intro x hx
  apply (mem_thickening_iff_infDist_lt hne).mpr
  have he := (abs_le.mp (smoothDistance_error_le S ρ hρ x)).1
  change smoothDistance S ρ hρ x < w at hx
  linarith

/-- Every point of the actual smoothed level remains in a closed distance
band of width `2ρ`; no regular-level assertion is presupposed. -/
theorem smoothDistance_level_distance_bounds {S : Set E} (ρ : ℝ) (hρ : 0 < ρ)
    {w : ℝ} {x : E} (hx : smoothDistance S ρ hρ x = w) :
    w-ρ ≤ infDist x S ∧ infDist x S ≤ w+ρ := by
  have he := abs_le.mp (smoothDistance_error_le S ρ hρ x)
  rw [hx] at he
  constructor <;> linarith

/-- A smoothed level of a nonempty compact set is an actual compact set.
No regularity or manifold structure of that level is assumed. -/
theorem isCompact_smoothDistance_level {S : Set E} (hS : IsCompact S) (hne : S.Nonempty)
    (ρ : ℝ) (hρ : 0 < ρ) (w : ℝ) : IsCompact {x | smoothDistance S ρ hρ x = w} := by
  apply hS.cthickening.of_isClosed_subset
    (isClosed_eq (contDiff_smoothDistance S ρ hρ).continuous continuous_const)
  intro x hx
  have hd := (smoothDistance_level_distance_bounds ρ hρ hx).2
  obtain ⟨p,hp,hpdist⟩ := hS.exists_infDist_eq_dist hne x
  exact mem_cthickening_of_dist_le x p (w+ρ) S hp (hpdist.symm.trans_le hd)

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
/-- Every positive distance level of a nonempty compact set is nonempty
in a nontrivial finite-dimensional real space. -/
theorem nonempty_infDist_level [Nontrivial E] {S : Set E}
    (hS : IsCompact S) (hne : S.Nonempty) {w : ℝ} (hw : 0 < w) :
    {x : E | infDist x S = w}.Nonempty := by
  have hc : IsCompact (closure (thickening w S)) := by
    rw [closure_thickening hw]
    exact hS.cthickening
  have hproper : thickening w S ≠ univ := by
    intro he
    apply hc.ne_univ
    rw [he,closure_univ]
  have hn : (thickening w S).Nonempty := hne.mono (self_subset_thickening hw _)
  have hf := nonempty_frontier_iff.mpr ⟨hn,hproper⟩
  rwa [NearestPoint.frontier_thickening_eq_infDist_level S hw] at hf

/-- Actual original normal rays meet the smoothed level within `2ρ`.
This existence proof uses the proved reach ray, not a postulated chart. -/
theorem exists_smoothDistance_level_on_normal {S : Set E} (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E, p ∈ S ∧ dist z p = infDist z S)
    (ρ : ℝ) (hρ : 0 < ρ) {w : ℝ} (hρw : 2*ρ < w) (hwR : w+2*ρ < R)
    {x : E} (hx : infDist x S = w) :
    ∃ t ∈ Icc (-(2*ρ)) (2*ρ),
      smoothDistance S ρ hρ (x+t • NearestPoint.levelNormal hS R w x) = w := by
  have hw : 0 < w := by linarith
  have hwR' : w < R := by linarith
  have hlow := (NearestPoint.level_offset_spec hS R hreach hw hwR' hx
    (t := -(2*ρ)) ⟨by linarith,by linarith⟩).1
  have hhigh := (NearestPoint.level_offset_spec hS R hreach hw hwR' hx
    (t := 2*ρ) ⟨by linarith,by linarith⟩).1
  let g : ℝ → ℝ := fun t => smoothDistance S ρ hρ
    (x+t • NearestPoint.levelNormal hS R w x)
  have hends : w ∈ Icc (g (-(2*ρ))) (g (2*ρ)) := by
    have hl := abs_le.mp (smoothDistance_error_le S ρ hρ
      (x+(-(2*ρ)) • NearestPoint.levelNormal hS R w x))
    have hu := abs_le.mp (smoothDistance_error_le S ρ hρ
      (x+(2*ρ) • NearestPoint.levelNormal hS R w x))
    rw [hlow] at hl
    rw [hhigh] at hu
    dsimp only [g]
    constructor <;> linarith
  have hcont : Continuous g := (contDiff_smoothDistance S ρ hρ).continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  exact intermediate_value_Icc (by linarith) hcont.continuousOn hends

/-- In particular the actual smoothed level is nonempty, with no chosen
base point or asserted existence of a hypersurface in the hypotheses. -/
theorem nonempty_smoothDistance_level [Nontrivial E] {S : Set E}
    (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E, p ∈ S ∧ dist z p = infDist z S)
    (ρ : ℝ) (hρ : 0 < ρ) {w : ℝ} (hρw : 2*ρ < w) (hwR : w+2*ρ < R) :
    {x : E | smoothDistance S ρ hρ x = w}.Nonempty := by
  obtain ⟨x,hx⟩ := nonempty_infDist_level hS hne (show 0 < w by linarith)
  obtain ⟨t,ht,he⟩ := exists_smoothDistance_level_on_normal hS R hreach ρ hρ hρw hwR hx
  exact ⟨x+t • NearestPoint.levelNormal hS R w x,he⟩

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.contDiff_smoothDistance,
      ``ExtendibilityPaper.Geometry.lipschitz_smoothDistance,
      ``ExtendibilityPaper.Geometry.smoothDistance_error_le,
      ``ExtendibilityPaper.Geometry.thickening_subset_smoothDistance_sublevel,
      ``ExtendibilityPaper.Geometry.smoothDistance_sublevel_subset_thickening,
      ``ExtendibilityPaper.Geometry.smoothDistance_level_distance_bounds,
      ``ExtendibilityPaper.Geometry.isCompact_smoothDistance_level,
      ``ExtendibilityPaper.Geometry.nonempty_infDist_level,
      ``ExtendibilityPaper.Geometry.exists_smoothDistance_level_on_normal,
      ``ExtendibilityPaper.Geometry.nonempty_smoothDistance_level] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
