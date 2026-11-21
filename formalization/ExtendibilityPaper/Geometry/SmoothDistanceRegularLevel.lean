import ExtendibilityPaper.Geometry.SmoothDistanceDerivative
import ExtendibilityPaper.Geometry.SmoothLevelNormal

/-!
# Actual regular levels of smoothed distance

Reach and a sufficiently small concrete mollifier imply nonvanishing of the
smoothed distance derivative throughout a positive distance band. Its literal
level is contained in the interior of that band. The normalized gradient is
therefore an actual smooth unit normal, with dimension-independent Lipschitz
and differential bounds derived from the convolution estimates.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E]

/-- A closed band surrounding a positive distance level. -/
def distanceLevelBand (S : Set E) (w : ℝ) : Set E :=
  {z | w/2 ≤ infDist z S ∧ infDist z S ≤ 2*w}

/-- The open interior band used for the actual smooth normal field. -/
def openDistanceLevelBand (S : Set E) (w : ℝ) : Set E :=
  {z | w/2 < infDist z S ∧ infDist z S < 2*w}

theorem isOpen_openDistanceLevelBand (S : Set E) (w : ℝ) :
    IsOpen (openDistanceLevelBand S w) :=
  (isOpen_lt continuous_const (continuous_infDist_pt S)).inter
    (isOpen_lt (continuous_infDist_pt S) continuous_const)

theorem openDistanceLevelBand_subset (S : Set E) (w : ℝ) :
    openDistanceLevelBand S w ⊆ distanceLevelBand S w :=
  fun _ hz => ⟨hz.1.le,hz.2.le⟩

/-- Translated supports stay in the larger annulus where the original
distance derivative is quantitatively Lipschitz. -/
theorem distanceLevelBand_sub_mem_annulus {S : Set E} {w R ρ : ℝ}
    (hw : 0 < w) (hwR : w ≤ R/8) (hρw : ρ ≤ w/64)
    {z t : E} (hz : z ∈ distanceLevelBand S w) (ht : t ∈ closedBall (0 : E) ρ) :
    z-t ∈ NearestPoint.distanceAnnulus S (w/4) R := by
  have hdown := infDist_le_infDist_add_dist (x := z) (y := z-t) (s := S)
  have hup := infDist_le_infDist_add_dist (x := z-t) (y := z) (s := S)
  have hzt : dist (z-t) z = ‖t‖ := by simp
  rw [hzt] at hup
  rw [dist_comm z (z-t),hzt] at hdown
  have htn : ‖t‖ ≤ ρ := by simpa only [mem_closedBall,dist_zero_right] using ht
  rcases hz with ⟨hzlo,hzhi⟩
  constructor <;> linarith

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {S : Set E}

/-- The exact derivative-average formula holds simultaneously on the
entire positive band. -/
theorem fderiv_smoothDistance_eq_average_on_band (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : E} (hz : z ∈ distanceLevelBand S w) :
    fderiv ℝ (smoothDistance S ρ hρ) z =
      normalizedConvolution (distanceMollifier ρ hρ)
        (fderiv ℝ (fun y : E => infDist y S)) z := by
  rcases hz with ⟨hzlo,hzhi⟩
  exact fderiv_smoothDistance_eq_normalizedConvolution hS R hreach
    ((half_pos hw).trans_le hzlo) (by linarith) rfl ρ hρ (by linarith)
    (mem_closedBall_self (by linarith : 0 ≤ infDist z S/16))

/-- The actual smoothed derivative approximates the distance derivative
uniformly throughout the band. -/
theorem fderiv_smoothDistance_error_le_on_band (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : E} (hz : z ∈ distanceLevelBand S w) :
    ‖fderiv ℝ (smoothDistance S ρ hρ) z -
      fderiv ℝ (fun y : E => infDist y S) z‖ ≤ 8*ρ/w := by
  rcases hz with ⟨hzlo,hzhi⟩
  have hd : 0 < infDist z S := by linarith
  have hb := fderiv_smoothDistance_error_le hS R hreach hd
    (by linarith : infDist z S ≤ R/4) rfl ρ hρ (by linarith)
    (mem_closedBall_self (by positivity : 0 ≤ infDist z S/16))
  calc
    _ ≤ 4*ρ/infDist z S := hb
    _ ≤ 4*ρ/(w/2) := div_le_div_of_nonneg_left (by positivity) (half_pos hw) hzlo
    _ = 8*ρ/w := by ring

/-- Nonvanishing is a consequence of reach and the concrete smoothing
radius, rather than a regular-level hypothesis. -/
theorem half_le_norm_fderiv_smoothDistance_on_band (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : E} (hz : z ∈ distanceLevelBand S w) :
    (1/2 : ℝ) ≤ ‖fderiv ℝ (smoothDistance S ρ hρ) z‖ := by
  have hb := fderiv_smoothDistance_error_le_on_band hS R hreach hw hwR ρ hρ hρw hz
  have hd : 0 < infDist z S := (half_pos hw).trans_le hz.1
  have hzA : z ∈ NearestPoint.distanceAnnulus S (w/2) R := ⟨hz.1,by linarith [hz.2]⟩
  have hzR := NearestPoint.distanceAnnulus_subset_thickening
    (by linarith : 0 < R) (half_pos hw) hzA
  have hn : ‖fderiv ℝ (fun y : E => infDist y S) z‖ = 1 := by
    rw [NearestPoint.fderiv_infDist_eq_inner_distanceNormal hS R hreach hzR hd,
      innerSL_apply_norm,NearestPoint.norm_distanceNormal hS R hzR hd]
  have he : 8*ρ/w ≤ (1/8 : ℝ) := (div_le_iff₀ hw).mpr (by linarith)
  have hnorm := (abs_le.mp (abs_norm_sub_norm_le
    (fderiv ℝ (smoothDistance S ρ hρ) z)
    (fderiv ℝ (fun y : E => infDist y S) z))).1
  rw [hn] at hnorm
  linarith

/-- The literal smoothed level is strictly inside the regularity band. -/
theorem smoothDistance_level_subset_openDistanceLevelBand {w : ℝ} (_hw : 0 < w)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64) :
    {z : E | smoothDistance S ρ hρ z = w} ⊆ openDistanceLevelBand S w := by
  intro z hz
  have hb := smoothDistance_level_distance_bounds ρ hρ hz
  constructor <;> linarith

/-- The derivative is globally Lipschitz across the whole band, even
between points that are far apart along the original compact set. -/
theorem lipschitzOnWith_fderiv_smoothDistance_on_band (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64) :
    LipschitzOnWith ⟨8/w,by positivity⟩ (fderiv ℝ (smoothDistance S ρ hρ))
      (distanceLevelBand S w) := by
  have hLip : LipschitzOnWith ⟨8/w,by positivity⟩
      (fderiv ℝ (fun z : E => infDist z S)) (NearestPoint.distanceAnnulus S (w/4) R) := by
    have he : 2/(w/4) = 8/w := by ring
    simpa only [he] using NearestPoint.lipschitzOnWith_fderiv_infDist hS R
      (by linarith : 0 < R) hreach (by positivity : 0 < w/4)
  have havg := normalizedConvolution_lipschitzOn (distanceMollifier ρ hρ)
    (NearestPoint.locallyIntegrable_fderiv_infDist S volume) hLip
    (V := distanceLevelBand S w)
    (fun z hz t ht => distanceLevelBand_sub_mem_annulus hw hwR hρw hz
      (ball_subset_closedBall ht))
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz y hy
  rw [fderiv_smoothDistance_eq_average_on_band hS R hreach hw hwR ρ hρ hρw hz,
    fderiv_smoothDistance_eq_average_on_band hS R hreach hw hwR ρ hρ hρw hy]
  exact havg.dist_le_mul z hz y hy

/-- The concrete normalized gradient is a unit vector on the closed band. -/
theorem norm_smoothDistance_normal_on_band (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : E} (hz : z ∈ distanceLevelBand S w) :
    ‖SmoothLevel.normal (smoothDistance S ρ hρ) z‖ = 1 :=
  SmoothLevel.norm_normal _ ((by norm_num : (0:ℝ)<1/2).trans_le
    (half_le_norm_fderiv_smoothDistance_on_band hS R hreach hw hwR ρ hρ hρw hz))

/-- Infinite smoothness of the actual unit normal on the open band. -/
theorem contDiffOn_smoothDistance_normal (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64) :
    ContDiffOn ℝ ∞ (SmoothLevel.normal (smoothDistance S ρ hρ)) (openDistanceLevelBand S w) :=
  SmoothLevel.contDiffOn_normal (contDiff_smoothDistance S ρ hρ) (fun _ hz =>
    (by norm_num : (0:ℝ)<1/2).trans_le
      (half_le_norm_fderiv_smoothDistance_on_band hS R hreach hw hwR ρ hρ hρw
        (openDistanceLevelBand_subset S w hz)))

/-- The unit-normal Lipschitz constant is controlled solely by the level
scale, not by the original shape or the ambient dimension. -/
theorem lipschitzOnWith_smoothDistance_normal (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64) :
    LipschitzOnWith ⟨32/w,by positivity⟩ (SmoothLevel.normal (smoothDistance S ρ hρ))
      (distanceLevelBand S w) := by
  have hh := SmoothLevel.lipschitzOnWith_normal (by norm_num : (0:ℝ)<1/2)
    (fun _ hz => half_le_norm_fderiv_smoothDistance_on_band hS R hreach hw hwR ρ hρ hρw hz)
    (lipschitzOnWith_fderiv_smoothDistance_on_band hS R hreach hw hwR ρ hρ hρw)
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz y hy
  have hb := hh.dist_le_mul z hz y hy
  change dist (SmoothLevel.normal (smoothDistance S ρ hρ) z)
    (SmoothLevel.normal (smoothDistance S ρ hρ) y) ≤ (2*(8/w)/(1/2))*dist z y at hb
  change dist (SmoothLevel.normal (smoothDistance S ρ hρ) z)
    (SmoothLevel.normal (smoothDistance S ρ hρ) y) ≤ (32/w)*dist z y
  exact hb.trans_eq (by ring)

/-- The ambient differential of the actual unit normal is uniformly
bounded on an open neighborhood of the smoothed level. -/
theorem norm_fderiv_smoothDistance_normal_le (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : E} (hz : z ∈ openDistanceLevelBand S w) :
    ‖fderiv ℝ (SmoothLevel.normal (smoothDistance S ρ hρ)) z‖ ≤ 32/w :=
  norm_fderiv_le_of_lipschitzOn ℝ ((isOpen_openDistanceLevelBand S w).mem_nhds hz)
    ((lipschitzOnWith_smoothDistance_normal hS R hreach hw hwR ρ hρ hρw).mono
      (openDistanceLevelBand_subset S w))

/-- Regularity and unit-normal differential control on the literal level. -/
theorem smoothDistance_level_regular (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : E} (hz : smoothDistance S ρ hρ z = w) :
    (1/2 : ℝ) ≤ ‖fderiv ℝ (smoothDistance S ρ hρ) z‖ ∧
      ‖SmoothLevel.normal (smoothDistance S ρ hρ) z‖ = 1 ∧
      ‖fderiv ℝ (SmoothLevel.normal (smoothDistance S ρ hρ)) z‖ ≤ 32/w := by
  have hzo := smoothDistance_level_subset_openDistanceLevelBand hw ρ hρ hρw hz
  have hzc := openDistanceLevelBand_subset S w hzo
  exact ⟨half_le_norm_fderiv_smoothDistance_on_band hS R hreach hw hwR ρ hρ hρw hzc,
    norm_smoothDistance_normal_on_band hS R hreach hw hwR ρ hρ hρw hzc,
    norm_fderiv_smoothDistance_normal_le hS R hreach hw hwR ρ hρ hρw hzo⟩

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.isOpen_openDistanceLevelBand,
      ``ExtendibilityPaper.Geometry.openDistanceLevelBand_subset,
      ``ExtendibilityPaper.Geometry.distanceLevelBand_sub_mem_annulus,
      ``ExtendibilityPaper.Geometry.fderiv_smoothDistance_eq_average_on_band,
      ``ExtendibilityPaper.Geometry.fderiv_smoothDistance_error_le_on_band,
      ``ExtendibilityPaper.Geometry.half_le_norm_fderiv_smoothDistance_on_band,
      ``ExtendibilityPaper.Geometry.smoothDistance_level_subset_openDistanceLevelBand,
      ``ExtendibilityPaper.Geometry.lipschitzOnWith_fderiv_smoothDistance_on_band,
      ``ExtendibilityPaper.Geometry.norm_smoothDistance_normal_on_band,
      ``ExtendibilityPaper.Geometry.contDiffOn_smoothDistance_normal,
      ``ExtendibilityPaper.Geometry.lipschitzOnWith_smoothDistance_normal,
      ``ExtendibilityPaper.Geometry.norm_fderiv_smoothDistance_normal_le,
      ``ExtendibilityPaper.Geometry.smoothDistance_level_regular] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
