import ExtendibilityPaper.Geometry.SmoothDistanceReferenceCrossing

/-! # Crossings between two prescribed distance mollifications

The target kernel is kept at its supplied radius, up to `w/1024`. A smaller
reference kernel supplies a genuine smooth normal tube. The target increases
along every reference normal throughout that tube, with derivative at least
`7/8`, and has a unique crossing within distance `2*σ`.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDistanceKernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {S : Set E} (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E, p ∈ S ∧ dist z p = infDist z S)
  {w σ η : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
  (hσ : 0 < σ) (hσw : σ ≤ w/1024) (hη : 0 < η) (hησ : η ≤ σ/32)

include hS hreach hw hwR hσw hησ in
/-- Every point of the full reference normal segment remains in the distance band. -/
theorem ray_mem_band {x : E} (hx : smoothDistance S η hη x = w)
    {t : ℝ} (ht : |t| ≤ w/128) :
    x+t • SmoothLevel.normal (smoothDistance S η hη) x ∈ distanceLevelBand S w := by
  apply SmoothDistanceReference.ray_mem_band hS R hreach hw hwR
    (ρ := w/4096) le_rfl hη (by linarith) hx
  linarith

include hS hreach hw hwR hσw hησ in
/-- The reference gradient has norm close to one, rather than just being nonzero. -/
theorem norm_reference_derivative_ge {x : E}
    (hx : smoothDistance S η hη x = w) :
    (63/64 : ℝ) ≤ ‖fderiv ℝ (smoothDistance S η hη) x‖ := by
  have hη64 : η ≤ w/64 := by linarith
  have hxb := openDistanceLevelBand_subset S w
    (smoothDistance_level_subset_openDistanceLevelBand hw η hη hη64 hx)
  have herr := fderiv_smoothDistance_error_le_on_band hS R hreach hw hwR η hη hη64 hxb
  have hd : 0 < infDist x S := (half_pos hw).trans_le hxb.1
  have hxA : x ∈ NearestPoint.distanceAnnulus S (w/2) R := ⟨hxb.1,by linarith [hxb.2]⟩
  have hxR := NearestPoint.distanceAnnulus_subset_thickening
    (by linarith : 0 < R) (half_pos hw) hxA
  have hn : ‖fderiv ℝ (fun y : E => infDist y S) x‖ = 1 := by
    rw [NearestPoint.fderiv_infDist_eq_inner_distanceNormal hS R hreach hxR hd,
      innerSL_apply_norm,NearestPoint.norm_distanceNormal hS R hxR hd]
  have he : 8*η/w ≤ (1/64 : ℝ) := (div_le_iff₀ hw).mpr (by linarith)
  have hb := (abs_le.mp (abs_norm_sub_norm_le
    (fderiv ℝ (smoothDistance S η hη) x)
    (fderiv ℝ (fun y : E => infDist y S) x))).1
  rw [hn] at hb
  linarith

include hS hreach hw hwR hσw hησ in
/-- The target scalar increases at speed at least `7/8` throughout the
entire reference tube, without restricting to target-level points. -/
theorem ray_derivative_ge {x : E} (hx : smoothDistance S η hη x = w)
    {t : ℝ} (ht : |t| ≤ w/128) :
    (7/8 : ℝ) ≤ fderiv ℝ (smoothDistance S σ hσ)
      (x+t • SmoothLevel.normal (smoothDistance S η hη) x)
      (SmoothLevel.normal (smoothDistance S η hη) x) := by
  let g := smoothDistance S η hη
  let f := smoothDistance S σ hσ
  let n := SmoothLevel.normal g x
  let z := x+t • n
  have hη64 : η ≤ w/64 := by linarith
  have hσ64 : σ ≤ w/64 := by linarith
  have hxb := openDistanceLevelBand_subset S w
    (smoothDistance_level_subset_openDistanceLevelBand hw η hη hη64 hx)
  have hzb := ray_mem_band hS R hreach hw hwR hσw hη hησ hx ht
  have hg := norm_reference_derivative_ge hS R hreach hw hwR hσw hη hησ hx
  have hgpos : 0 < ‖fderiv ℝ g x‖ := by dsimp [g]; linarith
  have hn : ‖n‖ = 1 := SmoothLevel.norm_normal g hgpos
  have hd : dist z x = |t| := by
    simp only [z,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs]
  have hvar := (lipschitzOnWith_fderiv_smoothDistance_on_band hS R hreach
    hw hwR η hη hη64).dist_le_mul z hzb x hxb
  rw [dist_eq_norm,hd] at hvar
  have hvar' : ‖fderiv ℝ g z-fderiv ℝ g x‖ ≤ (1/16 : ℝ) := by
    refine hvar.trans ?_
    change (8/w)*|t| ≤ 1/16
    calc
      _ ≤ (8/w)*(w/128) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 1/16 := by field_simp; ring
  have h1 := fderiv_smoothDistance_error_le_on_band hS R hreach hw hwR σ hσ hσ64 hzb
  have h2 := fderiv_smoothDistance_error_le_on_band hS R hreach hw hwR η hη hη64 hzb
  have hratio : 8*σ/w+8*η/w ≤ (1/64 : ℝ) := by
    rw [← add_div]
    exact (div_le_iff₀ hw).mpr (by linarith)
  have hchange : ‖fderiv ℝ f z-fderiv ℝ g z‖ ≤ (1/64 : ℝ) := by
    calc
      _ ≤ ‖fderiv ℝ f z-fderiv ℝ (fun y => infDist y S) z‖+
          ‖fderiv ℝ (fun y => infDist y S) z-fderiv ℝ g z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 8*σ/w+8*η/w := add_le_add h1 (by simpa only [norm_sub_rev] using h2)
      _ ≤ 1/64 := hratio
  have htotal : ‖fderiv ℝ f z-fderiv ℝ g x‖ ≤ (5/64 : ℝ) := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ f z) (fderiv ℝ g z) (fderiv ℝ g x)
    linarith
  have hb := (fderiv ℝ f z-fderiv ℝ g x).le_opNorm n
  rw [hn,mul_one] at hb
  have hb' : |fderiv ℝ f z n-fderiv ℝ g x n| ≤ (5/64 : ℝ) := hb.trans htotal
  have hs := SmoothLevelFamily.spatialDerivative_normal (fun p : ℝ×E => g p.2) (0,x) hgpos
  change fderiv ℝ g x n = ‖fderiv ℝ g x‖ at hs
  rw [hs] at hb'
  change (7/8 : ℝ) ≤ fderiv ℝ f z n
  change (63/64 : ℝ) ≤ ‖fderiv ℝ g x‖ at hg
  linarith [(abs_le.mp hb').1]

include hS hreach hw hwR hσw hησ in
/-- Strict monotonicity holds on the full closed tube interval. -/
theorem strictMonoOn_ray {x : E} (hx : smoothDistance S η hη x = w) :
    StrictMonoOn (fun t : ℝ => smoothDistance S σ hσ
      (x+t • SmoothLevel.normal (smoothDistance S η hη) x))
      (Icc (-(w/128)) (w/128)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((contDiff_smoothDistance S σ hσ).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  intro t ht
  change 0 < deriv (fun s : ℝ => smoothDistance S σ hσ
    (x+s • SmoothLevel.normal (smoothDistance S η hη) x)) t
  rw [(SmoothDistanceReference.hasDerivAt_ray _ (contDiff_smoothDistance S σ hσ) x _ t).deriv]
  have hh := ray_derivative_ge hS R hreach hw hwR hσ hσw hη hησ hx
    (abs_le.mpr (show t ∈ Icc (-(w/128)) (w/128) from interior_subset ht))
  linarith

include hS hreach hw hwR hσw hησ in
/-- The actual target values strictly bracket the level at offsets `±2*σ`. -/
theorem endpoint_signs {x : E} (hx : smoothDistance S η hη x = w) :
    smoothDistance S σ hσ (x+(-(2*σ)) • SmoothLevel.normal (smoothDistance S η hη) x) < w ∧
    w < smoothDistance S σ hσ (x+(2*σ) • SmoothLevel.normal (smoothDistance S η hη) x) := by
  let n := SmoothLevel.normal (smoothDistance S η hη) x
  let q : ℝ → ℝ := fun t => smoothDistance S σ hσ (x+t • n)
  have hder : ∀ t, HasDerivAt q
      (fderiv ℝ (smoothDistance S σ hσ) (x+t • n) n) t :=
    fun t => SmoothDistanceReference.hasDerivAt_ray _ (contDiff_smoothDistance S σ hσ) x n t
  have hmon := (convex_Icc (-(2*σ)) (2*σ)).mul_sub_le_image_sub_of_le_deriv
    (show ContinuousOn q (Icc (-(2*σ)) (2*σ)) from
      ((contDiff_smoothDistance S σ hσ).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
    (show DifferentiableOn ℝ q (interior (Icc (-(2*σ)) (2*σ))) from
      fun t _ => (hder t).differentiableAt.differentiableWithinAt)
    (show ∀ t ∈ interior (Icc (-(2*σ)) (2*σ)), (7/8 : ℝ) ≤ deriv q t from by
      intro t ht
      rw [(hder t).deriv]
      apply ray_derivative_ge hS R hreach hw hwR hσ hσw hη hησ hx
      have hb := abs_le.mpr (show t ∈ Icc (-(2*σ)) (2*σ) from interior_subset ht)
      linarith)
  have h0 : (0 : ℝ) ∈ Icc (-(2*σ)) (2*σ) := ⟨by linarith,by linarith⟩
  have hneg := hmon (-(2*σ)) ⟨le_rfl,by linarith⟩ 0 h0 (by linarith)
  have hpos := hmon 0 h0 (2*σ) ⟨by linarith,le_rfl⟩ (by linarith)
  have he1 := abs_le.mp (smoothDistance_error_le S σ hσ x)
  have he2 := abs_le.mp (smoothDistance_error_le S η hη x)
  rw [hx] at he2
  have hq0 : q 0 = smoothDistance S σ hσ x := by simp only [q,zero_smul,add_zero]
  rw [hq0] at hneg hpos
  change q (-(2*σ)) < w ∧ w < q (2*σ)
  constructor <;> linarith

include hS hreach hw hwR hσw hησ in
/-- The unique target-level crossing on each reference normal is constructed
from the strict endpoint signs and the actual positive derivative. -/
theorem existsUnique_level {x : E} (hx : smoothDistance S η hη x = w) :
    ∃! t : ℝ, t ∈ Icc (-(2*σ)) (2*σ) ∧
      smoothDistance S σ hσ (x+t • SmoothLevel.normal (smoothDistance S η hη) x) = w := by
  obtain ⟨hn,hp⟩ := endpoint_signs hS R hreach hw hwR hσ hσw hη hησ hx
  apply PositiveLevelCrossing.existsUnique_of_deriv_pos_at_level
    (by linarith)
    (((contDiff_smoothDistance S σ hσ).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
    (fun t _ => SmoothDistanceReference.hasDerivAt_ray _ (contDiff_smoothDistance S σ hσ) x _ t)
    ?_ hn hp
  intro t ht _
  have hh := ray_derivative_ge hS R hreach hw hwR hσ hσw hη hησ hx
    (t := t) (by have hb := abs_le.mpr ht; linarith)
  linarith

end ExtendibilityPaper.Geometry.SmoothDistanceKernel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.ray_mem_band,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.norm_reference_derivative_ge,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.ray_derivative_ge,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.strictMonoOn_ray,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.endpoint_signs,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.existsUnique_level] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
