import ExtendibilityPaper.Geometry.SmoothDistanceTube
import ExtendibilityPaper.Geometry.SmoothLevelFamilyNormal
import ExtendibilityPaper.Geometry.PositiveLevelCrossing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Crossings along genuine smooth reference normals

A reference kernel may be arbitrarily smaller than the correction kernel.
Reach supplies all bounds on its actual smooth normal rays. The defining
function being compared is used only through its value error and its proved
levelwise derivative error; no graph or crossing is supplied.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDistanceReference
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {S : Set E} (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E, p ∈ S ∧ dist z p = infDist z S)
  {w ρ η : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
  (hρ : 0 < ρ) (hρw : ρ ≤ w/4096) (hη : 0 < η) (hηρ : η ≤ ρ)

include hS hreach hw hwR hρw hηρ in
/-- The entire ray segment stays in the regular distance band. -/
theorem ray_mem_band {x : E} (hx : smoothDistance S η hη x = w)
    {t : ℝ} (ht : |t| ≤ 32*ρ) :
    x+t • SmoothLevel.normal (smoothDistance S η hη) x ∈ distanceLevelBand S w := by
  have hηw : η ≤ w/64 := by linarith
  have hxb := openDistanceLevelBand_subset S w
    (smoothDistance_level_subset_openDistanceLevelBand hw η hη hηw hx)
  have hn := norm_smoothDistance_normal_on_band hS R hreach hw hwR η hη hηw hxb
  have hd : dist (x+t • SmoothLevel.normal (smoothDistance S η hη) x) x = |t| := by
    simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs]
  have hb := smoothDistance_level_distance_bounds η hη hx
  have hlo := infDist_le_infDist_add_dist (s:=S) (x:=x)
    (y:=x+t • SmoothLevel.normal (smoothDistance S η hη) x)
  have hhi := infDist_le_infDist_add_dist (s:=S)
    (x:=x+t • SmoothLevel.normal (smoothDistance S η hη) x) (y:=x)
  rw [dist_comm,hd] at hlo
  rw [hd] at hhi
  constructor <;> linarith [hb.1,hb.2]

include hS hreach hw hwR hρw hηρ in
/-- The reference defining function increases at speed at least `7/16`
along its fixed base normal throughout the complete short ray. -/
theorem ray_derivative_ge {x : E} (hx : smoothDistance S η hη x = w)
    {t : ℝ} (ht : |t| ≤ 32*ρ) :
    (7/16 : ℝ) ≤ fderiv ℝ (smoothDistance S η hη)
      (x+t • SmoothLevel.normal (smoothDistance S η hη) x)
      (SmoothLevel.normal (smoothDistance S η hη) x) := by
  let g := smoothDistance S η hη
  let n := SmoothLevel.normal g x
  let z := x+t • n
  have hηw : η ≤ w/64 := by linarith
  have hxb := openDistanceLevelBand_subset S w
    (smoothDistance_level_subset_openDistanceLevelBand hw η hη hηw hx)
  have hzb := ray_mem_band hS R hreach hw hwR hρw hη hηρ hx ht
  have hg := half_le_norm_fderiv_smoothDistance_on_band hS R hreach hw hwR η hη hηw hxb
  have hgpos : 0 < ‖fderiv ℝ g x‖ := by dsimp [g]; linarith
  have hn : ‖n‖=1 := SmoothLevel.norm_normal g hgpos
  have hdist : dist z x = |t| := by
    simp only [z,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs]
  have hd := (lipschitzOnWith_fderiv_smoothDistance_on_band hS R hreach
    hw hwR η hη hηw).dist_le_mul z hzb x hxb
  rw [dist_eq_norm,hdist] at hd
  have hd' : ‖fderiv ℝ g z-fderiv ℝ g x‖ ≤ (1/16:ℝ) := by
    refine hd.trans ?_
    change (8/w)*|t| ≤ 1/16
    have he : (8/w)*(32*ρ) ≤ (1/16:ℝ) := by
      calc
        (8/w)*(32*ρ) = 256*ρ/w := by ring
        _ ≤ 1/16 := (div_le_iff₀ hw).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans he
  have hb := (fderiv ℝ g z-fderiv ℝ g x).le_opNorm n
  rw [hn,mul_one] at hb
  have hb' : |fderiv ℝ g z n-fderiv ℝ g x n| ≤ (1/16:ℝ) := hb.trans hd'
  have hs := SmoothLevelFamily.spatialDerivative_normal (fun p:ℝ×E=>g p.2) (0,x) hgpos
  change fderiv ℝ g x n=‖fderiv ℝ g x‖ at hs
  rw [hs] at hb'
  change (7/16:ℝ)≤fderiv ℝ g z n
  linarith [(abs_le.mp hb').1]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
/-- The literal derivative of any smooth scalar on a fixed normal ray. -/
theorem hasDerivAt_ray (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x n : E) (t : ℝ) :
    HasDerivAt (fun s:ℝ=> f (x+s • n)) (fderiv ℝ f (x+t • n) n) t := by
  have hl : HasDerivAt (fun s:ℝ=>x+s • n) n t := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id t).smul_const n).const_add x
  simpa only [Function.comp_def] using
    ((hf.differentiable (by simp) (x+t • n)).hasFDerivAt.comp_hasDerivAt t hl)

include hS hreach hw hwR hρw hηρ in
/-- Changing the reference kernel contributes only the sum of the two
actual mollification derivative errors. -/
theorem derivative_difference_le {f : E → ℝ} {z : E}
    (hz : z ∈ distanceLevelBand S w)
    (hf : ‖fderiv ℝ f z-fderiv ℝ (smoothDistance S ρ hρ) z‖ ≤ (5/16:ℝ)) :
    ‖fderiv ℝ f z-fderiv ℝ (smoothDistance S η hη) z‖ ≤ (81/256:ℝ) := by
  have hρ64 : ρ ≤ w/64 := by linarith
  have hη64 : η ≤ w/64 := by linarith
  have h1 := fderiv_smoothDistance_error_le_on_band hS R hreach hw hwR ρ hρ hρ64 hz
  have h2 := fderiv_smoothDistance_error_le_on_band hS R hreach hw hwR η hη hη64 hz
  have hratio : 8*ρ/w+8*η/w ≤ (1/256:ℝ) := by
    rw [← add_div]
    exact (div_le_iff₀ hw).mpr (by linarith)
  calc
    _ ≤ ‖fderiv ℝ f z-fderiv ℝ (smoothDistance S ρ hρ) z‖+
        ‖fderiv ℝ (smoothDistance S ρ hρ) z-fderiv ℝ (smoothDistance S η hη) z‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 5/16+(8*ρ/w+8*η/w) := add_le_add hf (by
      calc
        _ ≤ ‖fderiv ℝ (smoothDistance S ρ hρ) z-fderiv ℝ (fun y=>infDist y S) z‖+
            ‖fderiv ℝ (fun y=>infDist y S) z-fderiv ℝ (smoothDistance S η hη) z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 8*ρ/w+8*η/w := add_le_add h1 (by simpa only [norm_sub_rev] using h2))
    _ ≤ 81/256 := by linarith

include hS hreach hw hwR hρw hηρ in
/-- The actual correction still crosses the smaller-kernel smooth ray
with a strictly positive derivative. -/
theorem crossing_derivative_ge {f : E → ℝ} {x : E}
    (hx : smoothDistance S η hη x=w) {t:ℝ} (ht:|t|≤32*ρ)
    (hf : ‖fderiv ℝ f (x+t • SmoothLevel.normal (smoothDistance S η hη) x)-
      fderiv ℝ (smoothDistance S ρ hρ) (x+t • SmoothLevel.normal (smoothDistance S η hη) x)‖
        ≤(5/16:ℝ)) :
    (1/16:ℝ) ≤ fderiv ℝ f (x+t • SmoothLevel.normal (smoothDistance S η hη) x)
      (SmoothLevel.normal (smoothDistance S η hη) x) := by
  have hb := ray_derivative_ge hS R hreach hw hwR hρw hη hηρ hx ht
  have hd := derivative_difference_le hS R hreach hw hwR hρ hρw hη hηρ
    (ray_mem_band hS R hreach hw hwR hρw hη hηρ hx ht) hf
  have hn := (smoothDistance_level_regular hS R hreach hw hwR η hη
    (by linarith : η≤w/64) hx).2.1
  have he := (fderiv ℝ f (x+t • SmoothLevel.normal (smoothDistance S η hη) x)-
    fderiv ℝ (smoothDistance S η hη) (x+t • SmoothLevel.normal (smoothDistance S η hη) x)).le_opNorm
      (SmoothLevel.normal (smoothDistance S η hη) x)
  rw [hn,mul_one] at he
  have he' : |fderiv ℝ f (x+t • SmoothLevel.normal (smoothDistance S η hη) x)
      (SmoothLevel.normal (smoothDistance S η hη) x)-
    fderiv ℝ (smoothDistance S η hη) (x+t • SmoothLevel.normal (smoothDistance S η hη) x)
      (SmoothLevel.normal (smoothDistance S η hη) x)|≤(81/256:ℝ) := he.trans hd
  linarith [(abs_le.mp he').1]

include hS hreach hw hwR hρw hηρ hρ in
/-- Strict endpoint signs are derived from the actual value error. -/
theorem endpoint_signs {f:E→ℝ}
    (hf : ∀ z, |f z-infDist z S|≤11*ρ) {x:E} (hx:smoothDistance S η hη x=w) :
    f (x+(-(32*ρ)) • SmoothLevel.normal (smoothDistance S η hη) x)<w ∧
    w<f (x+(32*ρ) • SmoothLevel.normal (smoothDistance S η hη) x) := by
  let n := SmoothLevel.normal (smoothDistance S η hη) x
  let q : ℝ→ℝ := fun t=>smoothDistance S η hη (x+t • n)
  have hder : ∀t,HasDerivAt q
      (fderiv ℝ (smoothDistance S η hη) (x+t • n) n) t :=
    fun t=>hasDerivAt_ray _ (contDiff_smoothDistance S η hη) x n t
  have hmon := (convex_Icc (-(32*ρ)) (32*ρ)).mul_sub_le_image_sub_of_le_deriv
    (show ContinuousOn q (Icc (-(32*ρ)) (32*ρ)) from
      ((contDiff_smoothDistance S η hη).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
    (show DifferentiableOn ℝ q (interior (Icc (-(32*ρ)) (32*ρ))) from
      fun t _=>(hder t).differentiableAt.differentiableWithinAt)
    (show ∀t∈interior (Icc (-(32*ρ)) (32*ρ)), (7/16:ℝ)≤deriv q t from by
      intro t ht
      rw [(hder t).deriv]
      exact ray_derivative_ge hS R hreach hw hwR hρw hη hηρ hx
        (abs_le.mpr (show t∈Icc (-(32*ρ)) (32*ρ) from interior_subset ht)))
  have h0 : (0:ℝ)∈Icc (-(32*ρ)) (32*ρ) := ⟨by linarith,by linarith⟩
  have hneg := hmon (-(32*ρ)) ⟨le_rfl,by linarith⟩ 0 h0 (by linarith)
  have hpos := hmon 0 h0 (32*ρ) ⟨by linarith,le_rfl⟩ (by linarith)
  have hqx : q 0=w := by simpa only [q,zero_smul,add_zero] using hx
  rw [hqx] at hneg hpos
  have hn := abs_le.mp (hf (x+(-(32*ρ)) • n))
  have hp := abs_le.mp (hf (x+(32*ρ) • n))
  have hen := abs_le.mp (smoothDistance_error_le S η hη (x+(-(32*ρ)) • n))
  have hep := abs_le.mp (smoothDistance_error_le S η hη (x+(32*ρ) • n))
  change f (x+(-(32*ρ)) • n)<w ∧ w<f (x+(32*ρ) • n)
  dsimp only [q] at hneg hpos
  constructor <;> linarith

include hS hreach hw hwR hρw hηρ hρ in
/-- The positive smooth crossing is constructed without a supplied root
or a global monotonicity premise for the corrected function. -/
theorem existsUnique_level {f:E→ℝ} (hf:ContDiff ℝ ∞ f)
    (hvalue:∀z,|f z-infDist z S|≤11*ρ)
    (hder:∀z,f z=w→‖fderiv ℝ f z-fderiv ℝ (smoothDistance S ρ hρ) z‖≤(5/16:ℝ))
    {x:E} (hx:smoothDistance S η hη x=w) :
    ∃!t:ℝ,t∈Icc (-(32*ρ)) (32*ρ) ∧
      f (x+t • SmoothLevel.normal (smoothDistance S η hη) x)=w := by
  obtain ⟨hn,hp⟩ := endpoint_signs hS R hreach hw hwR hρ hρw hη hηρ hvalue hx
  apply PositiveLevelCrossing.existsUnique_of_deriv_pos_at_level
    (by linarith)
    ((hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
    (fun t _=>hasDerivAt_ray f hf x _ t) ?_ hn hp
  intro t ht hz
  have hh := crossing_derivative_ge hS R hreach hw hwR hρ hρw hη hηρ hx
    (abs_le.mpr ht) (hder _ hz)
  linarith

end ExtendibilityPaper.Geometry.SmoothDistanceReference

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.ray_mem_band,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.ray_derivative_ge,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.hasDerivAt_ray,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.derivative_difference_le,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.crossing_derivative_ge,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.endpoint_signs,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.existsUnique_level] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
