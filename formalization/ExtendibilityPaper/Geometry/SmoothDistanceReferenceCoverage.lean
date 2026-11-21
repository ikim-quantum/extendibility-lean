import ExtendibilityPaper.Geometry.SmoothDistanceNormalCoordinates

/-! # Coverage by the actual smooth reference level

A point in the stated narrow raw-distance band lies within 12ρ of the
actual η-smoothed level. The point is constructed by an intermediate-value
argument on the genuine raw normal ray. The proved smooth normal collar
then gives actual reference coordinates with the same height bound.
-/
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDistanceReference
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {S : Set E} (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E, p ∈ S ∧ dist z p=infDist z S)
  {w ρ η : ℝ} (hw : 0<w) (hwR : w≤R/8)
  (hρ : 0<ρ) (hρw : ρ≤w/4096) (hη : 0<η) (hηρ : η≤ρ)

include hS hreach hw hwR hρ hρw hηρ in
/-- The near reference point is constructed from raw reach and the literal
convolution error, with no level-surjectivity assumption. -/
theorem exists_near_reference_level {z : E} (hz : |infDist z S-w|≤11*ρ) :
    ∃ x : E, smoothDistance S η hη x=w ∧ dist z x≤12*ρ := by
  have hzlow := (abs_le.mp hz).1
  have hzup := (abs_le.mp hz).2
  have hd : 0 < infDist z S := lt_of_lt_of_le (half_pos hw) (by linarith)
  have hdR : infDist z S<R := by linarith
  let n := NearestPoint.levelNormal hS R (infDist z S) z
  have hn : ‖n‖=1 := NearestPoint.norm_levelNormal hS R hd hdR rfl
  have hlow := (NearestPoint.level_offset_spec hS R hreach hd hdR rfl
    (t := -(12*ρ)) ⟨by linarith,by linarith⟩).1
  have hhigh := (NearestPoint.level_offset_spec hS R hreach hd hdR rfl
    (t := 12*ρ) ⟨by linarith,by linarith⟩).1
  let f : ℝ→ℝ := fun t => smoothDistance S η hη (z+t•n)
  have hends : w∈Icc (f (-(12*ρ))) (f (12*ρ)) := by
    have hl := abs_le.mp (smoothDistance_error_le S η hη (z+(-(12*ρ))•n))
    have hu := abs_le.mp (smoothDistance_error_le S η hη (z+(12*ρ)•n))
    change infDist (z+(-(12*ρ))•n) S=infDist z S+(-(12*ρ)) at hlow
    change infDist (z+(12*ρ)•n) S=infDist z S+12*ρ at hhigh
    rw [hlow] at hl
    rw [hhigh] at hu
    dsimp only [f]
    constructor <;> linarith
  have hf : Continuous f := (contDiff_smoothDistance S η hη).continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by linarith : -(12*ρ)≤12*ρ)
    hf.continuousOn hends
  refine ⟨z+t•n,he,?_⟩
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs]
  exact abs_le.mpr ht

include hS hreach hw hwR hρ hρw hηρ in
/-- The same band is contained in the already proved open smooth normal
collar; the numerical bound is strictly below its radius. -/
theorem mem_reference_tube {z : E} (hz : |infDist z S-w|≤11*ρ) :
    z∈thickening (w/128) {x : E | smoothDistance S η hη x=w} := by
  obtain ⟨x,hx,hzx⟩ := exists_near_reference_level hS R hreach hw hwR hρ hρw hη hηρ hz
  exact mem_thickening_iff.mpr ⟨x,hx,hzx.trans_lt (by linarith)⟩

include hS hreach hw hwR hρ hρw hηρ in
/-- Every such point has genuine smooth-reference normal coordinates. The
canonical nearest-point inverse supplies the foot, and its height is at
most 12ρ by the constructed nearby level point. -/
theorem exists_reference_normal_coordinates (hne : S.Nonempty) {z : E} (hz : |infDist z S-w|≤11*ρ) :
    ∃ x : {x : E | smoothDistance S η hη x=w}, ∃ t : ℝ,
      |t|≤12*ρ ∧ z=x.val+t•SmoothLevel.normal (smoothDistance S η hη) x.val := by
  have hηw : η≤w/64 := by linarith
  let e := smoothDistanceNormalHomeomorph hS hne R hreach hw hwR η hη hηw
  have hzt := mem_reference_tube hS R hreach hw hwR hρ hρw hη hηρ hz
  let p := e.symm ⟨z,hzt⟩
  have he : (e p).val=z := congrArg Subtype.val (e.apply_symm_apply ⟨z,hzt⟩)
  have hd : infDist z {x : E | smoothDistance S η hη x=w}=|p.2.val| := by
    rw [← he]
    exact smoothDistanceNormalHomeomorph_infDist hS hne R hreach hw hwR η hη hηw p
  obtain ⟨x,hx,hzx⟩ := exists_near_reference_level hS R hreach hw hwR hρ hρw hη hηρ hz
  refine ⟨p.1,p.2.val,?_,he.symm⟩
  rw [← hd]
  exact (infDist_le_dist_of_mem (x := z)
    (show x∈{x : E | smoothDistance S η hη x=w} from hx)).trans hzx

end ExtendibilityPaper.Geometry.SmoothDistanceReference

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.exists_near_reference_level,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.mem_reference_tube,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.exists_reference_normal_coordinates] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
