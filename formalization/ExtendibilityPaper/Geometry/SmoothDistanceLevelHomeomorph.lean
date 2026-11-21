import ExtendibilityPaper.Geometry.SmoothDistanceNormalGraph
import ExtendibilityPaper.Geometry.NearestPointLevelCoordinates

/-!
# The actual original and smoothed distance levels are homeomorphic

The forward map is the uniquely constructed short normal displacement.
The inverse is the explicit original level projection about the nearest
point. Surjectivity follows from the actual normal coordinates and the
smoothed-distance approximation, not from an assumed level topology.
-/

noncomputable section
open Set Metric MeasureTheory Topology

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}

/-- Every smoothed-level point lies in the genuine positive-distance reach tube. -/
theorem smoothDistance_level_mem_positiveTube {w R : ℝ}
    (_hw : 0 < w) (hwR : w ≤ R/4) (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {z : E} (hz : smoothDistance S ρ hρ z = w) :
    0 < infDist z S ∧ z ∈ thickening R S := by
  obtain ⟨hl,hu⟩ := smoothDistance_level_distance_bounds ρ hρ hz
  have hd : 0 < infDist z S := by linarith
  refine ⟨hd,?_⟩
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | he
    · simp only [he,infDist_empty] at hd
      exact (lt_irrefl 0 hd).elim
    · exact he
  apply (mem_thickening_iff_infDist_lt hne).mpr
  linarith

variable (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
  {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/4)
  (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)

/-- The inverse is the literal nearest-point radial level projection. -/
def smoothDistanceLevelProjection (z : {z : E | smoothDistance S ρ hρ z = w}) :
    {x : E | infDist x S = w} :=
  ⟨NearestPoint.levelProjection hS R w z.val,
    (NearestPoint.levelProjection_spec hS R hreach hw (by linarith)
      (smoothDistance_level_mem_positiveTube hw hwR ρ hρ hρw z.property).1
      (smoothDistance_level_mem_positiveTube hw hwR ρ hρ hρw z.property).2).1⟩

theorem continuous_smoothDistanceLevelProjection :
    Continuous (smoothDistanceLevelProjection hS R hreach hw hwR ρ hρ hρw) := by
  have hi : Continuous (fun z : {z : E | smoothDistance S ρ hρ z = w} =>
      (⟨z.val,smoothDistance_level_mem_positiveTube hw hwR ρ hρ hρw z.property⟩ :
        {z : E | 0 < infDist z S ∧ z ∈ thickening R S})) :=
    continuous_subtype_val.subtype_mk _
  exact ((NearestPoint.continuous_levelProjection_on_positiveTube hS R hreach w).comp hi).subtype_mk _

/-- At the projected source point the uniquely chosen height is exactly
original distance minus the target level. -/
theorem smoothDistanceNormalHeight_levelProjection
    (z : {z : E | smoothDistance S ρ hρ z = w}) :
    (smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw
      (smoothDistanceLevelProjection hS R hreach hw hwR ρ hρ hρw z)).val = infDist z.val S-w := by
  have hz := smoothDistance_level_mem_positiveTube hw hwR ρ hρ hρw z.property
  have hb := smoothDistance_level_distance_bounds ρ hρ z.property
  apply smoothDistanceNormalHeight_unique hS R hreach hw hwR ρ hρ hρw
  · constructor <;> linarith [hb.1,hb.2]
  · change smoothDistance S ρ hρ (NearestPoint.levelProjection hS R w z.val+
      (infDist z.val S-w) • NearestPoint.levelNormal hS R w
        (NearestPoint.levelProjection hS R w z.val)) = w
    rw [NearestPoint.levelProjection_offset hS R hreach hw (by linarith) hz.1 hz.2]
    exact z.property

/-- A homeomorphism between the literal original and smoothed level sets.
Both maps are the actual geometric formulas. -/
def smoothDistanceLevelHomeomorph :
    {x : E | infDist x S = w} ≃ₜ {z : E | smoothDistance S ρ hρ z = w} where
  toFun x := ⟨x.val+(smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw x).val •
    NearestPoint.levelNormal hS R w x.val,
    smoothDistanceNormalHeight_spec hS R hreach hw hwR ρ hρ hρw x⟩
  invFun := smoothDistanceLevelProjection hS R hreach hw hwR ρ hρ hρw
  left_inv x := by
    apply Subtype.ext
    let t := (smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw x).val
    have hb := (smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw x).property
    have ht : t ∈ Ioo (-w) (R-w) := ⟨by dsimp [t]; linarith [hb.1],by dsimp [t]; linarith [hb.2]⟩
    have hs := NearestPoint.level_offset_spec hS R hreach hw (by linarith) x.property ht
    change NearestPoint.levelProjection hS R w (x.val+t • NearestPoint.levelNormal hS R w x.val) = x.val
    rw [NearestPoint.levelProjection,hs.1]
    exact (NearestPoint.level_offset_reconstruction hS R hreach hw (by linarith) x.property ht).symm
  right_inv z := by
    apply Subtype.ext
    have hz := smoothDistance_level_mem_positiveTube hw hwR ρ hρ hρw z.property
    change (smoothDistanceLevelProjection hS R hreach hw hwR ρ hρ hρw z).val+
      (smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw
        (smoothDistanceLevelProjection hS R hreach hw hwR ρ hρ hρw z)).val •
        NearestPoint.levelNormal hS R w
          (smoothDistanceLevelProjection hS R hreach hw hwR ρ hρ hρw z).val = z.val
    rw [smoothDistanceNormalHeight_levelProjection hS R hreach hw hwR ρ hρ hρw z]
    exact NearestPoint.levelProjection_offset hS R hreach hw (by linarith) hz.1 hz.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.add
      ((continuous_subtype_val.comp (continuous_smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw)).smul
        (NearestPoint.continuous_levelNormal_on_level hS R hreach hw (by linarith)))
  continuous_invFun := continuous_smoothDistanceLevelProjection hS R hreach hw hwR ρ hρ hρw

@[simp]
theorem smoothDistanceLevelHomeomorph_apply (x : {x : E | infDist x S = w}) :
    (smoothDistanceLevelHomeomorph hS R hreach hw hwR ρ hρ hρw x).val =
      x.val+(smoothDistanceNormalHeight hS R hreach hw hwR ρ hρ hρw x).val •
        NearestPoint.levelNormal hS R w x.val := rfl

@[simp]
theorem smoothDistanceLevelHomeomorph_symm_apply
    (z : {z : E | smoothDistance S ρ hρ z = w}) :
    ((smoothDistanceLevelHomeomorph hS R hreach hw hwR ρ hρ hρw).symm z).val =
      NearestPoint.levelProjection hS R w z.val := rfl

/-- The homeomorphism moves every point by at most the mollifier radius. -/
theorem smoothDistanceLevelHomeomorph_displacement_le (x : {x : E | infDist x S = w}) :
    dist (smoothDistanceLevelHomeomorph hS R hreach hw hwR ρ hρ hρw x).val x.val ≤ ρ := by
  rw [smoothDistanceLevelHomeomorph_apply,dist_eq_norm,add_sub_cancel_left,norm_smul,
    NearestPoint.norm_levelNormal hS R hw (by linarith) x.property,mul_one,Real.norm_eq_abs]
  exact abs_smoothDistanceNormalHeight_le hS R hreach hw hwR ρ hρ hρw x

/-- The same ambient displacement bound holds for the explicit inverse. -/
theorem smoothDistanceLevelHomeomorph_symm_displacement_le
    (z : {z : E | smoothDistance S ρ hρ z = w}) :
    dist ((smoothDistanceLevelHomeomorph hS R hreach hw hwR ρ hρ hρw).symm z).val z.val ≤ ρ := by
  have hh := smoothDistanceLevelHomeomorph_displacement_le hS R hreach hw hwR ρ hρ hρw
    ((smoothDistanceLevelHomeomorph hS R hreach hw hwR ρ hρ hρw).symm z)
  simpa only [Homeomorph.apply_symm_apply,dist_comm] using hh

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.smoothDistance_level_mem_positiveTube,
      ``ExtendibilityPaper.Geometry.continuous_smoothDistanceLevelProjection,
      ``ExtendibilityPaper.Geometry.smoothDistanceNormalHeight_levelProjection,
      ``ExtendibilityPaper.Geometry.smoothDistanceLevelHomeomorph,
      ``ExtendibilityPaper.Geometry.smoothDistanceLevelHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.smoothDistanceLevelHomeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.smoothDistanceLevelHomeomorph_displacement_le,
      ``ExtendibilityPaper.Geometry.smoothDistanceLevelHomeomorph_symm_displacement_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
