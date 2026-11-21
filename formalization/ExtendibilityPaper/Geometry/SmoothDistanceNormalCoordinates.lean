import ExtendibilityPaper.Geometry.SmoothDistanceReach
import ExtendibilityPaper.Geometry.CompactLevelNormalCoordinates

/-!
# Concrete normal coordinates for the smoothed distance level

The compact positive-reach input and the stated numerical smoothing budget
supply every hypothesis of the normal-coordinate construction. The actual
level has a collar of radius `w / 128`, with canonical nearest-point inverse
and exact signed distance. The ambient forward map is smooth on the open
regularity band, without requiring a manifold structure on the level.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}

/-- The proved ambient tube injectivity also holds with the literal level
subtype as source. -/
theorem smoothDistanceLevel_normalMap_injOn (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64) :
    InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // smoothDistance S ρ hρ x = w} → E)
      (fun x => SmoothLevel.normal (smoothDistance S ρ hρ) x.val))
      (univ ×ˢ Ioo (-(w/128)) (w/128)) := by
  intro p hp q hq he
  have hh := smoothDistanceNormalTube_injOn hS R hreach hw hwR ρ hρ hρw
    (show (p.1.val,p.2) ∈ {x : E | smoothDistance S ρ hρ x = w} ×ˢ
      Ioo (-(w/128)) (w/128) from ⟨p.1.property,hp.2⟩)
    (show (q.1.val,q.2) ∈ {x : E | smoothDistance S ρ hρ x = w} ×ˢ
      Ioo (-(w/128)) (w/128) from ⟨q.1.property,hq.2⟩) he
  exact Prod.ext (Subtype.ext (congrArg (fun a : E × ℝ => a.1) hh))
    (congrArg (fun a : E × ℝ => a.2) hh)

/-- An actual collar of the concrete smoothed level, with all regularity
and tube hypotheses discharged by the reach and convolution estimates. -/
def smoothDistanceNormalHomeomorph (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64) :
    ({x : E // smoothDistance S ρ hρ x = w} × Ioo (-(w/128)) (w/128)) ≃ₜ
      thickening (w/128) {x : E | smoothDistance S ρ hρ x = w} :=
  SmoothLevel.compactLevelNormalHomeomorph (contDiff_smoothDistance S ρ hρ)
    (isCompact_smoothDistance_level hS hne ρ hρ w)
    (fun x hx => (by norm_num : (0:ℝ)<1/2).trans_le
      (smoothDistance_level_regular hS R hreach hw hwR ρ hρ hρw hx).1)
    (smoothDistanceLevel_normalMap_injOn hS R hreach hw hwR ρ hρ hρw)

@[simp] theorem smoothDistanceNormalHomeomorph_apply
    (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (p : {x : E // smoothDistance S ρ hρ x = w} × Ioo (-(w/128)) (w/128)) :
    (smoothDistanceNormalHomeomorph hS hne R hreach hw hwR ρ hρ hρw p).val =
      p.1.val + p.2.val • SmoothLevel.normal (smoothDistance S ρ hρ) p.1.val := rfl

/-- The inverse foot is the actual canonical nearest point of the compact
literal level, not an additional chosen collar projection. -/
@[simp] theorem smoothDistanceNormalHomeomorph_symm_fst
    (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (z : thickening (w/128) {x : E | smoothDistance S ρ hρ x = w}) :
    ((smoothDistanceNormalHomeomorph hS hne R hreach hw hwR ρ hρ hρw).symm z).1 =
      NearestPoint.map (isCompact_smoothDistance_level hS hne ρ hρ w) (w/128) z := rfl

/-- The inverse signed height is the normal component of the displacement
from the canonical nearest point. -/
@[simp] theorem smoothDistanceNormalHomeomorph_symm_snd
    (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (z : thickening (w/128) {x : E | smoothDistance S ρ hρ x = w}) :
    (((smoothDistanceNormalHomeomorph hS hne R hreach hw hwR ρ hρ hρw).symm z).2 : ℝ) =
      let p := NearestPoint.map (isCompact_smoothDistance_level hS hne ρ hρ w) (w/128) z
      ⟪SmoothLevel.normal (smoothDistance S ρ hρ) p.val,z.val-p.val⟫_ℝ := rfl

/-- The distance from an offset point to its original foot is exactly the
absolute signed coordinate. -/
theorem smoothDistanceNormalHomeomorph_dist_foot
    (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (p : {x : E // smoothDistance S ρ hρ x = w} × Ioo (-(w/128)) (w/128)) :
    dist (smoothDistanceNormalHomeomorph hS hne R hreach hw hwR ρ hρ hρw p).val p.1.val =
      |p.2.val| := by
  simp only [smoothDistanceNormalHomeomorph_apply,dist_eq_norm,add_sub_cancel_left,
    norm_smul,(smoothDistance_level_regular hS R hreach hw hwR ρ hρ hρw p.1.property).2.1,
    mul_one,Real.norm_eq_abs]

/-- The same exact distance holds to the entire smoothed level. -/
theorem smoothDistanceNormalHomeomorph_infDist
    (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (p : {x : E // smoothDistance S ρ hρ x = w} × Ioo (-(w/128)) (w/128)) :
    infDist (smoothDistanceNormalHomeomorph hS hne R hreach hw hwR ρ hρ hρw p).val
      {x : E | smoothDistance S ρ hρ x = w} = |p.2.val| :=
  smoothDistanceNormalTube_infDist hS hne R hreach hw hwR ρ hρ hρw
    p.1.property p.2.val (abs_lt.mpr p.2.property)

/-- The forward ambient normal-offset formula is smooth on the full open
regularity band times the real line. No level manifold is used here. -/
theorem contDiffOn_smoothDistanceNormalTube (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64) :
    ContDiffOn ℝ ∞ (smoothDistanceNormalTube S ρ hρ)
      (openDistanceLevelBand S w ×ˢ univ) := by
  have hn : ContDiffOn ℝ ∞
      (fun p : E × ℝ => SmoothLevel.normal (smoothDistance S ρ hρ) p.1)
      (openDistanceLevelBand S w ×ˢ univ) :=
    (contDiffOn_smoothDistance_normal hS R hreach hw hwR ρ hρ hρw).comp
    contDiff_fst.contDiffOn (fun _ hp => hp.1)
  exact contDiff_fst.contDiffOn.add (contDiff_snd.contDiffOn.smul hn)

/-- In particular the ambient forward map is smooth at every parameter
whose base lies on the literal smoothed level. -/
theorem contDiffAt_smoothDistanceNormalTube (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x : E} (hx : smoothDistance S ρ hρ x = w) (t : ℝ) :
    ContDiffAt ℝ ∞ (smoothDistanceNormalTube S ρ hρ) (x,t) := by
  exact (contDiffOn_smoothDistanceNormalTube hS R hreach hw hwR ρ hρ hρw).contDiffAt
    (((isOpen_openDistanceLevelBand S w).prod isOpen_univ).mem_nhds
      ⟨smoothDistance_level_subset_openDistanceLevelBand hw ρ hρ hρw hx,mem_univ t⟩)

open Lean Elab Command in
run_cmd do
  for decl in #[``smoothDistanceLevel_normalMap_injOn, ``smoothDistanceNormalHomeomorph,
      ``smoothDistanceNormalHomeomorph_apply, ``smoothDistanceNormalHomeomorph_symm_fst,
      ``smoothDistanceNormalHomeomorph_symm_snd, ``smoothDistanceNormalHomeomorph_dist_foot,
      ``smoothDistanceNormalHomeomorph_infDist, ``contDiffOn_smoothDistanceNormalTube,
      ``contDiffAt_smoothDistanceNormalTube] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry
