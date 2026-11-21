import ExtendibilityPaper.Geometry.SmoothDistanceTube
import ExtendibilityPaper.Geometry.SmoothLevelNearestPoint

/-!
# Reach and exact nearest points of the actual smoothed level

The level is compact and regular by the preceding concrete convolution
estimates. Its minimizing displacements are normal by the actual local graph
and Fermat argument. Combined with the proved global normal-strip
injectivity, this yields unique nearest points at radius `w/128`, exact
distance along each normal segment, and equality of the strip image with the
metric neighborhood. None of these geometric conclusions is an assumption.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}

private theorem smoothDistanceLevel_metric_data (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64) :
    (∀ x : {x : E // smoothDistance S ρ hρ x = w},
      ‖SmoothLevel.normal (smoothDistance S ρ hρ) x.val‖ = 1) ∧
    InjOn (NormalTube.normalMap
      (Subtype.val : {x : E // smoothDistance S ρ hρ x = w} → E)
      (fun x => SmoothLevel.normal (smoothDistance S ρ hρ) x.val))
      (univ ×ˢ Ioo (-(w/128)) (w/128)) ∧
    (∀ z (y : {x : E // smoothDistance S ρ hρ x = w}),
      NormalTube.IsNearest Subtype.val z y →
      ∃ t : ℝ, z = y.val+t • SmoothLevel.normal (smoothDistance S ρ hρ) y.val) := by
  refine ⟨fun x => (smoothDistance_level_regular hS R hreach hw hwR ρ hρ hρw x.property).2.1,
    ?_,?_⟩
  · intro p hp q hq he
    have hh := smoothDistanceNormalTube_injOn hS R hreach hw hwR ρ hρ hρw
      (show (p.1.val,p.2) ∈ {x : E | smoothDistance S ρ hρ x = w} ×ˢ
        Ioo (-(w/128)) (w/128) from ⟨p.1.property,hp.2⟩)
      (show (q.1.val,q.2) ∈ {x : E | smoothDistance S ρ hρ x = w} ×ˢ
        Ioo (-(w/128)) (w/128) from ⟨q.1.property,hq.2⟩) he
    exact Prod.ext (Subtype.ext (congrArg (fun a : E × ℝ => a.1) hh))
      (congrArg (fun a : E × ℝ => a.2) hh)
  · intro z y hy
    obtain ⟨t,ht,_⟩ := SmoothLevel.normal_direction_of_isNearest_level
      (contDiff_smoothDistance S ρ hρ) z y
      ((by norm_num : (0:ℝ)<1/2).trans_le
        (smoothDistance_level_regular hS R hreach hw hwR ρ hρ hρw y.property).1) hy
    exact ⟨t,ht⟩

/-- The distance of a point on a short normal segment to the entire
literal smoothed level is exactly its absolute signed parameter. -/
theorem smoothDistanceNormalTube_infDist (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x : E} (hx : smoothDistance S ρ hρ x = w) (t : ℝ) (ht : |t| < w/128) :
    infDist (smoothDistanceNormalTube S ρ hρ (x,t))
      {y : E | smoothDistance S ρ hρ y = w} = |t| := by
  let : CompactSpace {y : E // smoothDistance S ρ hρ y = w} :=
    isCompact_iff_compactSpace.mp (isCompact_smoothDistance_level hS hne ρ hρ w)
  obtain ⟨hn,hinj,hnormal⟩ := smoothDistanceLevel_metric_data hS R hreach hw hwR ρ hρ hρw
  simpa only [Subtype.range_coe_subtype,NormalTube.normalMap,smoothDistanceNormalTube] using
    NormalTube.normalMap_infDist
    (Subtype.val : {y : E // smoothDistance S ρ hρ y = w} → E)
    (fun y => SmoothLevel.normal (smoothDistance S ρ hρ) y.val)
    continuous_subtype_val hn hinj hnormal ⟨x,hx⟩ t ht

/-- The original foot is an actual nearest point on the whole level. -/
theorem smoothDistanceNormalTube_isNearest (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x : E} (hx : smoothDistance S ρ hρ x = w) (t : ℝ) (ht : |t| < w/128) :
    ∀ y, smoothDistance S ρ hρ y = w →
      dist (smoothDistanceNormalTube S ρ hρ (x,t)) x ≤
        dist (smoothDistanceNormalTube S ρ hρ (x,t)) y := by
  let : CompactSpace {y : E // smoothDistance S ρ hρ y = w} :=
    isCompact_iff_compactSpace.mp (isCompact_smoothDistance_level hS hne ρ hρ w)
  obtain ⟨hn,hinj,hnormal⟩ := smoothDistanceLevel_metric_data hS R hreach hw hwR ρ hρ hρw
  intro y hy
  exact NormalTube.normalMap_isNearest
    (Subtype.val : {y : E // smoothDistance S ρ hρ y = w} → E)
    (fun y => SmoothLevel.normal (smoothDistance S ρ hρ) y.val)
    continuous_subtype_val hn hinj hnormal ⟨x,hx⟩ t ht ⟨y,hy⟩

/-- Any other minimizing point on this level is the original foot.
This uniqueness implication does not need nonemptiness of the original set. -/
theorem smoothDistanceNormalTube_nearest_unique (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x : E} (hx : smoothDistance S ρ hρ x = w) (t : ℝ) (ht : |t| < w/128)
    {y : E} (hy : smoothDistance S ρ hρ y = w)
    (hmin : ∀ z, smoothDistance S ρ hρ z = w →
      dist (smoothDistanceNormalTube S ρ hρ (x,t)) y ≤
        dist (smoothDistanceNormalTube S ρ hρ (x,t)) z) : y = x := by
  obtain ⟨hn,hinj,hnormal⟩ := smoothDistanceLevel_metric_data hS R hreach hw hwR ρ hρ hρw
  have hh := NormalTube.normalMap_nearest_unique
    (Subtype.val : {y : E // smoothDistance S ρ hρ y = w} → E)
    (fun y => SmoothLevel.normal (smoothDistance S ρ hρ) y.val)
    hn hinj hnormal ⟨x,hx⟩ t ht ⟨y,hy⟩ (fun z => hmin z.val z.property)
  exact congrArg Subtype.val hh

/-- The image equality itself holds at every radius: compactness and
normality of nearest points suffice, even beyond the injective strip. -/
theorem image_smoothDistanceNormalTube_eq_thickening (hS : IsCompact S) (hne : S.Nonempty)
    (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64) (a : ℝ) :
    smoothDistanceNormalTube S ρ hρ ''
        ({x : E | smoothDistance S ρ hρ x = w} ×ˢ Ioo (-a) a) =
      thickening a {x : E | smoothDistance S ρ hρ x = w} := by
  let : CompactSpace {y : E // smoothDistance S ρ hρ y = w} :=
    isCompact_iff_compactSpace.mp (isCompact_smoothDistance_level hS hne ρ hρ w)
  obtain ⟨hn,_hinj,hnormal⟩ := smoothDistanceLevel_metric_data hS R hreach hw hwR ρ hρ hρw
  have hh := NormalTube.image_normalStrip_eq_thickening
    (Subtype.val : {y : E // smoothDistance S ρ hρ y = w} → E)
    (fun y => SmoothLevel.normal (smoothDistance S ρ hρ) y.val)
    continuous_subtype_val a hn hnormal
  rw [Subtype.range_coe_subtype] at hh
  rw [← hh]
  ext z
  constructor
  · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,he⟩
    exact ⟨(⟨x,hx⟩,t),⟨mem_univ _,ht⟩,he⟩
  · rintro ⟨⟨x,t⟩,⟨_,ht⟩,he⟩
    exact ⟨(x.val,t),⟨x.property,ht⟩,he⟩

/-- Every point of the actual metric tube has unique normal coordinates. -/
theorem existsUnique_smoothDistanceNormalTube_coordinates (hS : IsCompact S) (hne : S.Nonempty)
    (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    (z : E) (hz : z ∈ thickening (w/128) {x : E | smoothDistance S ρ hρ x = w}) :
    ∃! p : E × ℝ,
      p ∈ {x : E | smoothDistance S ρ hρ x = w} ×ˢ Ioo (-(w/128)) (w/128) ∧
        smoothDistanceNormalTube S ρ hρ p = z := by
  rw [← image_smoothDistanceNormalTube_eq_thickening hS hne R hreach hw hwR ρ hρ hρw] at hz
  obtain ⟨p,hp,hpz⟩ := hz
  refine ⟨p,⟨hp,hpz⟩,?_⟩
  intro q hq
  exact smoothDistanceNormalTube_injOn hS R hreach hw hwR ρ hρ hρw
    hq.1 hp (hq.2.trans hpz.symm)

/-- The literal smoothed level has actual reach at least `w/128`: every
point of that open metric neighborhood has exactly one nearest level point. -/
theorem smoothDistance_level_reach (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64) :
    ∀ z ∈ thickening (w/128) {x : E | smoothDistance S ρ hρ x = w},
      ∃! p : E, smoothDistance S ρ hρ p = w ∧
        dist z p = infDist z {x : E | smoothDistance S ρ hρ x = w} := by
  intro z hz
  obtain ⟨⟨x,t⟩,⟨⟨hx,ht⟩,rfl⟩,_⟩ :=
    existsUnique_smoothDistanceNormalTube_coordinates hS hne R hreach hw hwR ρ hρ hρw z hz
  have ht' : |t| < w/128 := abs_lt.mpr ht
  have hd : dist (smoothDistanceNormalTube S ρ hρ (x,t)) x = |t| := by
    simp only [smoothDistanceNormalTube,dist_eq_norm,add_sub_cancel_left,norm_smul,
      (smoothDistance_level_regular hS R hreach hw hwR ρ hρ hρw hx).2.1,
      mul_one,Real.norm_eq_abs]
  have hi := smoothDistanceNormalTube_infDist hS hne R hreach hw hwR ρ hρ hρw hx t ht'
  refine ⟨x,⟨hx,hd.trans hi.symm⟩,?_⟩
  intro y hy
  apply smoothDistanceNormalTube_nearest_unique hS R hreach hw hwR ρ hρ hρw hx t ht' hy.1
  intro q hq
  rw [hy.2]
  exact infDist_le_dist_of_mem hq

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.smoothDistanceNormalTube_infDist,
      ``ExtendibilityPaper.Geometry.smoothDistanceNormalTube_isNearest,
      ``ExtendibilityPaper.Geometry.smoothDistanceNormalTube_nearest_unique,
      ``ExtendibilityPaper.Geometry.image_smoothDistanceNormalTube_eq_thickening,
      ``ExtendibilityPaper.Geometry.existsUnique_smoothDistanceNormalTube_coordinates,
      ``ExtendibilityPaper.Geometry.smoothDistance_level_reach] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
