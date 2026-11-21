import ExtendibilityPaper.Geometry.SmoothDistanceReferenceHeight
import ExtendibilityPaper.Geometry.SmoothDistanceReferenceCoverage
import ExtendibilityPaper.Geometry.SmoothDistanceNormalCoordinates
import ExtendibilityPaper.Geometry.SmoothLevelGraphIsotopy

/-! # An actual smooth isotopy from a mollified distance level to its correction

Every regularity, curvature, normal-tube, and height-smoothness input of the
ambient graph construction is discharged from reach and the concrete scalar
comparison estimates. The reference kernel is any positive η below ρ.
-/
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDistanceReference
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume:Measure E)]
variable {S:Set E} (hS:IsCompact S) (hne:S.Nonempty) (R:ℝ)
  (hreach:∀z∈thickening R S,∃!p:E,p∈S ∧ dist z p=infDist z S)
  {w ρ η:ℝ} (hw:0<w) (hwR:w≤R/8)
  (hρ:0<ρ) (hρsmall:ρ≤w/16384) (hη:0<η) (hηρ:η≤ρ)
  {f:E→ℝ} (hf:ContDiff ℝ ∞ f)
  (hvalue:∀z,|f z-infDist z S|≤11*ρ)
  (hder:∀z,f z=w→‖fderiv ℝ f z-fderiv ℝ (smoothDistance S ρ hρ) z‖≤(5/16:ℝ))

include hw hρsmall in
private theorem correction_budget : ρ≤w/4096 := by linarith

include hS hreach hw hwR hρsmall hηρ in
private theorem reference_regular (x:E) (hx:smoothDistance S η hη x=w) :
    0<‖fderiv ℝ (smoothDistance S η hη) x‖ :=
  lt_of_lt_of_le (by norm_num) (smoothDistance_level_regular hS R hreach hw hwR η hη
    (by linarith) hx).1

include hS hreach hw hwR hρsmall hηρ in
private theorem reference_curvature (x:E) (hx:smoothDistance S η hη x=w) :
    (w/128)*‖fderiv ℝ (SmoothLevel.normal (smoothDistance S η hη)) x‖≤1 := by
  have hh := (smoothDistance_level_regular hS R hreach hw hwR η hη (by linarith) hx).2.2
  calc
    _ ≤ (w/128)*(32/w) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (1/4:ℝ) := by field_simp; ring
    _ ≤ 1 := by norm_num

/-- The explicit smooth isotopy, with no supplied tube or deformation. -/
def isotopy (u:ℝ) : E ≃ₘ[ℝ] E :=
  SmoothLevel.graphIsotopy (contDiff_smoothDistance S η hη)
    (isCompact_smoothDistance_level hS hne η hη w)
    (reference_regular hS R hreach hw hwR hρsmall hη hηρ) (by positivity)
    (smoothDistanceLevel_normalMap_injOn hS R hreach hw hwR η hη (by linarith))
    (fun x=>(height hS R hreach hw hwR hρ (correction_budget hw hρsmall) hη hηρ hf hvalue hder x).val)
    (continuous_subtype_val.comp (continuous_height hS R hreach hw hwR hρ
      (correction_budget hw hρsmall) hη hηρ hf hvalue hder))
    (fun x=>by
      have hh := abs_le.mpr (height hS R hreach hw hwR hρ (correction_budget hw hρsmall)
        hη hηρ hf hvalue hder x).property
      change |(height hS R hreach hw hwR hρ (correction_budget hw hρsmall) hη hηρ hf hvalue hder x).val|≤(w/128)/4
      linarith)
    (reference_curvature hS R hreach hw hwR hρsmall hη hηρ)
    (exists_local_smooth_height hS R hreach hw hwR hρ (correction_budget hw hρsmall) hη hηρ hf hvalue hder) u

theorem contDiff_isotopy :
    ContDiff ℝ ∞ (fun p:ℝ×E=>isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder p.1 p.2) :=
  SmoothLevel.contDiff_graphIsotopy _ _ _ _ _ _ _ _ _ _

theorem contDiff_isotopy_symm :
    ContDiff ℝ ∞ (fun p:ℝ×E=>(isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder p.1).symm p.2) :=
  SmoothLevel.contDiff_graphIsotopy_symm _ _ _ _ _ _ _ _ _ _

theorem isotopy_zero (z:E) :
    isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 0 z=z :=
  SmoothLevel.graphIsotopy_zero _ _ _ _ _ _ _ _ _ _ z

theorem isotopy_fixed (u:ℝ) {z:E}
    (hz:z∉cthickening (5*(w/128)/8) {x:E|smoothDistance S η hη x=w}) :
    isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder u z=z :=
  SmoothLevel.graphIsotopy_fixed _ _ _ _ _ _ _ _ _ _ u hz

theorem isotopy_one_level (x:{x:E|smoothDistance S η hη x=w}) :
    isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1 x.val=
      x.val+(height hS R hreach hw hwR hρ (correction_budget hw hρsmall) hη hηρ hf hvalue hder x).val •
        SmoothLevel.normal (smoothDistance S η hη) x.val :=
  SmoothLevel.graphIsotopy_one_level _ _ _ _ _ _ _ _ _ _ x

/-- Every final image point lies on the unchanged corrected level. -/
theorem isotopy_one_mem_level (x:{x:E|smoothDistance S η hη x=w}) :
    f (isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1 x.val)=w := by
  rw [isotopy_one_level]
  exact height_spec hS R hreach hw hwR hρ (correction_budget hw hρsmall) hη hηρ hf hvalue hder x

/-- The final graph exhausts the entire unchanged corrected level. -/
theorem isotopy_one_image_level :
    isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder 1 ''
      {x:E|smoothDistance S η hη x=w}={z:E|f z=w} := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact isotopy_one_mem_level hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder ⟨x,hx⟩
  · intro hz
    have hraw:|infDist z S-w|≤11*ρ := by
      have hh:=hvalue z
      rw [hz] at hh
      simpa only [abs_sub_comm] using hh
    obtain ⟨x,t,ht,he⟩:=exists_reference_normal_coordinates hS R hreach hw hwR hρ
      (correction_budget hw hρsmall) hη hηρ hne hraw
    refine ⟨x.val,x.property,?_⟩
    rw [isotopy_one_level]
    have hheight := height_unique hS R hreach hw hwR hρ (correction_budget hw hρsmall)
      hη hηρ hf hvalue hder x (abs_le.mp (ht.trans (by linarith))) (by rw [←he]; exact hz)
    rw [hheight]
    exact he.symm

include hne hw hρsmall hηρ in
/-- The fixed normal-graph support lies in the ordinary twice-width
closed neighborhood of the original patch. -/
theorem reference_support_subset_patch :
    cthickening (5*(w/128)/8) {x:E|smoothDistance S η hη x=w} ⊆ cthickening (2*w) S := by
  have hlevel:{x:E|smoothDistance S η hη x=w}⊆cthickening (w+η) S := by
    intro z hz
    rw [mem_cthickening_iff]
    apply (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) (by positivity : 0≤w+η)).mpr
    exact (smoothDistance_level_distance_bounds η hη hz).2
  exact ((cthickening_subset_of_subset (5*(w/128)/8) hlevel).trans
    (cthickening_cthickening_subset (by positivity) (by positivity : 0≤w+η) S)).trans
    (cthickening_mono (by linarith : 5*(w/128)/8+(w+η)≤2*w) S)

/-- All times fix the exterior of a literal neighborhood of the original
patch; the support does not depend on the reference kernel or final target radius. -/
theorem isotopy_fixed_outside_patch (u:ℝ) {z:E} (hz:z∉cthickening (2*w) S) :
    isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder u z=z :=
  isotopy_fixed hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder u
    (fun h=>hz (reference_support_subset_patch hne hw hρsmall hη hηρ h))

/-- The inverse isotopy has the identical fixed exterior. -/
theorem isotopy_symm_fixed_outside_patch (u:ℝ) {z:E} (hz:z∉cthickening (2*w) S) :
    (isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder u).symm z=z := by
  apply (isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder u).injective
  exact ((isotopy hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder u).apply_symm_apply z).trans
    (isotopy_fixed_outside_patch hS hne R hreach hw hwR hρ hρsmall hη hηρ hf hvalue hder u hz).symm

end ExtendibilityPaper.Geometry.SmoothDistanceReference

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.reference_support_subset_patch,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.isotopy_fixed_outside_patch,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.isotopy_symm_fixed_outside_patch,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.isotopy,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.contDiff_isotopy,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.contDiff_isotopy_symm,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.isotopy_zero,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.isotopy_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.isotopy_one_level,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.isotopy_one_mem_level,
      ``ExtendibilityPaper.Geometry.SmoothDistanceReference.isotopy_one_image_level] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
