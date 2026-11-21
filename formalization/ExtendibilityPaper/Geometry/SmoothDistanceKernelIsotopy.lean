import ExtendibilityPaper.Geometry.SmoothDistanceKernelHeight
import ExtendibilityPaper.Geometry.SmoothDistanceKernelCoverage
import ExtendibilityPaper.Geometry.SmoothDistanceNormalCoordinates
import ExtendibilityPaper.Geometry.SmoothLevelGraphIsotopy

/-! # Actual smooth isotopy between two mollifier kernels

The target kernel may be as large as width/1024. A smaller reference
kernel supplies the genuine smooth normal tube. Its actual graph height,
regularity and coverage are derived directly from the two mollifiers.
-/
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDistanceKernel
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume:Measure E)]
variable {S:Set E} (hS:IsCompact S) (hne:S.Nonempty) (R:ℝ)
  (hreach:∀z∈thickening R S,∃!p:E,p∈S ∧ dist z p=infDist z S)
  {w σ η:ℝ} (hw:0<w) (hwR:w≤R/8)
  (hσ:0<σ) (hσw:σ≤w/1024) (hη:0<η) (hησ:η≤σ/32)

include hS hreach hw hwR hσw hησ in
private theorem reference_regular (x:E) (hx:smoothDistance S η hη x=w) :
    0<‖fderiv ℝ (smoothDistance S η hη) x‖ :=
  lt_of_lt_of_le (by norm_num) (smoothDistance_level_regular hS R hreach hw hwR η hη
    (by linarith) hx).1

include hS hreach hw hwR hσw hησ in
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
    (reference_regular hS R hreach hw hwR hσw hη hησ) (by positivity)
    (smoothDistanceLevel_normalMap_injOn hS R hreach hw hwR η hη (by linarith))
    (fun x=>(height hS R hreach hw hwR hσ hσw hη hησ x).val)
    (continuous_subtype_val.comp (continuous_height hS R hreach hw hwR hσ hσw hη hησ))
    (fun x=>by
      have hh := abs_le.mpr (height hS R hreach hw hwR hσ hσw hη hησ x).property
      change |(height hS R hreach hw hwR hσ hσw hη hησ x).val|≤(w/128)/4
      linarith)
    (reference_curvature hS R hreach hw hwR hσw hη hησ)
    (exists_local_smooth_height hS R hreach hw hwR hσ hσw hη hησ) u

theorem contDiff_isotopy :
    ContDiff ℝ ∞ (fun p:ℝ×E=>isotopy hS hne R hreach hw hwR hσ hσw hη hησ p.1 p.2) :=
  SmoothLevel.contDiff_graphIsotopy _ _ _ _ _ _ _ _ _ _

theorem contDiff_isotopy_symm :
    ContDiff ℝ ∞ (fun p:ℝ×E=>(isotopy hS hne R hreach hw hwR hσ hσw hη hησ p.1).symm p.2) :=
  SmoothLevel.contDiff_graphIsotopy_symm _ _ _ _ _ _ _ _ _ _

theorem isotopy_zero (z:E) :
    isotopy hS hne R hreach hw hwR hσ hσw hη hησ 0 z=z :=
  SmoothLevel.graphIsotopy_zero _ _ _ _ _ _ _ _ _ _ z

theorem isotopy_fixed (u:ℝ) {z:E}
    (hz:z∉cthickening (5*(w/128)/8) {x:E|smoothDistance S η hη x=w}) :
    isotopy hS hne R hreach hw hwR hσ hσw hη hησ u z=z :=
  SmoothLevel.graphIsotopy_fixed _ _ _ _ _ _ _ _ _ _ u hz

theorem isotopy_one_level (x:{x:E|smoothDistance S η hη x=w}) :
    isotopy hS hne R hreach hw hwR hσ hσw hη hησ 1 x.val=
      x.val+(height hS R hreach hw hwR hσ hσw hη hησ x).val •
        SmoothLevel.normal (smoothDistance S η hη) x.val :=
  SmoothLevel.graphIsotopy_one_level _ _ _ _ _ _ _ _ _ _ x

/-- Every final image point lies on the unchanged target level. -/
theorem isotopy_one_mem_level (x:{x:E|smoothDistance S η hη x=w}) :
    smoothDistance S σ hσ (isotopy hS hne R hreach hw hwR hσ hσw hη hησ 1 x.val)=w := by
  rw [isotopy_one_level]
  exact height_spec hS R hreach hw hwR hσ hσw hη hησ x

/-- The final graph exhausts the entire unchanged target level. -/
theorem isotopy_one_image_level :
    isotopy hS hne R hreach hw hwR hσ hσw hη hησ 1 ''
      {x:E|smoothDistance S η hη x=w}={z:E|smoothDistance S σ hσ z=w} := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact isotopy_one_mem_level hS hne R hreach hw hwR hσ hσw hη hησ ⟨x,hx⟩
  · intro hz
    obtain ⟨x,t,ht,_htube,he⟩:=target_level_reference_coordinates
      hS hne R hreach hw hwR hσ hσw hη hησ hz
    refine ⟨x.val,x.property,?_⟩
    rw [isotopy_one_level]
    have hheight := height_unique hS R hreach hw hwR hσ hσw hη hησ x
      (abs_le.mp ht.le) (by rw [←he]; exact hz)
    rw [hheight]
    exact he.symm

include hne hw hσw hησ in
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
    isotopy hS hne R hreach hw hwR hσ hσw hη hησ u z=z :=
  isotopy_fixed hS hne R hreach hw hwR hσ hσw hη hησ u
    (fun h=>hz (reference_support_subset_patch hne hw hσw hη hησ h))

/-- The inverse isotopy has the identical fixed exterior. -/
theorem isotopy_symm_fixed_outside_patch (u:ℝ) {z:E} (hz:z∉cthickening (2*w) S) :
    (isotopy hS hne R hreach hw hwR hσ hσw hη hησ u).symm z=z := by
  apply (isotopy hS hne R hreach hw hwR hσ hσw hη hησ u).injective
  exact ((isotopy hS hne R hreach hw hwR hσ hσw hη hησ u).apply_symm_apply z).trans
    (isotopy_fixed_outside_patch hS hne R hreach hw hwR hσ hσw hη hησ u hz).symm

end ExtendibilityPaper.Geometry.SmoothDistanceKernel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.isotopy,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.contDiff_isotopy,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.contDiff_isotopy_symm,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.isotopy_zero,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.isotopy_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.isotopy_one_level,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.isotopy_one_mem_level,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.isotopy_one_image_level,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.reference_support_subset_patch,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.isotopy_fixed_outside_patch,
      ``ExtendibilityPaper.Geometry.SmoothDistanceKernel.isotopy_symm_fixed_outside_patch] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
