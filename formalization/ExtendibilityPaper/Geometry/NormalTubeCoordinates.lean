import ExtendibilityPaper.Geometry.NormalTubeNearestPoint
import ExtendibilityPaper.Geometry.NearestPointContinuity

/-!
# Actual continuous normal coordinates on an embedded tube

Global normal-strip injectivity and compactness give metric nearest points.
Their continuity, together with the compact boundary embedding, proves
continuity of the source foot. The signed coordinate is the actual normal
coefficient. No inverse-continuity or tubular-neighborhood conclusion is
assumed.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable (f : ImmersedRegion d M N) (normal : f.UnitNormal) {R : ℝ}

/-- Injectivity of the open normal strip includes injectivity of its zero
section, so physical boundary points retain their actual source identity. -/
theorem boundaryMap_injective_of_normalTube_injOn (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R)) :
    Function.Injective f.boundaryMap := by
  intro x y hxy
  have he : (x,(0:ℝ)) = (y,0) := hTube
    ⟨mem_univ _, neg_neg_of_pos hR, hR⟩ ⟨mem_univ _, neg_neg_of_pos hR, hR⟩
    (by simpa only [WorkingCollar.normalTube, zero_smul, add_zero] using hxy)
  exact congrArg Prod.fst he

variable [CompactSpace N]

/-- The actual compact boundary map is an embedding, with no additional
Hausdorff assumption on the source. -/
theorem boundaryMap_isEmbedding_of_normalTube_injOn (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R)) :
    IsEmbedding f.boundaryMap :=
  (f.boundaryMap.contMDiff.continuous.isClosedEmbedding
    (f.boundaryMap_injective_of_normalTube_injOn normal hR hTube)).isEmbedding

variable (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))

/-- Source normal coordinates chosen from their proved unique existence. -/
def normalTubeCoordinates (z : thickening R (range f.boundaryMap)) :
    {p : N × ℝ // p ∈ univ ×ˢ Ioo (-R) R} :=
  ⟨(f.existsUnique_normalTube_coordinates normal hTube z.val z.property).choose,
    (f.existsUnique_normalTube_coordinates normal hTube z.val z.property).choose_spec.1.1⟩

theorem normalTubeCoordinates_right (z : thickening R (range f.boundaryMap)) :
    WorkingCollar.normalTube f normal (f.normalTubeCoordinates normal hTube z).val = z.val :=
  (f.existsUnique_normalTube_coordinates normal hTube z.val z.property).choose_spec.1.2

include hTube in
/-- The unique physical nearest-point choice varies continuously throughout
the actual metric tube. -/
theorem continuous_boundaryNearestPoint :
    Continuous (NearestPoint.map (isCompact_range f.boundaryMap.contMDiff.continuous) R) := by
  apply NearestPoint.continuous_map
  intro z hz y hy w hw hyd hwd
  let p := f.normalTubeCoordinates normal hTube ⟨z,hz⟩
  have hp : |p.val.2| < R := abs_lt.mpr p.property.2
  have hpz : WorkingCollar.normalTube f normal p.val = z :=
    f.normalTubeCoordinates_right normal hTube ⟨z,hz⟩
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨v, rfl⟩ := hw
  have hu : NormalTube.IsNearest f.boundaryMap (WorkingCollar.normalTube f normal p.val) u := by
    intro x
    rw [hpz, hyd]
    exact infDist_le_dist_of_mem ⟨x,rfl⟩
  have hv : NormalTube.IsNearest f.boundaryMap (WorkingCollar.normalTube f normal p.val) v := by
    intro x
    rw [hpz, hwd]
    exact infDist_le_dist_of_mem ⟨x,rfl⟩
  rw [f.normalTube_nearest_unique normal hTube p.val.1 p.val.2 hp u hu,
    f.normalTube_nearest_unique normal hTube p.val.1 p.val.2 hp v hv]

/-- The first inverse coordinate is the source representative of the
canonical metric nearest point, not an independently assumed projection. -/
theorem normalTubeCoordinates_nearest (z : thickening R (range f.boundaryMap)) :
    f.boundaryMap (f.normalTubeCoordinates normal hTube z).val.1 =
      (NearestPoint.map (isCompact_range f.boundaryMap.contMDiff.continuous) R z).val := by
  let p := f.normalTubeCoordinates normal hTube z
  obtain ⟨y, hy⟩ := (NearestPoint.map
    (isCompact_range f.boundaryMap.contMDiff.continuous) R z).property
  have hmin : NormalTube.IsNearest f.boundaryMap (WorkingCollar.normalTube f normal p.val) y := by
    intro x
    rw [f.normalTubeCoordinates_right normal hTube z, hy]
    exact NearestPoint.map_dist_le _ R z (f.boundaryMap x) ⟨x,rfl⟩
  have he := f.normalTube_nearest_unique normal hTube p.val.1 p.val.2
    (abs_lt.mpr p.property.2) y hmin
  exact (congrArg f.boundaryMap he).symm.trans hy

/-- The signed inverse coordinate is the actual normal coefficient. -/
theorem normalTubeCoordinates_height (z : thickening R (range f.boundaryMap)) :
    (f.normalTubeCoordinates normal hTube z).val.2 =
      inner ℝ (z.val - f.boundaryMap (f.normalTubeCoordinates normal hTube z).val.1)
        (normal.map (f.normalTubeCoordinates normal hTube z).val.1) := by
  conv_rhs => rw [← f.normalTubeCoordinates_right normal hTube z]
  simp [WorkingCollar.normalTube, real_inner_smul_left, normal.norm_one]

/-- Continuity of the inverse is derived from metric nearest-point
continuity and the signed-coefficient formula. -/
theorem continuous_normalTubeCoordinates (hR : 0 < R) :
    Continuous (f.normalTubeCoordinates normal hTube) := by
  have hfst : Continuous (fun z : thickening R (range f.boundaryMap) =>
      (f.normalTubeCoordinates normal hTube z).val.1) := by
    apply (f.boundaryMap_isEmbedding_of_normalTube_injOn normal hR hTube).continuous_iff.mpr
    have hc := continuous_subtype_val.comp (f.continuous_boundaryNearestPoint normal hTube)
    convert hc using 1
    funext z
    exact f.normalTubeCoordinates_nearest normal hTube z
  have hsnd : Continuous (fun z : thickening R (range f.boundaryMap) =>
      (f.normalTubeCoordinates normal hTube z).val.2) := by
    have hc := (continuous_subtype_val.sub (f.boundaryMap.contMDiff.continuous.comp hfst)).inner (𝕜 := ℝ)
      (normal.map.contMDiff.continuous.comp hfst)
    convert hc using 1
    funext z
    exact f.normalTubeCoordinates_height normal hTube z
  exact (hfst.prodMk hsnd).subtype_mk _

/-- The embedded normal tube is genuinely homeomorphic to its open source
strip. Its forward map is the literal normal formula. -/
def normalTubeHomeomorph (hR : 0 < R) :
    {p : N × ℝ // p ∈ univ ×ˢ Ioo (-R) R} ≃ₜ thickening R (range f.boundaryMap) where
  toFun p := ⟨WorkingCollar.normalTube f normal p.val,
    mem_thickening_iff.mpr ⟨f.boundaryMap p.val.1, ⟨p.val.1,rfl⟩,
      (f.normalTube_dist normal p.val.1 p.val.2).trans_lt (abs_lt.mpr p.property.2)⟩⟩
  invFun := f.normalTubeCoordinates normal hTube
  left_inv p := by
    apply Subtype.ext
    exact hTube (f.normalTubeCoordinates normal hTube _).property p.property
      (f.normalTubeCoordinates_right normal hTube _)
  right_inv z := Subtype.ext (f.normalTubeCoordinates_right normal hTube z)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (f.boundaryMap.contMDiff.continuous.comp (continuous_fst.comp continuous_subtype_val)).add
      ((continuous_snd.comp continuous_subtype_val).smul
        (normal.map.contMDiff.continuous.comp (continuous_fst.comp continuous_subtype_val)))
  continuous_invFun := f.continuous_normalTubeCoordinates normal hTube hR

@[simp] theorem normalTubeHomeomorph_apply (hR : 0 < R)
    (p : {p : N × ℝ // p ∈ univ ×ˢ Ioo (-R) R}) :
    (f.normalTubeHomeomorph normal hTube hR p).val = WorkingCollar.normalTube f normal p.val := rfl

@[simp] theorem normalTubeHomeomorph_symm_apply (hR : 0 < R)
    (z : thickening R (range f.boundaryMap)) :
    (f.normalTubeHomeomorph normal hTube hR).symm z =
      f.normalTubeCoordinates normal hTube z := rfl

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryMap_injective_of_normalTube_injOn,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryMap_isEmbedding_of_normalTube_injOn,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTubeCoordinates,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTubeCoordinates_right,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.continuous_boundaryNearestPoint,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTubeCoordinates_nearest,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTubeCoordinates_height,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.continuous_normalTubeCoordinates,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTubeHomeomorph,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTubeHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalTubeHomeomorph_symm_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
