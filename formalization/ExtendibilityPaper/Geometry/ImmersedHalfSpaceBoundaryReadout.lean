import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas

/-!
# Boundary readout in every actual halfspace chart

Chart independence applies at every point of an atlas chart's source, not
only at its selected center. The zero-depth part of the halfspace is also
identified with the literal ambient scalar level by a value-preserving
homeomorphism. Its defining coordinate is smooth and everywhere regular.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas
variable {d : ℕ} [NeZero d]
variable {X : Type*} [TopologicalSpace X] {F : X → Ambient d}

namespace AtlasData
variable (A : AtlasData F)

/-- Every actual atlas chart detects interior at every point of its source. -/
theorem isInteriorPoint_iff_localChart (x y : X)
    (hy : y∈(A.localChart x).chart.source) :
    letI := A.chartedSpace;
    (𝓡∂ d).IsInteriorPoint y ↔ 0<((A.localChart x).chart y).val 0 := by
  let := A.chartedSpace
  let := A.isManifold
  have hatlas : (A.localChart x).chart ∈ atlas (EuclideanHalfSpace d) X := ⟨x,rfl⟩
  rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := 𝓡∂ d)
    (n := ∞) (by simp) hatlas hy]
  constructor
  · intro hi
    have h := (A.localChart x).chart.interior_extend_target_subset_interior_range hi
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  · intro hi
    apply (A.localChart x).chart.mem_interior_extend_target ((A.localChart x).chart.map_source hy)
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hi

/-- Boundary membership is independent of the selected chart center.
Only the actual smooth atlas is used, with no global physical injectivity. -/
theorem isBoundaryPoint_iff_localChart (x y : X)
    (hy : y∈(A.localChart x).chart.source) :
    letI := A.chartedSpace;
    (𝓡∂ d).IsBoundaryPoint y ↔ ((A.localChart x).chart y).val 0=0 := by
  let := A.chartedSpace
  let := A.isManifold
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    A.isInteriorPoint_iff_localChart x y hy,not_lt]
  exact ⟨fun h => le_antisymm h ((A.localChart x).chart y).property,fun h => h.le⟩

/-- The exact matching-set criterion for restricting any source chart to
its actual manifold boundary. -/
theorem mem_boundary_iff_localChart_zero (x y : X)
    (hy : y∈(A.localChart x).chart.source) :
    letI := A.chartedSpace;
    y∈(𝓡∂ d).boundary X ↔ ((A.localChart x).chart y).val 0=0 :=
  A.isBoundaryPoint_iff_localChart x y hy

/-- The inverse chart sends every zero-depth target point to the actual
source boundary, at the original source occurrence. -/
theorem localChart_symm_mem_boundary (x : X) (z : EuclideanHalfSpace d)
    (hz : z∈(A.localChart x).chart.target) (hzero : z.val 0=0) :
    letI := A.chartedSpace;
    (A.localChart x).chart.symm z∈(𝓡∂ d).boundary X := by
  let := A.chartedSpace
  apply (A.mem_boundary_iff_localChart_zero x _ ((A.localChart x).chart.map_target hz)).mpr
  rw [(A.localChart x).chart.right_inv hz]
  exact hzero

end AtlasData

/-- The literal zero-depth set of the halfspace. -/
def halfSpaceBoundarySet (d : ℕ) [NeZero d] : Set (EuclideanHalfSpace d) :=
  {z | z.val 0=0}

/-- The same locus as an actual scalar level in ambient coordinates. -/
def ambientZeroDepthSet (d : ℕ) [NeZero d] : Set (Ambient d) := {z | z 0=0}

/-- This homeomorphism changes only the subtype presentation, keeping every
ambient coordinate unchanged. It also applies in dimension one. -/
def halfSpaceBoundaryHomeomorph (d : ℕ) [NeZero d] :
    halfSpaceBoundarySet d ≃ₜ ambientZeroDepthSet d where
  toFun z := ⟨z.val.val,z.property⟩
  invFun z := ⟨⟨z.val,by rw [show z.val 0=0 from z.property]⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

@[simp] theorem halfSpaceBoundaryHomeomorph_apply (z : halfSpaceBoundarySet d) :
    (halfSpaceBoundaryHomeomorph d z).val=z.val.val := rfl

@[simp] theorem halfSpaceBoundaryHomeomorph_symm_apply (z : ambientZeroDepthSet d) :
    ((halfSpaceBoundaryHomeomorph d).symm z).val.val=z.val := rfl

/-- The exact scalar depth coordinate used in the boundary readout. -/
def depthCoordinate (d : ℕ) [NeZero d] : Ambient d → ℝ := fun z => z 0

theorem contDiff_depthCoordinate : ContDiff ℝ ∞ (depthCoordinate d) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).contDiff

theorem fderiv_depthCoordinate (z : Ambient d) :
    fderiv ℝ (depthCoordinate d) z=EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).fderiv

/-- The scalar defining the boundary has a nonzero derivative everywhere. -/
theorem depthCoordinate_regular (z : Ambient d) :
    0<‖fderiv ℝ (depthCoordinate d) z‖ := by
  rw [fderiv_depthCoordinate,norm_pos_iff]
  intro he
  have h := congrArg (fun D : Ambient d →L[ℝ] ℝ => D (EuclideanSpace.single (0 : Fin d) 1)) he
  norm_num at h

@[simp] theorem ambientZeroDepthSet_eq_level :
    ambientZeroDepthSet d={z | depthCoordinate d z=0} := rfl

end ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.isInteriorPoint_iff_localChart,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.isBoundaryPoint_iff_localChart,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.mem_boundary_iff_localChart_zero,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.localChart_symm_mem_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.halfSpaceBoundaryHomeomorph,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.halfSpaceBoundaryHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.halfSpaceBoundaryHomeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.contDiff_depthCoordinate,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.fderiv_depthCoordinate,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.depthCoordinate_regular,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.ambientZeroDepthSet_eq_level] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
