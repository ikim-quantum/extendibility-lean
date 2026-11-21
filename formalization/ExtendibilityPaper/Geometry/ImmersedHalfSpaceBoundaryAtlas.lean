import ExtendibilityPaper.Geometry.ImmersedHalfSpaceBoundaryReadout
import ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas
import ExtendibilityPaper.Geometry.OpenPartialHomeomorphSetRestriction
import ExtendibilityPaper.Geometry.SmoothLevelManifold

/-!
# The actual hypersurface atlas on an immersed halfspace atlas's boundary

Each original halfspace chart is restricted to the intrinsic boundary.
The zero-depth target is the literal regular scalar level of a coordinate
projection, whose constructed smooth level chart supplies Euclidean boundary
coordinates. Ambient formulas compose with the original physical chart.
-/

noncomputable section
set_option linter.style.haveILetI false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData

variable {d : ℕ} [NeZero d] {X : Type*} [TopologicalSpace X]
variable {F : X → Ambient d} (A : AtlasData F)

/-- The intrinsic manifold boundary, in the already existing source topology. -/
def boundarySet : Set X :=
  letI := A.chartedSpace
  (𝓡∂ d).boundary X

abbrev Boundary := ↥A.boundarySet

/-- Every boundary occurrence has an actual hypersurface chart with ambient
physical formulas, constructed from the original halfspace chart. -/
theorem exists_boundaryChartData (x : A.Boundary) :
    ∃ B : ImmersedHypersurfaceAtlas.ChartData (fun z : A.Boundary => F z.val),
      x ∈ B.chart.source := by
  let C := A.localChart x.val
  have hmatch : ∀ y ∈ C.chart.source, y ∈ A.boundarySet ↔ C.chart y ∈ halfSpaceBoundarySet d := by
    intro y hy
    exact A.mem_boundary_iff_localChart_zero x.val y hy
  let e : OpenPartialHomeomorph A.Boundary (halfSpaceBoundarySet d) :=
    restrictMatchingSets C.chart A.boundarySet (halfSpaceBoundarySet d) hmatch x (A.mem_source x.val)
  have he_apply (y : A.Boundary) (hy : y.val ∈ C.chart.source) : (e y).val = C.chart y.val :=
    restrictMatchingSets_apply C.chart _ _ hmatch x (A.mem_source x.val) y hy
  have he_symm (y : halfSpaceBoundarySet d) (hy : y.val ∈ C.chart.target) :
      (e.symm y).val = C.chart.symm y.val :=
    restrictMatchingSets_symm_apply C.chart _ _ hmatch x (A.mem_source x.val) y hy
  let H : halfSpaceBoundarySet d ≃ₜ {z : Ambient d | depthCoordinate d z = 0} :=
    halfSpaceBoundaryHomeomorph d
  let p : {z : Ambient d | depthCoordinate d z = 0} := H (e x)
  let L := SmoothLevel.levelChartData (contDiff_depthCoordinate (d := d))
    (fun z => depthCoordinate_regular z.val) p
  let c := (e.trans H.toOpenPartialHomeomorph).trans L.chart
  have hsrc {y : A.Boundary} (hy : y ∈ c.source) :
      y.val ∈ C.chart.source ∧ H (e y) ∈ L.chart.source := by
    change (y ∈ e.source ∧ e y ∈ univ) ∧ H (e y) ∈ L.chart.source at hy
    exact ⟨hy.1.1,hy.2⟩
  have htgt {v : Ambient (d-1)} (hv : v ∈ c.target) :
      v ∈ L.chart.target ∧ (H.symm (L.chart.symm v)).val ∈ C.chart.target := by
    change v ∈ L.chart.target ∧ L.chart.symm v ∈ (e.trans H.toOpenPartialHomeomorph).target at hv
    have hv' := hv.2
    change (L.chart.symm v ∈ univ ∧ H.symm (L.chart.symm v) ∈ e.target) at hv'
    exact ⟨hv.1,hv'.2⟩
  let B : ImmersedHypersurfaceAtlas.ChartData (fun z : A.Boundary => F z.val) := {
    chart := c
    forward := L.forward ∘ C.forward
    inverse := C.inverse ∘ L.inverse
    forward_smooth := by
      intro y hy
      exact L.forward_smooth.contDiffAt.comp (F y.val) (C.forward_smooth y.val (hsrc hy).1)
    inverse_smooth := by
      intro v hv
      have hv' := htgt hv
      have hC := C.inverse_smooth (H.symm (L.chart.symm v)).val hv'.2
      change ContDiffAt ℝ ∞ C.inverse (L.chart.symm v).val at hC
      have heq : (L.chart.symm v).val = L.inverse v := L.symm_eq hv'.1
      rw [heq] at hC
      exact hC.comp v ((L.inverse_smooth v hv'.1).contDiffAt (L.chart.open_target.mem_nhds hv'.1))
    chart_eq := by
      intro y hy
      change L.chart (H (e y)) = L.forward (C.forward (F y.val))
      rw [L.chart_eq (H (e y))]
      change L.forward (e y).val.val = L.forward (C.forward (F y.val))
      rw [he_apply y (hsrc hy).1,C.chart_eq y.val (hsrc hy).1]
    symm_eq := by
      intro v hv
      have hv' := htgt hv
      change F (e.symm (H.symm (L.chart.symm v))).val = C.inverse (L.inverse v)
      rw [he_symm _ hv'.2,C.symm_eq _ hv'.2]
      change C.inverse (L.chart.symm v).val = C.inverse (L.inverse v)
      exact congrArg C.inverse (L.symm_eq hv'.1) }
  refine ⟨B,?_⟩
  change (x ∈ e.source ∧ e x ∈ univ) ∧ H (e x) ∈ L.chart.source
  exact ⟨⟨A.mem_source x.val,mem_univ _⟩,
    SmoothLevel.mem_levelChartData_source _ _ p⟩

/-- The boundary chart at each point is selected from the proved actual
restriction-and-level construction. -/
def boundaryChartData (x : A.Boundary) :
    ImmersedHypersurfaceAtlas.ChartData (fun z : A.Boundary => F z.val) :=
  (A.exists_boundaryChartData x).choose

theorem mem_boundaryChartData_source (x : A.Boundary) :
    x ∈ (A.boundaryChartData x).chart.source :=
  (A.exists_boundaryChartData x).choose_spec

/-- Covering boundary chart data on the literal intrinsic boundary subtype. -/
def boundaryAtlasData : ImmersedHypersurfaceAtlas.AtlasData (fun z : A.Boundary => F z.val) where
  localChart := A.boundaryChartData
  mem_source := A.mem_boundaryChartData_source

@[instance_reducible] def boundaryChartedSpace : ChartedSpace (Ambient (d-1)) A.Boundary :=
  A.boundaryAtlasData.chartedSpace

theorem boundary_isManifold :
    letI := A.boundaryChartedSpace
    IsManifold (𝓡 (d-1)) ∞ A.Boundary := A.boundaryAtlasData.isManifold

theorem contMDiff_boundary_physical :
    letI := A.boundaryChartedSpace
    ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun z : A.Boundary => F z.val) :=
  A.boundaryAtlasData.contMDiff_physical

theorem mfderiv_boundary_physical_injective (x : A.Boundary) :
    letI := A.boundaryChartedSpace
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡 d) (fun z : A.Boundary => F z.val) x) :=
  A.boundaryAtlasData.mfderiv_physical_injective x

end ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.exists_boundaryChartData,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.mem_boundaryChartData_source,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.boundaryAtlasData,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.boundaryChartedSpace,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.boundary_isManifold,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.contMDiff_boundary_physical,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.mfderiv_boundary_physical_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
