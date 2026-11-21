import ExtendibilityPaper.Geometry.ImmersedHalfSpaceBoundaryAtlas
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlasSmoothLift

/-!
# An immersed region constructed from its actual halfspace charts

The boundary is the intrinsic boundary subtype, with the hypersurface atlas
derived by restricting the original charts. Its inclusion is smooth and has
injective differential. No separate boundary parametrization is supplied.
-/

noncomputable section
open Set Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData

variable {d : ℕ} [NeZero d] {X : Type*} [TopologicalSpace X]
  {F : X → Ambient d} (A : AtlasData F)

/-- Compactness of the actual source passes to its intrinsic boundary. -/
theorem compactSpace_boundary [CompactSpace X] : CompactSpace A.Boundary := by
  let := A.chartedSpace
  let := A.isManifold
  apply isCompact_iff_compactSpace.mp
  exact ((𝓡∂ d).isClosed_boundary (M := X) (n := ∞) (by simp)).isCompact

/-- The literal intrinsic-boundary inclusion is smooth for the two
independently constructed atlases. -/
theorem contMDiff_boundary_inclusion :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ContMDiff (𝓡 (d-1)) (𝓡∂ d) ∞ (Subtype.val : A.Boundary → X) := by
  let := A.chartedSpace
  let := A.boundaryChartedSpace
  exact A.contMDiff_of_physical continuous_subtype_val A.contMDiff_boundary_physical

/-- Injectivity follows from the proved physical immersion of the boundary. -/
theorem mfderiv_boundary_inclusion_injective (x : A.Boundary) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡∂ d) (Subtype.val : A.Boundary → X) x) := by
  let := A.chartedSpace
  let := A.boundaryChartedSpace
  let := A.isManifold
  let := A.boundary_isManifold
  have hi := A.contMDiff_boundary_inclusion.mdifferentiableAt (x := x) (by simp)
  have hF := (A.contMDiff_physical A.continuous_physical).mdifferentiableAt (x := x.val) (by simp)
  have hc := mfderiv_comp x hF hi
  intro v v' hv
  apply A.mfderiv_boundary_physical_injective x
  change mfderiv (𝓡 (d-1)) (𝓡 d) (F ∘ Subtype.val) x v =
    mfderiv (𝓡 (d-1)) (𝓡 d) (F ∘ Subtype.val) x v'
  rw [hc]
  exact congrArg (mfderiv (𝓡∂ d) (𝓡 d) F x.val) hv

/-- The actual constructed smooth boundary, with its intrinsic source
occurrences and literal subtype inclusion. -/
def smoothBoundary :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    SmoothBoundary d X A.Boundary := by
  let := A.chartedSpace
  let := A.boundaryChartedSpace
  exact {
    inclusion := ⟨Subtype.val,A.contMDiff_boundary_inclusion⟩
    embedding := Topology.IsEmbedding.subtypeVal
    range_eq := Subtype.range_coe_subtype
    differential_injective := A.mfderiv_boundary_inclusion_injective }

/-- The original physical map is now a full immersed region with its
constructed boundary, retaining the original topological source. -/
def immersedRegion :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ImmersedRegion d X A.Boundary := by
  let := A.chartedSpace
  let := A.boundaryChartedSpace
  exact {
    boundary := A.smoothBoundary
    map := ⟨F,A.contMDiff_physical A.continuous_physical⟩
    differential_injective := A.mfderiv_physical_injective A.continuous_physical }

@[simp] theorem immersedRegion_map (x : X) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    A.immersedRegion.map x = F x := rfl

@[simp] theorem immersedRegion_boundary_inclusion (x : A.Boundary) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    A.immersedRegion.boundary.inclusion x = x.val := rfl

@[simp] theorem immersedRegion_boundaryMap (x : A.Boundary) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    A.immersedRegion.boundaryMap x = F x.val := rfl

end ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.compactSpace_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.contMDiff_boundary_inclusion,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.mfderiv_boundary_inclusion_injective,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.smoothBoundary,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.immersedRegion,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.immersedRegion_map,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.immersedRegion_boundary_inclusion,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.immersedRegion_boundaryMap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
