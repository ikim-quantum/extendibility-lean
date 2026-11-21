import ExtendibilityPaper.Geometry.QuarterNeighborhoodManifold
import ExtendibilityPaper.Geometry.SmoothSublevelManifold

/-!
# An actual immersed-region package for the constructive smoothing

Both the source and its boundary use the atlases constructed from the
literal smoothed distance. The normal is its actual normalized gradient.
This packages the proved shape bound and normal-strip injection, without
postulating an inward collar or ball topology.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.QuarterNeighborhood

variable {d : ℕ} [NeZero d] {S : Set (Ambient d)}
  (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : Ambient d,p ∈ S ∧ dist z p = infDist z S)
  {a : ℝ} (ha : 0 < a) (haR : a ≤ R/2)

abbrev Source (S : Set (Ambient d)) (a : ℝ) (ha : 0 < a) :=
  {x : Ambient d // definingFunction S a ha x ≤ a/4}

@[instance_reducible] def sourceChartedSpace :
    ChartedSpace (EuclideanHalfSpace d) (Source S a ha) :=
  SmoothSublevel.sublevelChartedSpace (contDiff_definingFunction S a ha)
    (boundary_regular hS R hreach ha haR)

theorem source_isManifold :
    letI := sourceChartedSpace hS R hreach ha haR
    IsManifold (𝓡∂ d) ∞ (Source S a ha) :=
  SmoothSublevel.sublevel_isManifold (contDiff_definingFunction S a ha)
    (boundary_regular hS R hreach ha haR)

def immersion :
    letI := sourceChartedSpace hS R hreach ha haR
    letI := boundaryChartedSpace hS R hreach ha haR
    ImmersedRegion d (Source S a ha) (Boundary S a ha) :=
  SmoothSublevel.immersedRegion (contDiff_definingFunction S a ha)
    (boundary_regular hS R hreach ha haR)

theorem immersion_image :
    letI := sourceChartedSpace hS R hreach ha haR
    letI := boundaryChartedSpace hS R hreach ha haR
    range (immersion hS R hreach ha haR).map = region S a ha := by
  let := sourceChartedSpace hS R hreach ha haR
  let := boundaryChartedSpace hS R hreach ha haR
  change range (Subtype.val : Source S a ha → Ambient d) = _
  rw [Subtype.range_coe_subtype]
  rfl

omit [NeZero d] in
include hS in
theorem compactSpace_source (hne : S.Nonempty) : CompactSpace (Source S a ha) :=
  isCompact_iff_compactSpace.mp (isCompact_region hS hne a ha)

omit [NeZero d] in
include hS in
theorem compactSpace_boundary (hne : S.Nonempty) : CompactSpace (Boundary S a ha) :=
  isCompact_iff_compactSpace.mp
    (isCompact_smoothDistance_level hS hne (radius a) (radius_pos ha) (a/4))

/-- This actual smooth unit normal is supplied by the scalar gradient. -/
def unitNormal :
    letI := sourceChartedSpace hS R hreach ha haR
    letI := boundaryChartedSpace hS R hreach ha haR
    (immersion hS R hreach ha haR).UnitNormal := by
  let := sourceChartedSpace hS R hreach ha haR
  let := boundaryChartedSpace hS R hreach ha haR
  refine {
    map := normalMap hS R hreach ha haR
    norm_one := normalMap_norm hS R hreach ha haR
    orthogonal := ?_ }
  intro x v
  change @inner ℝ (Ambient d) _
    (mfderiv (𝓡 (d-1)) (𝓡 d) (fun z : Boundary S a ha => z.val) x v)
    (SmoothLevel.normal (definingFunction S a ha) x.val) = 0
  exact SmoothLevel.level_normal_orthogonal (contDiff_definingFunction S a ha)
    (boundary_regular hS R hreach ha haR) x v

theorem immersion_curvature :
    letI := sourceChartedSpace hS R hreach ha haR
    letI := boundaryChartedSpace hS R hreach ha haR
    (immersion hS R hreach ha haR).CurvatureBound (unitNormal hS R hreach ha haR) (a/128) := by
  let := sourceChartedSpace hS R hreach ha haR
  let := boundaryChartedSpace hS R hreach ha haR
  intro x v
  exact normalMap_curvature hS R hreach ha haR x v

theorem immersion_normalTube_injOn :
    letI := sourceChartedSpace hS R hreach ha haR
    letI := boundaryChartedSpace hS R hreach ha haR
    InjOn (NormalTube.normalMap (immersion hS R hreach ha haR).boundaryMap
      (unitNormal hS R hreach ha haR).map) (univ ×ˢ Ioo (-(a/512)) (a/512)) := by
  let := sourceChartedSpace hS R hreach ha haR
  let := boundaryChartedSpace hS R hreach ha haR
  exact normalMap_tube_injOn hS R hreach ha haR

end ExtendibilityPaper.Geometry.QuarterNeighborhood

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.sourceChartedSpace,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.source_isManifold,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.immersion,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.immersion_image,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.compactSpace_source,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.compactSpace_boundary,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.unitNormal,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.immersion_curvature,
      ``ExtendibilityPaper.Geometry.QuarterNeighborhood.immersion_normalTube_injOn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
