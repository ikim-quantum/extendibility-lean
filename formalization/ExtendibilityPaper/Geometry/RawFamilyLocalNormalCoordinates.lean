import ExtendibilityPaper.Geometry.RawFamilyNormalDepth

/-!
# Actual half-space coordinates for the raw normal-ray construction

The preferred chart of one reference collar turns every other immersion
into an actual smooth map on a linear half-space. Its derivative is exactly
the invertible reference differential, and its induced inward normal has
strictly positive inverse depth. No collar for the other immersion is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology

namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- The fixed collar's preferred Euclidean boundary chart. -/
def normalCoordinateBoundary (n x : N) : Ambient (d - 1) × Ambient 1 :=
  extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1))
    (n, (0 : EuclideanHalfSpace 1)) (x, (0 : EuclideanHalfSpace 1))

/-- The actual physical immersion written in that preferred collar chart. -/
def normalCoordinateMap (u : f.InnerNormalCollar normal R)
    (g : ImmersedRegion d M N) (n : N)
    (y : Ambient (d - 1) × Ambient 1) : Ambient d :=
  g.map (u.chart ((extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1))
    (n, (0 : EuclideanHalfSpace 1))).symm y))

omit [NeZero d] in
@[simp] theorem normalCoordinateBoundary_depth (n x : N) :
    depthCovector d (normalCoordinateBoundary n x) = 0 := by
  simp only [normalCoordinateBoundary, extChartAt_prod]
  rfl

omit [NeZero d] in
/-- The model range is the literal affine half-space based at the chosen
boundary coordinate; its depth covector is the one defining the normal. -/
theorem normalCoordinate_range (n : N) :
    range ((𝓡 (d - 1)).prod (𝓡∂ 1)) =
      {y | 0 ≤ depthCovector d (y - normalCoordinateBoundary n n)} := by
  rw [ModelWithCorners.range_prod]
  ext y
  simp only [ModelWithCorners.Boundaryless.range_eq_univ, mem_prod, mem_univ,
    true_and, mem_ofPred_eq, map_sub, normalCoordinateBoundary_depth, sub_zero]
  change (y.2 ∈ range (𝓡∂ 1)) ↔ 0 ≤ y.2 0
  rw [range_modelWithCornersEuclideanHalfSpace]
  rfl

theorem normalCoordinateMap_contDiffWithinAt
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (n : N) :
    ContDiffWithinAt ℝ ∞ (u.normalCoordinateMap g n)
      (range ((𝓡 (d - 1)).prod (𝓡∂ 1))) (normalCoordinateBoundary n n) := by
  change ContDiffWithinAt ℝ ∞ (fun y => g.map (u.chart
    ((extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (n, (0 : EuclideanHalfSpace 1))).symm y))) _ _
  have hu := (u.smooth _ (u.boundary_mem_source hR n)).contMDiffAt
    (u.chart.open_source.mem_nhds (u.boundary_mem_source hR n))
  have hh := g.map.contMDiff.contMDiffAt.comp (n, (0 : EuclideanHalfSpace 1)) hu
  have hc := (contMDiffWithinAt_iff.mp (hh.contMDiffWithinAt (s := univ))).2
  simpa only [preimage_univ, univ_inter, extChartAt_self_eq, PartialEquiv.refl_coe,
    Function.id_comp, Function.comp_def, modelWithCornersSelf_coe, id_eq, normalCoordinateMap,
    normalCoordinateBoundary] using hc

theorem normalCoordinateMap_hasFDerivWithinAt
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (n : N) :
    HasFDerivWithinAt (u.normalCoordinateMap g n)
      (u.referenceDifferentialEquiv hR g n).toContinuousLinearMap
      (range ((𝓡 (d - 1)).prod (𝓡∂ 1))) (normalCoordinateBoundary n n) := by
  have hd := (g.map.contMDiff.mdifferentiableAt (by simp)).comp
    (n, (0 : EuclideanHalfSpace 1)) (u.mdifferentiableAt_boundary hR n)
  have hh := hd.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
  rw [← hd.mfderiv_abuse] at hh
  have he : (u.referenceDifferentialEquiv hR g n).toContinuousLinearMap =
      mfderiv ((𝓡 (d - 1)).prod (𝓡∂ 1)) (𝓡 d)
        (fun p => g.map (u.chart p)) (n, (0 : EuclideanHalfSpace 1)) := by
    apply ContinuousLinearMap.ext
    intro v
    exact u.referenceDifferentialEquiv_apply hR g n v
  rw [he]
  change HasFDerivWithinAt (fun y => g.map (u.chart
    ((extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (n, (0 : EuclideanHalfSpace 1))).symm y))) _ _ _
  simpa only [writtenInExtChartAt, extChartAt_self_eq, modelWithCornersSelf_coe,
    PartialEquiv.refl_coe, Function.id_comp, Function.comp_def, id_eq,
    normalCoordinateBoundary] using hh

theorem normalCoordinateMap_contDiffWithinAt_halfSpace
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (n : N) :
    ContDiffWithinAt ℝ ∞ (u.normalCoordinateMap g n)
      {y | 0 ≤ depthCovector d (y - normalCoordinateBoundary n n)}
      (normalCoordinateBoundary n n) := by
  rw [← normalCoordinate_range]
  exact u.normalCoordinateMap_contDiffWithinAt hR g n

theorem normalCoordinateMap_hasFDerivWithinAt_halfSpace
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (n : N) :
    HasFDerivWithinAt (u.normalCoordinateMap g n)
      (u.referenceDifferentialEquiv hR g n).toContinuousLinearMap
      {y | 0 ≤ depthCovector d (y - normalCoordinateBoundary n n)}
      (normalCoordinateBoundary n n) := by
  rw [← normalCoordinate_range]
  exact u.normalCoordinateMap_hasFDerivWithinAt hR g n

omit [NeZero d] in
theorem normalCoordinateBoundary_continuousAt {n x : N}
    (hx : x ∈ (extChartAt (𝓡 (d - 1)) n).source) :
    ContinuousAt (normalCoordinateBoundary (d := d) n) x := by
  have hs : (x, (0 : EuclideanHalfSpace 1)) ∈
      (extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (n, (0 : EuclideanHalfSpace 1))).source := by
    rw [extChartAt_prod]
    exact ⟨hx, mem_extChartAt_source _⟩
  have hc : ContinuousAt (fun y : N => (y, (0 : EuclideanHalfSpace 1))) x :=
    continuousAt_id.prodMk continuousAt_const
  have hh := (continuousAt_extChartAt' hs).comp
    (f := fun y : N => (y, (0 : EuclideanHalfSpace 1))) (x := x) hc
  exact hh

theorem normalCoordinateMap_boundary
    (u : f.InnerNormalCollar normal R) (g : ImmersedRegion d M N)
    (hb : f.boundary = g.boundary) {n x : N}
    (hx : x ∈ (extChartAt (𝓡 (d - 1)) n).source) :
    u.normalCoordinateMap g n (normalCoordinateBoundary n x) = g.boundaryMap x := by
  have hs : (x, (0 : EuclideanHalfSpace 1)) ∈
      (extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (n, (0 : EuclideanHalfSpace 1))).source := by
    rw [extChartAt_prod]
    exact ⟨hx, mem_extChartAt_source _⟩
  unfold normalCoordinateMap normalCoordinateBoundary
  rw [PartialEquiv.left_inv _ hs, u.boundary_eq]
  change g.map (f.boundary.inclusion x) = g.map (g.boundary.inclusion x)
  rw [hb]

/-- Coordinates where both inverse chart and the original reference collar
are genuine inverses. This is a neighborhood relative to the half-space. -/
def normalCoordinateSource (u : f.InnerNormalCollar normal R) (n : N) :
    Set (Ambient (d - 1) × Ambient 1) :=
  (extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (n, (0 : EuclideanHalfSpace 1))).target ∩
    (extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (n, (0 : EuclideanHalfSpace 1))).symm ⁻¹'
      u.chart.source

theorem normalCoordinateSource_mem_nhdsWithin
    (u : f.InnerNormalCollar normal R) (hR : 0 < R) (n : N) :
    u.normalCoordinateSource n ∈
      𝓝[range ((𝓡 (d - 1)).prod (𝓡∂ 1))] (normalCoordinateBoundary n n) := by
  apply inter_mem (extChartAt_target_mem_nhdsWithin _)
  apply mem_nhdsWithin_of_mem_nhds
  apply (continuousAt_extChartAt_symm (n, (0 : EuclideanHalfSpace 1))).preimage_mem_nhds
  rw [(extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (n, (0 : EuclideanHalfSpace 1))).left_inv
    (mem_extChartAt_source _)]
  exact u.chart.open_source.mem_nhds (u.boundary_mem_source hR n)

theorem normalCoordinateSource_mem_nhdsWithin_halfSpace
    (u : f.InnerNormalCollar normal R) (hR : 0 < R) (n : N) :
    u.normalCoordinateSource n ∈
      𝓝[{y | 0 ≤ depthCovector d (y - normalCoordinateBoundary n n)}]
        (normalCoordinateBoundary n n) := by
  rw [← normalCoordinate_range]
  exact u.normalCoordinateSource_mem_nhdsWithin hR n

theorem normalCoordinateBoundary_mem_source
    (u : f.InnerNormalCollar normal R) (hR : 0 < R) {n x : N}
    (hx : x ∈ (extChartAt (𝓡 (d - 1)) n).source) :
    normalCoordinateBoundary n x ∈ u.normalCoordinateSource n := by
  have hs : (x, (0 : EuclideanHalfSpace 1)) ∈
      (extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (n, (0 : EuclideanHalfSpace 1))).source := by
    rw [extChartAt_prod]
    exact ⟨hx, mem_extChartAt_source _⟩
  refine ⟨(extChartAt _ (n, (0 : EuclideanHalfSpace 1))).map_source hs, ?_⟩
  change _ ∈ u.chart.source
  unfold normalCoordinateBoundary
  rw [(extChartAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (n, (0 : EuclideanHalfSpace 1))).left_inv hs]
  exact u.boundary_mem_source hR x

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateBoundary_depth,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinate_range,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_contDiffWithinAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_hasFDerivWithinAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_contDiffWithinAt_halfSpace,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_hasFDerivWithinAt_halfSpace,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateBoundary_continuousAt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateMap_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateSource_mem_nhdsWithin,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateSource_mem_nhdsWithin_halfSpace,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCoordinateBoundary_mem_source] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
