import ExtendibilityPaper.Geometry.WorkingCollarLocal

/-!
# Actual uniform graph coverage of short boundary chords

The physical image ball of a normal-offset graph covers every sufficiently
nearby boundary image. Global injectivity of the original normal tube forces
its offset height to be zero and identifies its source point with the given
boundary point. Thus short ambient chords lie in one source graph, without
assuming source closeness or collapsing different source occurrences.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

namespace LocalBoundaryGraph

/-- Every boundary point with a short physical chord to the graph center
has an actual source preimage in the smaller horizontal graph disk. -/
theorem exists_preimage_of_short_chord {x : N}
    (g : f.LocalBoundaryGraph normal x (R / 8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    {y : N} (hdist : dist (f.boundaryMap y) (f.boundaryMap x) < R / 512) :
    ∃ v ∈ ball (f.projectedBoundary normal x x) (R / 32), g.map v = y := by
  obtain ⟨p, hp, hpy⟩ := g.physical_ball_subset_offsetMap_image hc hR hdist
  change dist p (f.projectedBoundary normal x x, (0 : ℝ)) < R / 32 at hp
  rw [Prod.dist_eq, max_lt_iff] at hp
  have ht : |p.2| < R / 32 := by
    simpa only [Real.dist_eq, sub_zero] using hp.2
  have htR : |p.2| < R := ht.trans (by linarith)
  have heq : WorkingCollar.normalTube f normal (g.map p.1, p.2) =
      WorkingCollar.normalTube f normal (y, 0) := by
    simpa only [WorkingCollar.normalTube, offsetMap, zero_smul, add_zero] using hpy
  have hpq : (g.map p.1, p.2) = (y, (0 : ℝ)) :=
    hTube ⟨mem_univ _, abs_lt.mp htR⟩ ⟨mem_univ _, by constructor <;> linarith⟩ heq
  exact ⟨p.1, hp.1, congrArg Prod.fst hpq⟩

/-- The source preimage is exactly the projected boundary point, with a
uniform bound on its horizontal coordinate. -/
theorem projectedBoundary_mem_and_map_of_short_chord {x : N}
    (g : f.LocalBoundaryGraph normal x (R / 8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    {y : N} (hdist : dist (f.boundaryMap y) (f.boundaryMap x) < R / 512) :
    f.projectedBoundary normal x y ∈ ball (f.projectedBoundary normal x x) (R / 32) ∧
      g.map (f.projectedBoundary normal x y) = y := by
  obtain ⟨v, hv, hmap⟩ := g.exists_preimage_of_short_chord hc hR hTube hdist
  have hv' : v ∈ ball (f.projectedBoundary normal x x) (R / 8) :=
    ball_subset_ball (by linarith) hv
  have hproj : f.projectedBoundary normal x y = v := by
    rw [← hmap]
    exact g.projection v hv'
  simpa only [hproj] using And.intro hv hmap

/-- A physical boundary ball pulls back into the actual source graph disk. -/
theorem boundary_ball_preimage_subset_graph_image {x : N}
    (g : f.LocalBoundaryGraph normal x (R / 8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R)) :
    f.boundaryMap ⁻¹' ball (f.boundaryMap x) (R / 512) ⊆
      g.map '' ball (f.projectedBoundary normal x x) (R / 32) := by
  intro y hy
  exact g.exists_preimage_of_short_chord hc hR hTube hy

end LocalBoundaryGraph

/-- Compactness and curvature construct a family of actual source graphs
covering every short physical chord. The quantifiers directly supply the
chart-coverage premise of global normal-tube stability. -/
theorem CurvatureBound.exists_uniform_short_chord_graph_family
    [CompactSpace N] [T2Space N]
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R)) :
    ∃ g : ∀ x : N, f.LocalBoundaryGraph normal x (R / 8),
      ∀ x y : N, dist (f.boundaryMap x) (f.boundaryMap y) < R / 512 →
        ∃ (i : N) (v w : normalHyperplane (normal.map i)),
          v ∈ ball (f.projectedBoundary normal i i) (R / 32) ∧
          w ∈ ball (f.projectedBoundary normal i i) (R / 32) ∧
          (g i).map v = x ∧ (g i).map w = y := by
  classical
  let g : ∀ x : N, f.LocalBoundaryGraph normal x (R / 8) :=
    fun x => (hc.exists_uniform_boundaryGraph hR x).some
  refine ⟨g, ?_⟩
  intro x y hxy
  obtain ⟨w, hw, hwy⟩ := (g x).exists_preimage_of_short_chord hc hR hTube
    (by simpa only [dist_comm] using hxy)
  exact ⟨x, f.projectedBoundary normal x x, w, mem_ball_self (by positivity),
    hw, (g x).basepoint, hwy⟩

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.exists_preimage_of_short_chord,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.projectedBoundary_mem_and_map_of_short_chord,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.boundary_ball_preimage_subset_graph_image,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_uniform_short_chord_graph_family] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
