import ExtendibilityPaper.SectionEight.GluedAtlasParents

/-! The actual glued immersion and its boundary from Lemma 8.5. All charts
are constructed from the two tame parents, their actual matching boundary,
and the relation between the outward normals. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.ImmersedHalfSpaceAtlas
open scoped Manifold ContDiff

variable {d : ℕ} [NeZero d]
variable {M S M' S' N : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [T2Space M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M S} {g : ImmersedRegion d M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R r : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (hr : 0 < r) (hrR : r < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))
local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "F" => Glued.physicalMap l k f.map g.map agree

private theorem mark_closed {N₀ : Type*} [TopologicalSpace N₀] [CompactSpace N₀]
    (j₀ : N₀ ↪ S) (hj₀ : Continuous j₀) :
    IsClosedEmbedding (boundaryMark (f := f) j₀) :=
  (f.boundary.inclusion.contMDiff.continuous.comp hj₀).isClosedEmbedding (boundaryMark (f := f) j₀).injective

include u v hc hc' hj hj' hr hrR opposite in
/-- A concrete smooth physical atlas on the original topological quotient. -/
def immersedGluedAtlas : AtlasData F :=
  Glued.gluedAtlas l k (mark_closed j hj.continuous) (mark_closed j' hj'.continuous) agree
    (parentAtlas u hc (hr.trans hrR)) (parentAtlas v hc' (hr.trans hrR))
    (seam_physical_chart u v j j' hj hj' hr hrR agree opposite hc)

local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' hr hrR agree opposite

theorem immersedGlued_boundary :
    (A).boundarySet =
      (Glued.left l k '' (range f.boundary.inclusion \ range l)) ∪
      (Glued.right l k '' (range g.boundary.inclusion \ range k)) := by
  have h := Glued.gluedAtlas_boundarySet l k (mark_closed j hj.continuous) (mark_closed j' hj'.continuous)
    agree (parentAtlas u hc (hr.trans hrR)) (parentAtlas v hc' (hr.trans hrR))
    (seam_physical_chart u v j j' hj hj' hr hrR agree opposite hc)
  exact h.trans (by simp only [Glued.survivingBoundary, parentAtlas_boundarySet])

/-- The smooth immersed region on the actual quotient. Its boundary is the
intrinsic subtype computed by `immersedGlued_boundary`. -/
def gluedImmersedRegion :
    letI := (A).chartedSpace
    letI := (A).boundaryChartedSpace
    ImmersedRegion d (Glued l k) (A).Boundary := (A).immersedRegion

theorem gluedImmersedRegion_physical (x : Glued l k) :
    letI := (A).chartedSpace
    letI := (A).boundaryChartedSpace
    (gluedImmersedRegion u v hc hc' j j' hj hj' hr hrR agree opposite).map x = F x := rfl

end ExtendibilityPaper.SectionEight
