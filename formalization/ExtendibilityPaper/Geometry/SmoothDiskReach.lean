import ExtendibilityPaper.Geometry.SmoothDiskTamePatches
import ExtendibilityPaper.Geometry.SmoothDiskCoordinates
import ExtendibilityPaper.Geometry.NormalTubeCoordinates
import ExtendibilityPaper.Geometry.ThickeningFrontier
import ExtendibilityPaper.Geometry.NearestPointNeighborhoodScaling

/-!
# Reach of the whole raw embedded disk

Outside a closed region, every nearest point lies on its frontier. Thus
frontier reach implies reach of the filled region. For an embedded disk,
the actual injective normal strip supplies the needed frontier reach.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

section Region
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {x p : E} {R : ℝ}

/-- Every closest point from outside a closed set lies on its frontier. -/
theorem nearest_mem_frontier_of_notMem (hK : IsClosed K) (hx : x ∉ K)
    (hp : p ∈ K) (hd : dist x p = infDist x K) : p ∈ frontier K := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨hK.closure_eq.symm ▸ hp, ?_⟩
  apply closedBall_infDist_compl_subset_closure (s := Kᶜ) hx
  simpa only [compl_compl, mem_closedBall, dist_comm] using hd.le

/-- Reach of the actual frontier implies reach of the filled compact set. -/
theorem HasReach.of_frontier (hK : IsCompact K)
    (hreach : HasReach (frontier K) R) : HasReach K R := by
  intro x hx
  by_cases hxK : x ∈ K
  · refine ⟨x, ⟨hxK, by simp [infDist_zero_of_mem hxK]⟩, ?_⟩
    intro y hy
    exact (dist_eq_zero.mp (hy.2.trans (infDist_zero_of_mem hxK))).symm
  · have hxi : x ∉ interior K := fun h => hxK (interior_subset h)
    have he := infDist_frontier_eq_of_not_mem_interior hK hxi
    obtain ⟨q,hq,hxq⟩ := mem_thickening_iff.mp hx
    obtain ⟨p,hp,hpd⟩ := exists_frontier_nearest hK ⟨q,hq⟩ hxi
    have hxf : x ∈ thickening R (frontier K) := mem_thickening_iff.mpr
      ⟨p,hp,hpd.symm.trans_le (infDist_le_dist_of_mem hq) |>.trans_lt hxq⟩
    obtain ⟨y,hy,hu⟩ := hreach x hxf
    refine ⟨y, ⟨hK.isClosed.frontier_subset hy.1, hy.2.trans he⟩, ?_⟩
    intro z hz
    exact hu z ⟨nearest_mem_frontier_of_notMem hK.isClosed hxK hz.1 hz.2,
      hz.2.trans he.symm⟩

end Region

namespace ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [CompactSpace N]
variable (f : ImmersedRegion d M N) (normal : f.UnitNormal) {R : ℝ}

/-- The embedded full normal strip supplies actual nearest-point reach. -/
theorem boundary_hasReach_of_normalTube_injOn
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R)) :
    HasReach (range f.boundaryMap) R := by
  intro z hz
  let p := f.normalTubeCoordinates normal hTube ⟨z,hz⟩
  have ht : |p.val.2| < R := abs_lt.mpr p.property.2
  have hpz : WorkingCollar.normalTube f normal p.val = z :=
    f.normalTubeCoordinates_right normal hTube ⟨z,hz⟩
  refine ⟨f.boundaryMap p.val.1, ⟨⟨p.val.1,rfl⟩, ?_⟩, ?_⟩
  · rw [← hpz, f.normalTube_dist normal p.val.1 p.val.2,
      f.normalTube_infDist normal hTube p.val.1 p.val.2 ht]
  · rintro y ⟨⟨q,rfl⟩,hy⟩
    have hmin : NormalTube.IsNearest f.boundaryMap
        (WorkingCollar.normalTube f normal p.val) q := by
      intro u
      rw [hpz,hy]
      exact infDist_le_dist_of_mem ⟨u,rfl⟩
    exact congrArg f.boundaryMap (f.normalTube_nearest_unique normal hTube
      p.val.1 p.val.2 ht q hmin)

end ImmersedRegion

namespace SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) {R : ℝ}

theorem frontier_hasReach (htame : F.IsTameBoundary R) : HasReach (frontier F.image) R := by
  obtain ⟨_,normal,_,hTube⟩ := htame
  rw [← F.boundaryMap_range_eq_frontier]
  exact F.toImmersedRegion.boundary_hasReach_of_normalTube_injOn normal hTube

/-- Filling the boundary does not reduce its nearest-point reach. -/
theorem image_hasReach (htame : F.IsTameBoundary R) : HasReach F.image R :=
  (F.frontier_hasReach htame).of_frontier F.isCompact_image

/-- All positive closed outer neighborhoods below reach are homeomorphic
by the actual nearest-point scaling, fixing the entire original disk. -/
def neighborhoodHomeomorph (htame : F.IsTameBoundary R) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (haR : a < R) (hbR : b < R) :
    cthickening a F.image ≃ₜ cthickening b F.image :=
  NearestPoint.neighborhoodScalingHomeomorph F.isCompact_image
    (by exact ⟨F.map ⟨0, by simp⟩, ⟨⟨0, by simp⟩, rfl⟩⟩) R
    (F.image_hasReach htame) ha hb haR hbR

end SmoothDiskEmbedding

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.nearest_mem_frontier_of_notMem,
      ``ExtendibilityPaper.Geometry.HasReach.of_frontier,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundary_hasReach_of_normalTube_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.frontier_hasReach,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.image_hasReach,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.neighborhoodHomeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
