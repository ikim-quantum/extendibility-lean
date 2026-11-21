import ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization
import ExtendibilityPaper.Geometry.TameParameterCanonical
import ExtendibilityPaper.Geometry.InnerCollarDerivative
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! Intrinsic boundary coordinates of a source diffeomorphism. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionSeven.BoundaryCoordinates
open Geometry Geometry.TameParameterSpace

variable {d : ℕ} [NeZero d]
variable {M M' N N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
variable {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R R' : ℝ}

private theorem boundary_coordinate (q : Point b' R')
    (e : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞) :
    ∃ F : C^∞⟮𝓡 (d-1), N; 𝓡 (d-1), N'⟯, ∀ n, b'.inclusion (F n) = e (b.inclusion n) := by
  have hmem (n : N) : ∃ y, e (b.inclusion n) = q.f.boundary.inclusion y := by
    have h : b.inclusion n ∈ (𝓡∂ d).boundary M := b.range_eq ▸ mem_range_self n
    rw [← e.preimage_boundary (by simp)] at h
    change e (b.inclusion n) ∈ (𝓡∂ d).boundary M' at h
    rw [← q.f.boundary.range_eq] at h
    exact ⟨h.choose, h.choose_spec.symm⟩
  let F (n : N) := (q.collar.chart.symm (e (b.inclusion n))).1
  have hval (n : N) (y : N') (hy : e (b.inclusion n) = q.f.boundary.inclusion y) :
      F n = y := by simp only [F, hy, q.collar.symm_boundary q.positive]
  refine ⟨⟨F, fun n => ?_⟩, fun n => ?_⟩
  · obtain ⟨y, hy⟩ := hmem n
    have ht : e (b.inclusion n) ∈ q.collar.chart.target := by
      rw [hy, ← q.collar.boundary_eq]
      exact q.collar.chart.map_source (q.collar.boundary_mem_source q.positive y)
    exact ((q.collar.smooth_symm _ ht).contMDiffAt
      (q.collar.chart.open_target.mem_nhds ht) |>.comp n
        (e.contMDiff.contMDiffAt.comp n b.inclusion.contMDiff.contMDiffAt)).fst
  · obtain ⟨y, hy⟩ := hmem n
    change b'.inclusion (F n) = _
    rw [hval n y hy, ← q.boundary_eq, ← hy]

/-- On tame sources the maps on the separately parametrized boundaries
are determined smoothly by the source diffeomorphism alone. -/
def reparametrize (p : Point b R) (q : Point b' R')
    (e : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞) :
    SmoothBoundaryReparametrization b b' := by
  let F := (boundary_coordinate (b := b) q e).choose
  let G := (boundary_coordinate (b := b') p e.symm).choose
  have hF := (boundary_coordinate (b := b) q e).choose_spec
  have hG := (boundary_coordinate (b := b') p e.symm).choose_spec
  have left (n : N) : G (F n) = n := by
    apply b.embedding.injective
    change b.inclusion (G (F n)) = _
    rw [show b.inclusion (G (F n)) = _ from hG (F n), show b'.inclusion (F n) = _ from hF n,
      e.symm_apply_apply]
  have right (n : N') : F (G n) = n := by
    apply b'.embedding.injective
    change b'.inclusion (F (G n)) = _
    rw [show b'.inclusion (F (G n)) = _ from hF (G n), show b.inclusion (G n) = _ from hG n,
      e.apply_symm_apply]
  exact ⟨e, { toEquiv := ⟨F, G, left, right⟩
              contMDiff_toFun := F.contMDiff
              contMDiff_invFun := G.contMDiff }, fun n => (hF n).symm⟩

end ExtendibilityPaper.SectionSeven.BoundaryCoordinates
