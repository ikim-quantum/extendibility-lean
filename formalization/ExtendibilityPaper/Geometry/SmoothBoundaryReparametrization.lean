import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Smooth source and boundary changes of parameters that preserve the
actual inclusion. This is geometric data only; neither tameness nor any
quantum property is assumed to be preserved as a field. -/

noncomputable section
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
variable {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']

/-- The direction is from the new source to the old source. -/
structure SmoothBoundaryReparametrization (b' : SmoothBoundary d M' N')
    (b : SmoothBoundary d M N) where
  source : Diffeomorph (𝓡∂ d) (𝓡∂ d) M' M ∞
  boundary : Diffeomorph (𝓡 (d-1)) (𝓡 (d-1)) N' N ∞
  commute : ∀ n, source (b'.inclusion n) = b.inclusion (boundary n)

namespace SmoothBoundaryReparametrization
variable {b' : SmoothBoundary d M' N'} {b : SmoothBoundary d M N}
variable (e : SmoothBoundaryReparametrization b' b)

/-- The inverse changes only parameters, preserving the same physical boundary. -/
def symm : SmoothBoundaryReparametrization b b' where
  source := e.source.symm
  boundary := e.boundary.symm
  commute n := by
    apply e.source.injective
    change e.source (e.source.symm (b.inclusion n)) =
      e.source (b'.inclusion (e.boundary.symm n))
    rw [e.source.apply_symm_apply,e.commute,e.boundary.apply_symm_apply]

@[simp] theorem source_symm (x : M) : e.symm.source x = e.source.symm x := rfl
@[simp] theorem boundary_symm (n : N) : e.symm.boundary n = e.boundary.symm n := rfl

theorem boundary_range : e.source '' Set.range b'.inclusion = Set.range b.inclusion := by
  ext x
  constructor
  · rintro ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨e.boundary n,(e.commute n).symm⟩
  · rintro ⟨n,rfl⟩
    refine ⟨b'.inclusion (e.boundary.symm n),⟨_,rfl⟩,?_⟩
    rw [e.commute,e.boundary.apply_symm_apply]

end SmoothBoundaryReparametrization
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.symm,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.source_symm,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.boundary_symm,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.boundary_range] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
