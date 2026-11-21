import ExtendibilityPaper.Geometry.TameParameterCanonical

/-! Physical map extensionality for actual tame points with the same specified
source boundary. The normal is determined by genuine inward collars. -/
noncomputable section
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

theorem eq_of_map_eq (p q : Point b R) (h : ∀x, p.f.map x=q.f.map x) : p=q := by
  apply eq_of_immersion_eq
  have hb : p.f.boundary=q.f.boundary := p.boundary_eq.trans q.boundary_eq.symm
  have hm : p.f.map=q.f.map := ContMDiffMap.ext h
  cases hf : p.f
  cases hg : q.f
  simp only [hf,hg] at hb hm
  cases hb
  cases hm
  rfl

end ExtendibilityPaper.Geometry.TameParameterSpace.Point
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.eq_of_map_eq
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
