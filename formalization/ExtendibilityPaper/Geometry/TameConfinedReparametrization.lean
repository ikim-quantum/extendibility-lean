import ExtendibilityPaper.Geometry.TameConfinedDilation
import ExtendibilityPaper.Geometry.TamePointReparametrization
import ExtendibilityPaper.Geometry.TamePointMapExt

/-! Confined collar placement and actual dilation commute with smooth source
reparametrization. The same physical collar strips and ambient isotopy are used. -/
noncomputable section
open Set
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization
open TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M M' N N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']
variable {b' : SmoothBoundary d M' N'} {b : SmoothBoundary d M N}
variable (e : SmoothBoundaryReparametrization b' b) {R : ℝ} (p : Point b R)
    (K : Set N) (c : Ambient d) {A s : ℝ}

/-- Reparametrization changes only the label of each literal physical strip. -/
theorem confinedCollarPlacement (h : p.ConfinedCollarPlacement K c A s) :
    (e.point p).ConfinedCollarPlacement (e.boundary ⁻¹' K) c A s := by
  intro n t ht htR
  have hb : (e.point p).f.boundaryMap n=p.f.boundaryMap (e.boundary n) := by
    change p.f.map (e.source (b'.inclusion n))=p.f.map (p.f.boundary.inclusion (e.boundary n))
    rw [e.commute,p.boundary_eq]
  have hh := h (e.boundary n) t ht htR
  simpa only [hb,point_normal,mem_preimage] using hh

/-- Canonical point equality identifies the two actual constructions,
including their normals and collar witnesses. -/
theorem point_confinedDilationAt (hA : 0<A) (hs : 1≤s)
    (hplace : p.ConfinedCollarPlacement K c A s) (hK : IsClopen K) (u : ℝ) :
    e.point (p.confinedDilationAt K c hA hs hplace hK u)=
      (e.point p).confinedDilationAt (e.boundary ⁻¹' K) c hA hs
        (e.confinedCollarPlacement p K c hplace) (hK.preimage e.boundary.continuous) u := by
  apply Point.eq_of_map_eq
  intro x
  simp only [point_map,Point.confinedDilationAt_map]

end ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.confinedCollarPlacement,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.point_confinedDilationAt] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
