import ExtendibilityPaper.Geometry.SelectedWitness
import ExtendibilityPaper.Geometry.TameParameterCollar

/-! # Physical enclosures of selected witness regions

Only moving boundary components receive exterior witness points. A margin
of the witness width at those boundary points keeps the entire selected
witness in the same closed physical ball as the original region.
-/
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- The physical distance along the actual exterior normal segment equals
its nonnegative outward depth. -/
theorem completedMap_outer_dist (p : Point b R) (a : ℝ)
    (z : N × Icc (-a) 0) :
    dist (p.completedMap a (outer b a z)) (p.f.map (b.inclusion z.1)) = -z.2.val := by
  rw [p.completedMap_outer,dist_eq_norm]
  have he : (p.f.map (b.inclusion z.1) - z.2.val • p.normal.map z.1) -
      p.f.map (b.inclusion z.1) = -(z.2.val • p.normal.map z.1) := by abel
  rw [he,norm_neg,norm_smul,Real.norm_eq_abs,p.normal.norm_one,mul_one,
    abs_of_nonpos z.2.property.2]

/-- A strict exterior witness cutoff and a closed boundary margin place
every added point strictly inside the enclosing ball. -/
theorem completedMap_outer_mem_ball (p : Point b R) (a : ℝ)
    (w : ℝ) (center : Ambient d) (L : ℝ) (z : N × Icc (-a) 0)
    (hboundary : p.f.map (b.inclusion z.1) ∈ closedBall center (L-w))
    (hdepth : -w < z.2.val) :
    p.completedMap a (outer b a z) ∈ ball center L := by
  apply mem_ball.mpr
  have htriangle := dist_triangle (p.completedMap a (outer b a z))
    (p.f.map (b.inclusion z.1)) center
  rw [p.completedMap_outer_dist] at htriangle
  have hb := mem_closedBall.mp hboundary
  linarith

/-- The original source and moving-boundary margin suffice for the full
selected witness enclosure. No margin is required at fixed boundary labels.
The conclusion remains valid at width zero, and does not need an additional
relation between the witness and bookkeeping widths. -/
theorem completedMap_selectedWitness_subset_closedBall (p : Point b R)
    (a : ℝ) (K : Set N) (w : ℝ) (center : Ambient d) (L : ℝ)
    (horiginal : range p.f.map ⊆ closedBall center L)
    (hmoving : ∀ n, n ∉ K → p.f.map (b.inclusion n) ∈ closedBall center (L-w)) :
    p.completedMap a '' selectedWitnessRegion b a K w ⊆ closedBall center L := by
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with ⟨m,rfl⟩ | ⟨z,hz,rfl⟩
  · rw [p.completedMap_original]
    exact horiginal ⟨m,rfl⟩
  · exact ball_subset_closedBall
      (p.completedMap_outer_mem_ball a w center L z (hmoving z.1 hz.1) hz.2)

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_outer_dist,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_outer_mem_ball,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_selectedWitness_subset_closedBall] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
