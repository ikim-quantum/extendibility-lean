import ExtendibilityPaper.Geometry.TameGrowthSourceCausalBounds
import ExtendibilityPaper.Geometry.TameGrowthChartExtension

/-!
# Causal cones on a single source sheet

The circuit cannot leave a region that contains its output and every gate
support. In particular its vertical extent does not accumulate with depth.
The proved intrinsic horizontal bound then puts a short cone inside one
actual normal chart, where physical evaluation is injective.
-/

noncomputable section
set_option maxHeartbeats 800000
open Set Metric
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.Geometry

namespace Circuit

theorem cone_subset_of_support_subset {X : Type*} (C : Circuit X) {S V : Set X}
    (hS : S ⊆ V) (hC : ∀ L ∈ C, ∀ i, (L.gate i).support ⊆ V) :
    C.cone S ⊆ V := by
  induction C with
  | nil => exact hS
  | cons L C ih =>
    intro x hx
    rcases hx with hx | ⟨i,hi,_⟩
    · exact ih (fun K hK => hC K (by simp [hK])) hx
    · exact hC L (by simp) i hi

end Circuit

namespace ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ} {center : N}

/-- A short intrinsic source cylinder is physically injective because it
lies inside the constructed normal chart on this particular source sheet. -/
theorem LocalBoundaryGraph.sourceOffsetMap_injOn_cylinder
    (g : f.LocalBoundaryGraph normal center (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) :
    Set.InjOn (f.sourceOffsetMap normal)
      ({x | f.boundaryEDist center x < ENNReal.ofReal (R/32)} ×ˢ Icc (-R/32) (R/32)) := by
  intro p hp q hq heq
  obtain ⟨v,hv,hvp⟩ := g.mem_image_of_boundaryEDist_lt
    (by positivity : 0 < R/32) (by linarith : R/32 < R/8) hp.1
  obtain ⟨w,hw,hwq⟩ := g.mem_image_of_boundaryEDist_lt
    (by positivity : 0 < R/32) (by linarith : R/32 < R/8) hq.1
  have hp' : g.sourcePlacement (v,p.2) = p := Prod.ext hvp rfl
  have hq' : g.sourcePlacement (w,q.2) = q := Prod.ext hwq rfl
  have heqp : g.offsetCoordinateHomeomorph hc hR (v,p.2) = f.sourceOffsetMap normal p := by
    rw [g.offsetCoordinateHomeomorph_eq hc hR (z := (v,p.2))
      ⟨Metric.ball_subset_closedBall hv,hp.2⟩]
    rw [← g.sourceOffsetMap_placement, hp']
  have heqq : g.offsetCoordinateHomeomorph hc hR (w,q.2) = f.sourceOffsetMap normal q := by
    rw [g.offsetCoordinateHomeomorph_eq hc hR (z := (w,q.2))
      ⟨Metric.ball_subset_closedBall hw,hq.2⟩]
    rw [← g.sourceOffsetMap_placement, hq']
  have hcoord := (g.offsetCoordinateHomeomorph hc hR).injective (heqp.trans (heq.trans heqq.symm))
  exact hp'.symm.trans ((congrArg g.sourcePlacement hcoord).trans hq')

/-- The horizontal causal bound and fixed vertical support strip place the
whole cone in an actual injective source cylinder. -/
theorem LocalBoundaryGraph.source_circuit_cone_injective
    (g : f.LocalBoundaryGraph normal center (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (C : Circuit (N × ℝ)) {S : Set (N × ℝ)} {Δ b : ℝ}
    (hΔ : 0 ≤ Δ) (hb : 0 ≤ b)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound Δ)
    (hS : ∀ p ∈ S, f.boundaryEDist center p.1 ≤ ENNReal.ofReal b)
    (hmargin : b + (C.length : ℝ)*Δ < R/32)
    (hSheight : S ⊆ Set.univ ×ˢ Icc (-R/32) (R/32))
    (hgateHeight : ∀ L ∈ C, ∀ i,
      (L.gate i).support ⊆ Set.univ ×ˢ Icc (-R/32) (R/32)) :
    Set.InjOn (f.sourceOffsetMap normal) (C.cone S) := by
  have hhorizontal := source_cone_boundaryEDist_lt hR C hΔ
    (by positivity : 0 ≤ R/32) (by linarith : R/32 ≤ R) hC hb hS hmargin
  have hvertical := C.cone_subset_of_support_subset hSheight hgateHeight
  apply (g.sourceOffsetMap_injOn_cylinder hc hR).mono
  intro p hp
  exact ⟨hhorizontal p hp,(hvertical hp).2⟩

end ImmersedRegion
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.Circuit.cone_subset_of_support_subset,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceOffsetMap_injOn_cylinder,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.source_circuit_cone_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
