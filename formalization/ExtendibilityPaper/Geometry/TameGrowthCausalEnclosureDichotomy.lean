import ExtendibilityPaper.Geometry.TameGrowthCausalEnclosureMacro

/-!
# Genuine support inactivity or round causal enclosures

Equality of a cone with its target does not certify an untouched readout:
a gate can act entirely inside the target. The inactive alternative here
states actual disjointness from every original gate support. The active
alternative uses an actual support intersection to derive both enclosures.
Only the retained depth, support-diameter, and vertical bounds are needed;
no scheduled-gate provenance is required.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.Geometry

namespace Circuit
variable {X : Type*}

/-- Every original support is disjoint from the target, or one actually
meets it. This is stronger than the cone-equality inactive alternative. -/
theorem disjoint_support_or_support_hit (C : Circuit X) (S : Set X) :
    (∀ L ∈ C, ∀ j, Disjoint (L.gate j).support S) ∨
      ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ S).Nonempty := by
  classical
  by_cases h : ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ S).Nonempty
  · exact Or.inr h
  · left
    intro L hL j
    apply Set.disjoint_left.mpr
    intro x hx hS
    exact h ⟨L,hL,j,x,hx,hS⟩

end Circuit

namespace ImmersedRegion
open TameGrowth
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- The actual bounds retained by the standard macro-circuit existence
theorem suffice: a query is untouched by every support, or both its genuine
input causal base and full cone lie in their constructed round branches. -/
theorem LocalBoundaryGraph.macro_round_enclosures_of_bounds
    {y : N} (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {m : ℕ} {r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor m) (13/2)*r ≤ R)
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound (16*macroNetScale r))
    (hbottom : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, -(5/2:ℝ)*r ≤ p.2)
    (htop : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, p.2 ≤ (7/2:ℝ)*r)
    {S initial : Set (N × ℝ)}
    (hS : ∀ p ∈ S, f.boundaryEDist y p.1 ≤ ENNReal.ofReal (8*r))
    (hdiam : ∀ p ∈ S, ∀ q ∈ S, |p.2-q.2| ≤ 4*r)
    (hSupper : ∀ p ∈ S, p.2 ≤ 3*r)
    (hinitial : initial ⊆ {p | p.2 ≤ -2*r}) :
    (∀ L ∈ C, ∀ j, Disjoint (L.gate j).support S) ∨
      (C.causalBase initial S ⊆ Set.range (g.inwardBallSection hc hR
        ((causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+1)*r)
        (causalRoundFactor (macroRoundHorizontalFactor m) (13/2)*r))) ∧
      C.cone S ⊆ Set.range (g.inwardBallSection hc hR
        ((causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+1)*r)
        ((causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+6)*r)) := by
  rcases C.disjoint_support_or_support_hit S with hdis | hactive
  · exact Or.inl hdis
  · exact Or.inr ⟨g.macro_causalBase_subset_roundBranch hc hR hr hscale C hlen hC
      hbottom hS hdiam hactive hinitial,
      g.macro_cone_subset_causalRoundBranch hc hR hr hscale C hlen hC
        hbottom htop hS hdiam hSupper hactive⟩

end ImmersedRegion
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.Circuit.disjoint_support_or_support_hit,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.macro_round_enclosures_of_bounds] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
