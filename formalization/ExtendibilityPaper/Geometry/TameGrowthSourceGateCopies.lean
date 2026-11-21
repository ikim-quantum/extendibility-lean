import ExtendibilityPaper.Geometry.TameGrowthSourceGate
import ExtendibilityPaper.Geometry.TameGrowthBoundaryMetric

/-!
# Faithful physical copies and separated source gates

The physical image preserves the support, input and output of each
constructed source gate exactly. Intrinsic source separation, rather than
separation of ambient images, proves disjointness of different gates.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff ENNReal NNReal

namespace ExtendibilityPaper.Geometry

namespace Gate

/-- A local left inverse preserves all three sets defining the gate. -/
theorem image_preimage_image_eq {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : Gate Y) (e : X ≃ₜ Y) (place : X → Z) (physical : Z → Y)
    (hleft : ∀ x, e x ∈ g.support → physical (place x) = e x) :
    ((g.preimage e).image place).image physical = g := by
  have himage {S : Set Y} (hS : S ⊆ g.support) :
      physical '' (place '' (e ⁻¹' S)) = S := by
    rw [Set.image_image]
    calc
      _ = e '' (e ⁻¹' S) := Set.image_congr (fun x hx ↦ hleft x (hS hx))
      _ = S := e.image_preimage S
  have hs := himage (S:=g.support) subset_rfl
  have hi := himage g.input_subset
  have ho := himage g.output_subset
  have hex : ∀ a b : Gate Y, a.support = b.support → a.input = b.input →
      a.output = b.output → a = b := by
    intro a b hs hi ho
    cases a
    cases b
    cases hs
    cases hi
    cases ho
    rfl
  exact hex _ _ hs hi ho

end Gate

namespace ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- Evaluating the source gate in physical space recovers its original
microscopic gate, with exact support, input and output. -/
theorem LocalBoundaryGraph.sourceGraphGate_physical_image
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hsize : s + 2*micro ≤ R/32) (hdepth : depth + 2*micro ≤ R/32)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ x ∈ closedBall (f.projectedBoundary normal y y) s, |lower x| ≤ depth)
    (hupper : ∀ x ∈ closedBall (f.projectedBoundary normal y y) s, |upper x| ≤ depth) :
    (g.sourceGraphGate hc hR s lower upper micro).image (f.sourceOffsetMap normal) =
      TameGrowth.physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
        (closedBall (f.projectedBoundary normal y y) s) lower upper micro := by
  apply Gate.image_preimage_image_eq
  intro z hz
  exact g.sourceGate_physical_leftInverse hc hR hmicro hsize hdepth hlower hupper hz

variable [T3Space N]

/-- Intrinsic source cylinders centered at separated net points are
disjoint even when their physical ambient images overlap. -/
theorem source_supports_disjoint_of_separated
    (hR : 0 < R) {a : ℝ} (ha : 0 < a) (haR : 8*a ≤ R)
    {y z : N} {S T : Set (N × ℝ)}
    (hS : S ⊆ {x | f.boundaryEDist y x < ENNReal.ofReal (8*a)} ×ˢ Set.univ)
    (hT : T ⊆ {x | f.boundaryEDist z x < ENNReal.ofReal (8*a)} ×ˢ Set.univ)
    (hsep : letI := f.boundaryMetric R hR; 16*a ≤ dist y z) : Disjoint S T := by
  let : MetricSpace N := f.boundaryMetric R hR
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hy := (f.boundaryMetric_dist_lt_iff R hR (by positivity) haR y p.1).mpr (hS hp).1
  have hz := (f.boundaryMetric_dist_lt_iff R hR (by positivity) haR z p.1).mpr (hT hq).1
  have ht := dist_triangle y p.1 z
  rw [dist_comm p.1 z] at ht
  linarith

end ImmersedRegion
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceGraphGate_physical_image,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.source_supports_disjoint_of_separated] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
