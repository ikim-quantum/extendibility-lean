import ExtendibilityPaper.Geometry.TameGrowthChartExtension
import ExtendibilityPaper.Geometry.TameGrowthSourceGateSupport

/-!
# Physical microscopic gates on the actual source collar

A gate in one ambient coordinate chart is pulled back and then placed in
the corresponding source graph. Distinct sheets of an immersed boundary
remain distinct. On the entire support the original normal-offset map is
a left inverse to this placement, so this is a faithful copy of the
physical gate, rather than an identification of overlapping ambient sheets.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff ENNReal NNReal

namespace ExtendibilityPaper.Geometry

namespace Gate

def preimage {X Y : Type*} (g : Gate Y) (f : X → Y) : Gate X where
  support := f ⁻¹' g.support
  input := f ⁻¹' g.input
  output := f ⁻¹' g.output
  input_subset := fun _ h ↦ g.input_subset h
  output_subset := fun _ h ↦ g.output_subset h

def image {X Y : Type*} (g : Gate X) (f : X → Y) : Gate Y where
  support := f '' g.support
  input := f '' g.input
  output := f '' g.output
  input_subset := Set.image_mono g.input_subset
  output_subset := Set.image_mono g.output_subset

end Gate

namespace ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- The actual physical map on the abstract outward-oriented source collar. -/
def sourceOffsetMap (f : ImmersedRegion d M N) (normal : f.UnitNormal) (p : N × ℝ) : Ambient d :=
  f.boundaryMap p.1 + p.2 • normal.map p.1

namespace LocalBoundaryGraph

/-- Place a chart-coordinate point in its own source boundary sheet. -/
def sourcePlacement (g : f.LocalBoundaryGraph normal y (R/8))
    (z : normalHyperplane (normal.map y) × ℝ) : N × ℝ := (g.map z.1,z.2)

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
@[simp]
theorem sourceOffsetMap_placement (g : f.LocalBoundaryGraph normal y (R/8))
    (z : normalHyperplane (normal.map y) × ℝ) :
    f.sourceOffsetMap normal (g.sourcePlacement z) = g.offsetMap z := rfl

/-- The physical gate copied into the selected source collar patch. -/
def sourceGraphGate (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (s : ℝ) (lower upper : normalHyperplane (normal.map y) → ℝ) (micro : ℝ) : Gate (N × ℝ) :=
  let e := g.offsetCoordinateHomeomorph hc hR
  ((TameGrowth.physicalGraphGate e (closedBall (f.projectedBoundary normal y y) s)
    lower upper micro).preimage e).image g.sourcePlacement

/-- Every point of the support remains in the box where the global chart
is literally the original physical offset formula. -/
theorem sourceGate_parameter_mem_box (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hsize : s + 2*micro ≤ R/32) (hdepth : depth + 2*micro ≤ R/32)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ x ∈ closedBall (f.projectedBoundary normal y y) s, |lower x| ≤ depth)
    (hupper : ∀ x ∈ closedBall (f.projectedBoundary normal y y) s, |upper x| ≤ depth)
    {z : normalHyperplane (normal.map y) × ℝ}
    (hz : g.offsetCoordinateHomeomorph hc hR z ∈
      (TameGrowth.physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
        (closedBall (f.projectedBoundary normal y y) s) lower upper micro).support) :
    z ∈ closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32) := by
  have h := TameGrowth.physicalGraphGate_support_preimage_subset _
    (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR) hmicro hlower hupper hz
  exact ⟨h.1.trans hsize, by linarith [h.2.1], by linarith [h.2.2]⟩

/-- On the complete gate support, physical evaluation exactly reverses
the selected source placement. -/
theorem sourceGate_physical_leftInverse (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hsize : s + 2*micro ≤ R/32) (hdepth : depth + 2*micro ≤ R/32)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ x ∈ closedBall (f.projectedBoundary normal y y) s, |lower x| ≤ depth)
    (hupper : ∀ x ∈ closedBall (f.projectedBoundary normal y y) s, |upper x| ≤ depth)
    {z : normalHyperplane (normal.map y) × ℝ}
    (hz : g.offsetCoordinateHomeomorph hc hR z ∈
      (TameGrowth.physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
        (closedBall (f.projectedBoundary normal y y) s) lower upper micro).support) :
    f.sourceOffsetMap normal (g.sourcePlacement z) = g.offsetCoordinateHomeomorph hc hR z := by
  rw [sourceOffsetMap_placement]
  exact (g.offsetCoordinateHomeomorph_eq hc hR
    (g.sourceGate_parameter_mem_box hc hR hmicro hsize hdepth hlower hupper hz)).symm

/-- The source gate is a faithful copy: the physical map is injective on
its entire support, regardless of ambient self-intersections elsewhere. -/
theorem sourceGraphGate_physical_injOn (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hsize : s + 2*micro ≤ R/32) (hdepth : depth + 2*micro ≤ R/32)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ x ∈ closedBall (f.projectedBoundary normal y y) s, |lower x| ≤ depth)
    (hupper : ∀ x ∈ closedBall (f.projectedBoundary normal y y) s, |upper x| ≤ depth) :
    Set.InjOn (f.sourceOffsetMap normal) (g.sourceGraphGate hc hR s lower upper micro).support := by
  rintro p ⟨v,hv,rfl⟩ q ⟨w,hw,rfl⟩ hpq
  rw [g.sourceGate_physical_leftInverse hc hR hmicro hsize hdepth hlower hupper hv,
    g.sourceGate_physical_leftInverse hc hR hmicro hsize hdepth hlower hupper hw] at hpq
  exact congrArg g.sourcePlacement ((g.offsetCoordinateHomeomorph hc hR).injective hpq)

variable [T3Space N]

/-- Source supports fit inside the disjoint cylinders selected by the coloring. -/
theorem sourceGraphGate_support_subset_eight (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {a micro depth : ℝ} (ha : 0 < a) (hmicro : 0 ≤ micro) (hmicroa : micro < a)
    (hsmall : 2*a + 2*micro < R/8)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ x ∈ closedBall (f.projectedBoundary normal y y) (2*a), |lower x| ≤ depth)
    (hupper : ∀ x ∈ closedBall (f.projectedBoundary normal y y) (2*a), |upper x| ≤ depth) :
    (g.sourceGraphGate hc hR (2*a) lower upper micro).support ⊆
      {x | f.boundaryEDist y x < ENNReal.ofReal (8*a)} ×ˢ Set.univ :=
  g.physicalGate_source_support_image_subset_eight _
    (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR) ha hmicro hmicroa hsmall hlower hupper

end LocalBoundaryGraph
end ImmersedRegion
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceGraphGate,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceGate_physical_leftInverse,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceGraphGate_physical_injOn,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceGraphGate_support_subset_eight] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
