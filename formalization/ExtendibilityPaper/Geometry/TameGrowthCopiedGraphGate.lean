import ExtendibilityPaper.Geometry.TameGrowthChartMargins
import ExtendibilityPaper.Geometry.TameGrowthSourceGateCopies

/-!
# Physical graph gates copied into an arbitrary source patch

Only the actual coordinate chart, source patch map, and quantitative local
bounds appear here. Source injectivity is not assumed: a physical left
inverse on the complete support proves the needed faithfulness. The input,
output, band coverage, and support estimates apply to any such patch.
-/

noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry.TameGrowth

variable {X N Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Place a horizontal coordinate in its selected source patch, retaining
the vertical coordinate literally. -/
def graphPlacement (map : X → N) (p : X × ℝ) : N × ℝ := (map p.1,p.2)

/-- Pull a physical graph gate back through its actual chart and copy it
into the chosen source patch. -/
def copiedGraphGate (e : (X × ℝ) ≃ₜ Y) (base : X) (s : ℝ)
    (map : X → N) (lower upper : N → ℝ) (micro : ℝ) : Gate (N × ℝ) :=
  ((physicalGraphGate e (closedBall base s) (lower ∘ map) (upper ∘ map) micro).preimage e).image
    (graphPlacement map)

/-- Every copied support point retains a parameter witness inside the
explicitly enlarged horizontal and vertical rectangle. -/
theorem copiedGraphGate_support_parameter
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    (base : X) (map : X → N) (lower upper : N → ℝ)
    {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hlower : ∀ v ∈ closedBall base s, |lower (map v)| ≤ depth)
    (hupper : ∀ v ∈ closedBall base s, |upper (map v)| ≤ depth)
    {p : N × ℝ} (hp : p ∈ (copiedGraphGate e base s map lower upper micro).support) :
    ∃ z : X × ℝ,
      z ∈ closedBall base (s+2*micro) ×ˢ Icc (-depth-2*micro) (depth+2*micro) ∧
      graphPlacement map z = p := by
  obtain ⟨z,hz,rfl⟩ := hp
  exact ⟨z,physicalGraphGate_support_preimage_subset e hinverse hmicro hlower hupper hz,rfl⟩

/-- The complete copied support lies in the image of the horizontal
parameter disk times the enlarged vertical interval. -/
theorem copiedGraphGate_support_subset_rectangle
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    (base : X) (map : X → N) (lower upper : N → ℝ)
    {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hlower : ∀ v ∈ closedBall base s, |lower (map v)| ≤ depth)
    (hupper : ∀ v ∈ closedBall base s, |upper (map v)| ≤ depth) :
    (copiedGraphGate e base s map lower upper micro).support ⊆
      (map '' closedBall base (s+2*micro)) ×ˢ Icc (-depth-2*micro) (depth+2*micro) := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := copiedGraphGate_support_parameter e hinverse base map lower upper
    hmicro hlower hupper hp
  exact ⟨⟨z.1,hz.1,rfl⟩,hz.2⟩

/-- The copied input satisfies the actual source lower-height condition
with precisely two microscopic radii of vertical slack. -/
theorem copiedGraphGate_input_subset_buffered_subgraph
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    (base : X) (map : X → N) (lower upper : N → ℝ)
    {s micro radius depth : ℝ}
    (hslab : SlabInverseBound e (lower ∘ map) base radius depth)
    (hmicro : 0 < micro) (hsize : s+2*micro ≤ radius)
    (hheight : ∀ v ∈ closedBall base s, |lower (map v)| ≤ depth-2*micro) :
    (copiedGraphGate e base s map lower upper micro).input ⊆
      subgraph (fun x => lower x+2*micro) := by
  rintro p ⟨z,hz,rfl⟩
  exact physicalGraphGate_parameter_input_of_slab e hinverse (lower ∘ map) (upper ∘ map)
    hslab hmicro hsize hheight hz

/-- The copied physical upper neighborhood is disjoint from the actual
source upper subgraph lowered by two microscopic radii. -/
theorem copiedGraphGate_upper_neighborhood_disjoint
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    (base : X) (map : X → N) (upper : N → ℝ)
    {s micro radius depth : ℝ}
    (hslab : SlabInverseBound e (upper ∘ map) base radius depth)
    (hmicro : 0 < micro) (hsize : s+2*micro ≤ radius)
    (hheight : ∀ v ∈ closedBall base s, |upper (map v)| ≤ depth-2*micro) :
    Disjoint (subgraph (fun x => upper x-2*micro))
      (graphPlacement map '' (e ⁻¹' thickening micro
        (e '' graphSheet (closedBall base s) (upper ∘ map)))) := by
  apply Set.disjoint_left.mpr
  rintro p hp ⟨z,hz,rfl⟩
  apply Set.disjoint_left.mp
    (physical_buffered_subgraph_disjoint_of_slab e hinverse (upper ∘ map)
      hslab hmicro hsize hheight) _ hz
  exact ⟨z,hp,rfl⟩

/-- The buffered upper subgraph lies in the copied gate output wherever
it meets the support. Parameter witnesses suffice; source injectivity is
not needed for this local transformation condition. -/
theorem copiedGraphGate_buffered_subgraph_inter_support_subset_output
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    (base : X) (map : X → N) (lower upper : N → ℝ)
    {s micro radius depth : ℝ}
    (hslab : SlabInverseBound e (upper ∘ map) base radius depth)
    (hmicro : 0 < micro) (hsize : s+2*micro ≤ radius)
    (hheight : ∀ v ∈ closedBall base s, |upper (map v)| ≤ depth-2*micro) :
    subgraph (fun x => upper x-2*micro) ∩
        (copiedGraphGate e base s map lower upper micro).support ⊆
      (copiedGraphGate e base s map lower upper micro).output := by
  rintro p ⟨hp,z,hz,rfl⟩
  refine ⟨z,?_,rfl⟩
  exact physicalGraphGate_parameter_output_of_slab e hinverse (lower ∘ map) (upper ∘ map)
    hslab hmicro hsize hheight ⟨hp,hz⟩

/-- The whole physical graph-band summand belongs to the copied gate
support, without height, metric, or injectivity hypotheses. -/
theorem copiedGraphGate_band_coverage (e : (X × ℝ) ≃ₜ Y) (base : X) (s : ℝ)
    (map : X → N) (lower upper : N → ℝ) (micro : ℝ) :
    graphPlacement map '' graphBand (closedBall base s) (lower ∘ map) (upper ∘ map) ⊆
      (copiedGraphGate e base s map lower upper micro).support := by
  rintro p ⟨z,hz,rfl⟩
  exact ⟨z,Or.inl (Or.inl ⟨z,hz,rfl⟩),rfl⟩

/-- An actual physical left inverse on the support preserves all three
physical gate sets exactly after copying. -/
theorem copiedGraphGate_physical_image (e : (X × ℝ) ≃ₜ Y) (base : X) (s : ℝ)
    (map : X → N) (lower upper : N → ℝ) (micro : ℝ) (physical : N × ℝ → Y)
    (hleft : ∀ z, e z ∈ (physicalGraphGate e (closedBall base s)
      (lower ∘ map) (upper ∘ map) micro).support → physical (graphPlacement map z) = e z) :
    (copiedGraphGate e base s map lower upper micro).image physical =
      physicalGraphGate e (closedBall base s) (lower ∘ map) (upper ∘ map) micro :=
  Gate.image_preimage_image_eq _ e (graphPlacement map) physical hleft

/-- The same local physical left inverse proves faithfulness on the entire
copied support, even when the source patch map is not globally injective. -/
theorem copiedGraphGate_physical_injOn (e : (X × ℝ) ≃ₜ Y) (base : X) (s : ℝ)
    (map : X → N) (lower upper : N → ℝ) (micro : ℝ) (physical : N × ℝ → Y)
    (hleft : ∀ z, e z ∈ (physicalGraphGate e (closedBall base s)
      (lower ∘ map) (upper ∘ map) micro).support → physical (graphPlacement map z) = e z) :
    Set.InjOn physical (copiedGraphGate e base s map lower upper micro).support := by
  rintro p ⟨v,hv,rfl⟩ q ⟨w,hw,rfl⟩ hpq
  rw [hleft v hv,hleft w hw] at hpq
  exact congrArg (graphPlacement map) (e.injective hpq)

section SourceMetric

variable [PseudoMetricSpace N]

/-- A local two-Lipschitz source-radius bound converts the parameter
rectangle into the actual source cylinder. -/
theorem copiedGraphGate_support_subset_source_cylinder
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    (base : X) (map : X → N) (lower upper : N → ℝ) (center : N)
    {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    (hlower : ∀ v ∈ closedBall base s, |lower (map v)| ≤ depth)
    (hupper : ∀ v ∈ closedBall base s, |upper (map v)| ≤ depth)
    (hmap : ∀ v ∈ closedBall base (s+2*micro), dist (map v) center ≤ 2*dist v base) :
    (copiedGraphGate e base s map lower upper micro).support ⊆
      closedBall center (2*(s+2*micro)) ×ˢ Icc (-depth-2*micro) (depth+2*micro) := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := copiedGraphGate_support_parameter e hinverse base map lower upper
    hmicro hlower hupper hp
  refine ⟨?_,hz.2⟩
  exact (hmap z.1 hz.1).trans (mul_le_mul_of_nonneg_left hz.1 (by norm_num))

end SourceMetric

end ExtendibilityPaper.Geometry.TameGrowth

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameGrowth.copiedGraphGate_support_parameter,
      ``ExtendibilityPaper.Geometry.TameGrowth.copiedGraphGate_input_subset_buffered_subgraph,
      ``ExtendibilityPaper.Geometry.TameGrowth.copiedGraphGate_buffered_subgraph_inter_support_subset_output,
      ``ExtendibilityPaper.Geometry.TameGrowth.copiedGraphGate_band_coverage,
      ``ExtendibilityPaper.Geometry.TameGrowth.copiedGraphGate_physical_image,
      ``ExtendibilityPaper.Geometry.TameGrowth.copiedGraphGate_physical_injOn,
      ``ExtendibilityPaper.Geometry.TameGrowth.copiedGraphGate_support_subset_source_cylinder] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
