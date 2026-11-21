import ExtendibilityPaper.Geometry.TameGrowthSourcePartition
import ExtendibilityPaper.Geometry.TameGrowthSourceGateMargins
import ExtendibilityPaper.Geometry.TameGrowthLocalSchedule
import ExtendibilityPaper.Geometry.TameGrowthBudgets
import ExtendibilityPaper.Geometry.TameGrowthLayerAssembly
import ExtendibilityPaper.Geometry.TameGrowthGrowthCoverage
import ExtendibilityPaper.Geometry.TameGrowthSourceGateCopies
import ExtendibilityPaper.Geometry.TameGrowthShiftedSchedule
import ExtendibilityPaper.Geometry.TameGrowthShiftedCoverage

/-!
# A concrete small-growth circuit on the source collar

The source partition supplies actual coordinate disks and normalized color
weights. Their scheduled physical gates are faithfully copied into their
source patches. The microscopic margins give the input/output conditions,
and the positive color weights cover every new point. Color separation then
assembles these gates into a dimension-controlled circuit.
-/

noncomputable section

open Set Finset
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

open TameGrowth

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
variable {I : Type*} [Fintype I] {m : ℕ}

/-- The actual physical gate for one coordinate disk at its assigned
color step, placed in that disk's own source sheet. -/
def coordinateSourceGate (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (a growth micro : ℝ) (i : I) : Gate (N × ℝ) :=
  let q := coordinateTentFamily center graph (2*a)
  (graph i).sourceGraphGate hc hR (2*a)
    (lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val ∘ (graph i).map)
    (upperSurface m growth micro (normalizedLayerWeight q color) (color i).val ∘ (graph i).map) micro

/-- A gate at an arbitrary signed height, rebuilt in the original normal
chart. This definition retains the physical graph gate used in every pass. -/
def shiftedCoordinateSourceGate (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (a growth micro start : ℝ) (i : I) : Gate (N × ℝ) :=
  let q := coordinateTentFamily center graph (2*a)
  (graph i).sourceGraphGate hc hR (2*a)
    ((fun x ↦ start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x) ∘
      (graph i).map)
    ((fun x ↦ start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x) ∘
      (graph i).map) micro

/-- The individual scheduled source gates satisfy the needed local
transformation checks and retain their actual support and physical map. -/
theorem coordinateSourceGate_properties
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) {a growth micro : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 < micro)
    (hsmall : 2*a < R/8) (hmicroa : micro < a)
    (hsize : 2*a + 2*micro ≤ R/32)
    (hslope : (growth + 4*m*micro) * (8*(m:ℝ)/a) ≤ 1/48)
    (hdepth : growth + 4*m*micro + 4*micro ≤ R/32)
    (htotal : ∀ x, a ≤ weightTotal (coordinateTentFamily center graph (2*a)) x)
    (hoverlap : ∀ x, (activeWeights (coordinateTentFamily center graph (2*a)) x).card ≤ m) :
    let q := coordinateTentFamily center graph (2*a)
    let Y := fun k ↦ subgraph (height m growth micro (normalizedLayerWeight q color) k)
    ∀ i,
      (coordinateSourceGate hc hR center graph color a growth micro i).input ⊆ Y (color i).val ∧
      (Y ((color i).val + 1) ∩ (coordinateSourceGate hc hR center graph color a growth micro i).support ⊆
        (coordinateSourceGate hc hR center graph color a growth micro i).output) ∧
      ((coordinateSourceGate hc hR center graph color a growth micro i).support ⊆
        {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*a)} ×ˢ Set.univ) ∧
      Set.InjOn (f.sourceOffsetMap normal)
        (coordinateSourceGate hc hR center graph color a growth micro i).support := by
  dsimp only
  let q := coordinateTentFamily center graph (2*a)
  have hq : ∀ i x, 0 ≤ q i x := coordinateFamily_nonneg center graph hsmall
  have hLip : letI : EMetricSpace N := f.boundaryEMetricSpace; ∀ i, LipschitzWith 1 (q i) := by
    intro i
    exact (graph i).coordinateTent_lipschitzWith hsmall
  intro i
  let lower := lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val
  let upper := upperSurface m growth micro (normalizedLayerWeight q color) (color i).val
  have hlocal := (graph i).normalized_surfaces_lipschitzOnWith_of_budget q ha hq htotal hLip hoverlap color
    hgrowth hmicro.le (color i).val (K := 1/48) (by exact_mod_cast hslope)
  have hsub : Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (R/32) ⊆
      Metric.ball (f.projectedBoundary normal (center i) (center i)) (R/8) := by
    intro v hv
    exact (Metric.mem_closedBall.mp hv).trans_lt (by linarith : R/32 < R/8)
  have hlower : LipschitzOnWith (1/48 : ℝ≥0) (lower ∘ (graph i).map)
      (Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (R/32)) := hlocal.1.mono hsub
  have hupper : LipschitzOnWith (1/48 : ℝ≥0) (upper ∘ (graph i).map)
      (Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (R/32)) := hlocal.2.mono hsub
  have hheights (v : normalHyperplane (normal.map (center i))) :
      |lower ((graph i).map v)| ≤ growth + 4*m*micro + 2*micro ∧
      |upper ((graph i).map v)| ≤ growth + 4*m*micro + 2*micro :=
    normalized_surfaces_abs_le q hq color (color i).isLt.le hgrowth hmicro.le
      ((graph i).map v) (ha.trans_le (htotal _))
  have hlowerheight : ∀ v ∈ Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (2*a),
      |lower ((graph i).map v)| ≤ R/32 - 2*micro := by
    intro v _
    linarith [(hheights v).1]
  have hupperheight : ∀ v ∈ Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (2*a),
      |upper ((graph i).map v)| ≤ R/32 - 2*micro := by
    intro v _
    linarith [(hheights v).2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (graph i).sourceGraphGate_input_subset_buffered_subgraph hc hR lower upper hlower hmicro hsize hlowerheight
    simpa only [coordinateSourceGate, lower, lowerSurface, sub_add_cancel] using h
  · have h := (graph i).sourceGraphGate_buffered_subgraph_inter_support_subset_output
      hc hR lower upper hupper hmicro hsize hupperheight
    simpa only [coordinateSourceGate, upper, upperSurface, add_sub_cancel_right] using h
  · exact (graph i).sourceGraphGate_support_subset_eight hc hR ha hmicro.le hmicroa (by linarith)
      (fun v _ ↦ (hheights v).1) (fun v _ ↦ (hheights v).2)
  · exact (graph i).sourceGraphGate_physical_injOn hc hR hmicro.le hsize (by linarith)
      (fun v _ ↦ (hheights v).1) (fun v _ ↦ (hheights v).2)

/-- Assemble an actual coordinate partition into its source-collar circuit.
The surviving gate properties record physical injectivity and the source
neighborhood used for the coloring. -/
theorem exists_source_coordinate_circuit
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) {a growth micro : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 < micro)
    (hsmall : 2*a < R/8) (hmicroa : micro < a)
    (hsize : 2*a + 2*micro ≤ R/32)
    (hslope : (growth + 4*m*micro) * (8*(m:ℝ)/a) ≤ 1/48)
    (hdepth : growth + 4*m*micro + 4*micro ≤ R/32) (haR : 8*a ≤ R)
    (htotal : ∀ x, a ≤ weightTotal (coordinateTentFamily center graph (2*a)) x)
    (hoverlap : ∀ x, (activeWeights (coordinateTentFamily center graph (2*a)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j)) :
    ∃ C : Circuit (N × ℝ), C.length = m ∧
      C.Transforms {p | p.2 ≤ 0} {p | p.2 ≤ growth} ∧
      ∀ L ∈ C, ∀ j : Fin L.count,
        Set.InjOn (f.sourceOffsetMap normal) (L.gate j).support ∧
        ∃ y : N, (L.gate j).support ⊆
          {x | f.boundaryEDist y x < ENNReal.ofReal (8*a)} ×ˢ Set.univ := by
  let q := coordinateTentFamily center graph (2*a)
  let Y := fun k ↦ subgraph (height m growth micro (normalizedLayerWeight q color) k)
  let gate := coordinateSourceGate hc hR center graph color a growth micro
  have hprops := coordinateSourceGate_properties hc hR center graph color ha hgrowth hmicro hsmall hmicroa
    hsize hslope hdepth htotal hoverlap
  have hdisjoint : ∀ i j, i ≠ j → color i = color j → Disjoint (gate i).support (gate j).support := by
    intro i j hij hcolor
    exact source_supports_disjoint_of_separated hR ha haR
      (hprops i).2.2.1 (hprops j).2.2.1 (hsep i j hij hcolor)
  let C := GateFamily.coloredCircuit gate color hdisjoint
  have hrun : C.Transforms (Y 0) (Y m) := by
    apply GateFamily.coloredCircuit_transforms gate color hdisjoint Y
    · intro k i hi
      subst k
      exact (hprops i).1
    · intro k i hi
      subst k
      exact (hprops i).2.1
    · intro k
      exact source_growth_difference_subset_ownColor_supports center graph hc hR
        (by positivity) hsmall color hgrowth hmicro.le k
  have hzero : Y 0 = {p : N × ℝ | p.2 ≤ 0} := by
    ext p
    simp [Y, subgraph]
  have hlast : Y m = {p : N × ℝ | p.2 ≤ growth} := by
    ext p
    change p.2 ≤ height m growth micro (normalizedLayerWeight q color) m p.1 ↔ p.2 ≤ growth
    rw [normalized_height_last q color growth micro p.1 (ha.trans_le (htotal p.1))]
  refine ⟨C, GateFamily.coloredCircuit_length gate color hdisjoint, ?_, ?_⟩
  · rwa [hzero, hlast] at hrun
  · intro L hL j
    apply GateFamily.coloredCircuit_gate_property gate color hdisjoint
      (P := fun G : Gate (N × ℝ) ↦ Set.InjOn (f.sourceOffsetMap normal) G.support ∧
        ∃ y : N, G.support ⊆ {x | f.boundaryEDist y x < ENNReal.ofReal (8*a)} ×ˢ Set.univ) _ hL j
    intro i
    exact ⟨(hprops i).2.2.2, center i, (hprops i).2.2.1⟩

/-- Signed-height versions of the input, output, support, and physical
injectivity checks for the actual coordinate gates. -/
theorem shiftedCoordinateSourceGate_properties
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 < micro)
    (hsmall : 2*a < R/8) (hmicroa : micro < a)
    (hsize : 2*a + 2*micro ≤ R/32)
    (hslope : (growth + 4*m*micro) * (8*(m:ℝ)/a) ≤ 1/48)
    (hdepth : |start| + growth + 4*m*micro + 4*micro ≤ R/32)
    (htotal : ∀ x, a ≤ weightTotal (coordinateTentFamily center graph (2*a)) x)
    (hoverlap : ∀ x, (activeWeights (coordinateTentFamily center graph (2*a)) x).card ≤ m) :
    let q := coordinateTentFamily center graph (2*a)
    let Y := fun k ↦ subgraph (fun x ↦ start + height m growth micro (normalizedLayerWeight q color) k x)
    ∀ i,
      (shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).input ⊆ Y (color i).val ∧
      (Y ((color i).val + 1) ∩ (shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).support ⊆
        (shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).output) ∧
      ((shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).support ⊆
        {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*a)} ×ˢ Set.univ) ∧
      Set.InjOn (f.sourceOffsetMap normal)
        (shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).support := by
  dsimp only
  let q := coordinateTentFamily center graph (2*a)
  have hq : ∀ i x, 0 ≤ q i x := coordinateFamily_nonneg center graph hsmall
  have hLip : letI : EMetricSpace N := f.boundaryEMetricSpace; ∀ i, LipschitzWith 1 (q i) := by
    intro i
    exact (graph i).coordinateTent_lipschitzWith hsmall
  intro i
  let lower := fun x ↦ start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x
  let upper := fun x ↦ start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x
  obtain ⟨hl, hu, hheights⟩ := (graph i).normalized_shifted_surfaces_bounds q ha hq htotal hLip
    hoverlap color (color i).isLt.le hgrowth hmicro.le hslope hdepth
  have hsub : Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (R/32) ⊆
      Metric.ball (f.projectedBoundary normal (center i) (center i)) (R/8) := by
    intro v hv
    exact (Metric.mem_closedBall.mp hv).trans_lt (by linarith : R/32 < R/8)
  have hlower : LipschitzOnWith (1/48 : ℝ≥0) (lower ∘ (graph i).map)
      (Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (R/32)) := hl.mono hsub
  have hupper : LipschitzOnWith (1/48 : ℝ≥0) (upper ∘ (graph i).map)
      (Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (R/32)) := hu.mono hsub
  have hlowerheight : ∀ v ∈ Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (2*a),
      |lower ((graph i).map v)| ≤ R/32 - 2*micro := fun v _ ↦ (hheights _).1
  have hupperheight : ∀ v ∈ Metric.closedBall (f.projectedBoundary normal (center i) (center i)) (2*a),
      |upper ((graph i).map v)| ≤ R/32 - 2*micro := fun v _ ↦ (hheights _).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (graph i).sourceGraphGate_input_subset_buffered_subgraph hc hR lower upper hlower hmicro hsize hlowerheight
    simpa only [shiftedCoordinateSourceGate, lower, lowerSurface, add_assoc, sub_add_cancel] using h
  · have h := (graph i).sourceGraphGate_buffered_subgraph_inter_support_subset_output
      hc hR lower upper hupper hmicro hsize hupperheight
    simpa only [shiftedCoordinateSourceGate, upper, upperSurface, ← add_assoc, add_sub_cancel_right] using h
  · exact (graph i).sourceGraphGate_support_subset_eight hc hR ha hmicro.le hmicroa (by linarith)
      hlowerheight hupperheight
  · exact (graph i).sourceGraphGate_physical_injOn hc hR hmicro.le hsize (by linarith)
      hlowerheight hupperheight

/-- A complete signed-height pass. Each circuit gate is identified with its
actual coordinate gate, preserving any subsequently proved geometric recipe
or support property when passes are concatenated. -/
theorem exists_shifted_source_coordinate_circuit
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 < micro)
    (hsmall : 2*a < R/8) (hmicroa : micro < a)
    (hsize : 2*a + 2*micro ≤ R/32)
    (hslope : (growth + 4*m*micro) * (8*(m:ℝ)/a) ≤ 1/48)
    (hdepth : |start| + growth + 4*m*micro + 4*micro ≤ R/32) (haR : 8*a ≤ R)
    (htotal : ∀ x, a ≤ weightTotal (coordinateTentFamily center graph (2*a)) x)
    (hoverlap : ∀ x, (activeWeights (coordinateTentFamily center graph (2*a)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j)) :
    ∃ C : Circuit (N × ℝ), C.length = m ∧
      C.Transforms {p | p.2 ≤ start} {p | p.2 ≤ start + growth} ∧
      ∀ L ∈ C, ∀ j : Fin L.count, ∃ i,
        L.gate j = shiftedCoordinateSourceGate hc hR center graph color a growth micro start i ∧
        Set.InjOn (f.sourceOffsetMap normal) (L.gate j).support ∧
        (L.gate j).support ⊆ {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*a)} ×ˢ Set.univ := by
  let q := coordinateTentFamily center graph (2*a)
  let Y := fun k ↦ subgraph (fun x ↦ start + height m growth micro (normalizedLayerWeight q color) k x)
  let gate := shiftedCoordinateSourceGate hc hR center graph color a growth micro start
  have hprops := shiftedCoordinateSourceGate_properties hc hR center graph color ha hgrowth hmicro hsmall hmicroa
    hsize hslope hdepth htotal hoverlap
  have hdisjoint : ∀ i j, i ≠ j → color i = color j → Disjoint (gate i).support (gate j).support := by
    intro i j hij hcolor
    exact source_supports_disjoint_of_separated hR ha haR
      (hprops i).2.2.1 (hprops j).2.2.1 (hsep i j hij hcolor)
  let C := GateFamily.coloredCircuit gate color hdisjoint
  have hrun : C.Transforms (Y 0) (Y m) := by
    apply GateFamily.coloredCircuit_transforms gate color hdisjoint Y
    · intro k i hi
      subst k
      exact (hprops i).1
    · intro k i hi
      subst k
      exact (hprops i).2.1
    · intro k
      exact shifted_source_growth_difference_subset_ownColor_supports center graph hc hR
        (by positivity) hsmall color start hgrowth hmicro.le k
  have hzero : Y 0 = {p : N × ℝ | p.2 ≤ start} := by
    ext p
    simp [Y, subgraph]
  have hlast : Y m = {p : N × ℝ | p.2 ≤ start + growth} := by
    ext p
    change p.2 ≤ start + height m growth micro (normalizedLayerWeight q color) m p.1 ↔ p.2 ≤ start + growth
    rw [normalized_height_last q color growth micro p.1 (ha.trans_le (htotal p.1))]
  refine ⟨C, GateFamily.coloredCircuit_length gate color hdisjoint, ?_, ?_⟩
  · rwa [hzero, hlast] at hrun
  · intro L hL j
    apply GateFamily.coloredCircuit_gate_property gate color hdisjoint
      (P := fun G : Gate (N × ℝ) ↦ ∃ i, G = gate i ∧
        Set.InjOn (f.sourceOffsetMap normal) G.support ∧
        G.support ⊆ {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*a)} ×ˢ Set.univ) _ hL j
    intro i
    exact ⟨i, rfl, (hprops i).2.2.2, (hprops i).2.2.1⟩

/-- Curvature and compactness alone produce a genuine finite source-collar
growth circuit, for every positive microscopic radius below the explicit
dimension-dependent threshold. This is the small uniform growth step. -/
theorem CurvatureBound.exists_uniform_source_circuit
    [CompactSpace N]
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {micro : ℝ} (hmicro : 0 < micro)
    (hmicrobound : micro ≤ scheduleMicro (packingBound d 32) (sourceNetScale R)) :
    let m := packingBound d 32
    let a := sourceNetScale R
    ∃ C : Circuit (N × ℝ), C.length = m ∧
      C.Transforms {p | p.2 ≤ 0} {p | p.2 ≤ scheduleGrowth m a} ∧
      ∀ L ∈ C, ∀ j : Fin L.count,
        Set.InjOn (f.sourceOffsetMap normal) (L.gate j).support ∧
        ∃ y : N, (L.gate j).support ⊆
          {x | f.boundaryEDist y x < ENNReal.ofReal (8*a)} ×ˢ Set.univ := by
  dsimp only
  let m := packingBound d 32
  let a := sourceNetScale R
  have hm : 1 ≤ m := one_le_packingBound_thirtyTwo d
  obtain ⟨ha, hscale, _⟩ := sourceNetScale_budgets hR
  have herosion := erosion_le_of_micro_le_scheduleMicro hm ha hmicrobound
  obtain ⟨hgrowth, hmicroa, _, _, hslope, _, hdepth, hsize, _⟩ :=
    schedule_budgets hm ha hmicro.le herosion hscale
  let : MetricSpace N := f.boundaryMetric R hR
  obtain ⟨centers, graph, color, _, _, hsep, _, _, htotal, hoverlap, _, _, _, _, _, _⟩ :=
    hc.exists_source_coordinate_partition hR ha hscale
  exact exists_source_coordinate_circuit hc hR (fun i : centers ↦ (i : N)) graph color
    ha hgrowth.le hmicro (by linarith) hmicroa hsize hslope hdepth (by linarith)
    htotal hoverlap hsep

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.coordinateSourceGate_properties,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.exists_source_coordinate_circuit,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.shiftedCoordinateSourceGate_properties,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.exists_shifted_source_coordinate_circuit,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_uniform_source_circuit] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
