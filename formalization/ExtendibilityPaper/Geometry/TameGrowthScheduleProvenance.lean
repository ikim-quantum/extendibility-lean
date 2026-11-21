import ExtendibilityPaper.Geometry.TameGrowthStandardRecipe
import ExtendibilityPaper.Geometry.TameGrowthShiftedSchedule
import ExtendibilityPaper.Geometry.TameGrowthCoordinateLayer
import ExtendibilityPaper.Geometry.TameGrowthSourceGateCopies
import ExtendibilityPaper.Geometry.TameGrowthSourceCircuit
import ExtendibilityPaper.Geometry.TameGrowthPointRecipe
import ExtendibilityPaper.Geometry.TameGrowthHorizontalCoordinates
import ExtendibilityPaper.Geometry.MicroRecipeReparametrize

/-!
# Standard-recipe provenance of the scheduled coordinate gates

The separated coordinate tents give strict sheet separation inside each
disk and exact equality on its sphere. The quantitative schedule bounds
then construct an actual standard microscopic recipe for every source gate.
Its physical image is exactly that recipe, and the physical map remains
injective on the entire source support.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff ENNReal NNReal

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] {micro radius : ℝ}

/-- The recipe's reference center lies on its lower sheet and hence in its
actual microscopic support. -/
theorem StandardNearIdentityRecipe.referenceCenter_mem_support
    (p : StandardNearIdentityRecipe E F micro radius) : p.referenceCenter ∈ p.configuration.support := by
  apply p.configuration.input_subset_support
  rw [p.configuration_input]
  apply self_subset_thickening p.thickness_pos p.lowerSheet
  exact ⟨(p.equator, p.lens.lower p.equator), ⟨p.equator_norm.le, rfl⟩, rfl⟩

/-- The point recipe has its lower endpoint in the actual support. -/
theorem StandardPointNearIdentityRecipe.lowerEndpoint_mem_support [Subsingleton E]
    (p : StandardPointNearIdentityRecipe E F micro radius) : p.lowerEndpoint ∈ p.configuration.support := by
  apply p.configuration.input_subset_support
  rw [p.configuration_input]
  apply self_subset_thickening p.thickness_pos p.lowerSheet
  rw [p.lowerSheet_eq_singleton]
  exact mem_singleton _

/-- The canonical microscopic family in every positive ambient dimension.
Dimension one uses the point horizontal model, with its actual endpoint-gap
condition. Higher dimensions use the fixed Euclidean horizontal model. -/
def standardScheduledConfigurations (d : ℕ) (micro radius : ℝ) : Set (Configuration (Ambient d)) :=
  if d = 1 then standardPointNearIdentityConfigurations (Ambient 0) (Ambient d) micro radius
  else standardNearIdentityConfigurations (Ambient (d-1)) (Ambient d) micro radius

/-- The support bound is centered at a point of the actual configuration,
which allows the physical ball to be lifted back into the original chart. -/
theorem standardScheduledConfigurations_support_bounded {d : ℕ}
    {p : Configuration (Ambient d)} (hp : p ∈ standardScheduledConfigurations d micro radius) :
    ∃ c ∈ p.support, p.support ⊆ ball c radius := by
  by_cases hd : d = 1
  · simp only [standardScheduledConfigurations, ite_eq_left hd] at hp
    obtain ⟨q, rfl⟩ := hp
    exact ⟨q.lowerEndpoint, q.lowerEndpoint_mem_support, q.support_subset_ball⟩
  · simp only [standardScheduledConfigurations, ite_eq_right hd] at hp
    obtain ⟨q, rfl⟩ := hp
    exact ⟨q.referenceCenter, q.referenceCenter_mem_support, q.support_subset_ball⟩

end ExtendibilityPaper.Geometry.MicroRecipe

namespace ExtendibilityPaper.Geometry.ImmersedRegion

open TameGrowth MicroRecipe

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
variable {I : Type*} [Fintype I] {m : ℕ}

/-- Every shifted scheduled coordinate gate is a faithful source copy of
a standard physical recipe at radius `12a`. The equator is explicit. -/
theorem exists_shifted_coordinate_standardRecipe
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 < micro)
    (hmicros : micro ≤ 6*a) (hsize : 2*a + 2*micro ≤ R/32)
    (hslope : (growth + 4*m*micro) * (8*(m:ℝ)/a) ≤ 1/48)
    (hdepth : |start| + growth + 4*m*micro + 4*micro ≤ R/32)
    (htotal : ∀ x, a ≤ weightTotal (coordinateTentFamily center graph (2*a)) x)
    (hoverlap : ∀ x, (activeWeights (coordinateTentFamily center graph (2*a)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    (i : I) (equator : normalHyperplane (normal.map (center i))) (hequator : ‖equator‖ = 1) :
    let q := coordinateTentFamily center graph (2*a)
    let lower := fun x => start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x
    let upper := fun x => start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x
    let gate := (graph i).sourceGraphGate hc hR (2*a) (lower ∘ (graph i).map)
      (upper ∘ (graph i).map) micro
    ∃ recipe : StandardNearIdentityRecipe (normalHyperplane (normal.map (center i)))
        (Ambient d) micro (12*a),
      gate.image (f.sourceOffsetMap normal) = recipe.configuration.toGate ∧
      Set.InjOn (f.sourceOffsetMap normal) gate.support ∧
      gate.support ⊆ {x | f.boundaryEDist (center i) x ≤ ENNReal.ofReal (2*(2*a + 2*micro))} ×ˢ
        Icc (-R/32) (R/32) := by
  dsimp only
  let q := coordinateTentFamily center graph (2*a)
  let lower := fun x => start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x
  let upper := fun x => start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x
  have hsmall : 2*a < R/8 := by linarith
  have hsR : 2*a ≤ R/32 := by linarith
  have hq : ∀ j x, 0 ≤ q j x := coordinateFamily_nonneg center graph hsmall
  have hLip : letI : EMetricSpace N := f.boundaryEMetricSpace; ∀ j, LipschitzWith 1 (q j) := by
    intro j
    exact (graph j).coordinateTent_lipschitzWith hsmall
  have hb := (graph i).normalized_shifted_surfaces_bounds q ha hq htotal hLip hoverlap color
    (color i).isLt.le hgrowth hmicro.le hslope hdepth
  have hsub : closedBall (f.projectedBoundary normal (center i) (center i)) (R/32) ⊆
      ball (f.projectedBoundary normal (center i) (center i)) (R/8) := by
    intro v hv
    exact (mem_closedBall.mp hv).trans_lt (by linarith)
  have hlower : LipschitzOnWith (1/48 : ℝ≥0) (lower ∘ (graph i).map)
      (closedBall (f.projectedBoundary normal (center i) (center i)) (R/32)) := hb.1.mono hsub
  have hupper : LipschitzOnWith (1/48 : ℝ≥0) (upper ∘ (graph i).map)
      (closedBall (f.projectedBoundary normal (center i) (center i)) (R/32)) := hb.2.1.mono hsub
  have hlheight : ∀ v ∈ closedBall (f.projectedBoundary normal (center i) (center i)) (R/32),
      |lower ((graph i).map v)| ≤ R/32 := by
    intro v _
    have h := (hb.2.2 ((graph i).map v)).1
    dsimp only [lower] at *
    linarith
  have huheight : ∀ v ∈ closedBall (f.projectedBoundary normal (center i) (center i)) (R/32),
      |upper ((graph i).map v)| ≤ R/32 := by
    intro v _
    have h := (hb.2.2 ((graph i).map v)).2
    dsimp only [upper] at *
    linarith
  have hboundary : ∀ v, dist v (f.projectedBoundary normal (center i) (center i)) = 2*a →
      (lower ∘ (graph i).map) v = (upper ∘ (graph i).map) v := by
    intro v hv
    have h := coordinateFamily_schedule_eq_on_sphere center graph color hR ha hsmall hsep growth micro i hv
    exact congrArg (fun t => start + t) h.symm
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (color i).isLt)
  have hamp : 0 < growth + 4*m*micro := by positivity
  have hinterior : ∀ v, dist v (f.projectedBoundary normal (center i) (center i)) < 2*a →
      (lower ∘ (graph i).map) v < (upper ∘ (graph i).map) v := by
    intro v hv
    have h := coordinateFamily_schedule_strict_on_disk center graph color hR ha hsmall hsep hamp i hv
    change start + _ < start + _
    linarith
  have hs : 0 < 2*a := by positivity
  have hscale : micro ≤ 3*(2*a) := by linarith
  let recipe := (graph i).standardRecipe hc hR hs hsR hmicro hscale
    (lower ∘ (graph i).map) (upper ∘ (graph i).map) hlower hupper hlheight huheight
    hboundary hinterior equator hequator
  have hphysical := (graph i).sourceGraphGate_physical_image hc hR hmicro.le hsize
    (depth := R/32 - 2*micro) (by linarith)
    (lower := lower ∘ (graph i).map) (upper := upper ∘ (graph i).map)
    (fun v _ => (hb.2.2 ((graph i).map v)).1)
    (fun v _ => (hb.2.2 ((graph i).map v)).2)
  have hinj := (graph i).sourceGraphGate_physical_injOn hc hR hmicro.le hsize
    (depth := R/32 - 2*micro) (by linarith)
    (lower := lower ∘ (graph i).map) (upper := upper ∘ (graph i).map)
    (fun v _ => (hb.2.2 ((graph i).map v)).1)
    (fun v _ => (hb.2.2 ((graph i).map v)).2)
  have hsupport : ((graph i).sourceGraphGate hc hR (2*a) (lower ∘ (graph i).map)
      (upper ∘ (graph i).map) micro).support ⊆
      {x | f.boundaryEDist (center i) x ≤ ENNReal.ofReal (2*(2*a + 2*micro))} ×ˢ
        Icc (-R/32) (R/32) := by
    intro p hp
    have h := (graph i).physicalGate_source_support_image_subset
      ((graph i).offsetCoordinateHomeomorph hc hR)
      ((graph i).offsetCoordinateHomeomorph_symm_lipschitz hc hR)
      hs hmicro.le (by linarith : 2*a + 2*micro < R/8)
      (depth := R/32 - 2*micro)
      (lower := lower ∘ (graph i).map) (upper := upper ∘ (graph i).map)
      (fun v _ => (hb.2.2 ((graph i).map v)).1)
      (fun v _ => (hb.2.2 ((graph i).map v)).2) hp
    exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
  rw [show 12*a = 6*(2*a) by ring]
  refine ⟨recipe, ?_, hinj, hsupport⟩
  exact hphysical.trans ((graph i).standardRecipe_configuration_toGate hc hR hs hsR hmicro hscale
    (lower ∘ (graph i).map) (upper ∘ (graph i).map) hlower hupper hlheight huheight
    hboundary hinterior equator hequator).symm

/-- Circuit-facing version for the actual shifted source gate definition. -/
theorem shiftedCoordinateSourceGate_has_standardRecipe
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 < micro)
    (hmicros : micro ≤ 6*a) (hsize : 2*a + 2*micro ≤ R/32)
    (hslope : (growth + 4*m*micro) * (8*(m:ℝ)/a) ≤ 1/48)
    (hdepth : |start| + growth + 4*m*micro + 4*micro ≤ R/32)
    (htotal : ∀ x, a ≤ weightTotal (coordinateTentFamily center graph (2*a)) x)
    (hoverlap : ∀ x, (activeWeights (coordinateTentFamily center graph (2*a)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    (i : I) (equator : normalHyperplane (normal.map (center i))) (hequator : ‖equator‖ = 1) :
    ∃ recipe : StandardNearIdentityRecipe (normalHyperplane (normal.map (center i)))
        (Ambient d) micro (12*a),
      (shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).image
          (f.sourceOffsetMap normal) = recipe.configuration.toGate ∧
      Set.InjOn (f.sourceOffsetMap normal)
        (shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).support ∧
      (shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).support ⊆
        {x | f.boundaryEDist (center i) x ≤ ENNReal.ofReal (2*(2*a + 2*micro))} ×ˢ
          Icc (-R/32) (R/32) :=
  exists_shifted_coordinate_standardRecipe hc hR center graph color ha hgrowth hmicro hmicros hsize
    hslope hdepth htotal hoverlap hsep i equator hequator

/-- A point horizontal disk gives the corresponding actual scheduled point
recipe. Its endpoint gap is bounded by the compensated amplitude. -/
theorem exists_shifted_coordinate_pointRecipe
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 < micro)
    (hsize : 2*a + 2*micro ≤ R/32)
    (hslope : (growth + 4*m*micro) * (8*(m:ℝ)/a) ≤ 1/48)
    (hdepth : |start| + growth + 4*m*micro + 4*micro ≤ R/32)
    (htotal : ∀ x, a ≤ weightTotal (coordinateTentFamily center graph (2*a)) x)
    (hoverlap : ∀ x, (activeWeights (coordinateTentFamily center graph (2*a)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    (i : I) [Subsingleton (normalHyperplane (normal.map (center i)))]
    (hgapBudget : growth + 4*m*micro + micro ≤ 12*a) :
    let q := coordinateTentFamily center graph (2*a)
    let lower := fun x => start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x
    let upper := fun x => start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x
    let gate := (graph i).sourceGraphGate hc hR (2*a) (lower ∘ (graph i).map)
      (upper ∘ (graph i).map) micro
    ∃ recipe : StandardPointNearIdentityRecipe (normalHyperplane (normal.map (center i)))
        (Ambient d) micro (12*a),
      gate.image (f.sourceOffsetMap normal) = recipe.configuration.toGate ∧
      Set.InjOn (f.sourceOffsetMap normal) gate.support ∧
      gate.support ⊆ {x | f.boundaryEDist (center i) x ≤ ENNReal.ofReal (2*(2*a + 2*micro))} ×ˢ
        Icc (-R/32) (R/32) := by
  dsimp only
  let q := coordinateTentFamily center graph (2*a)
  let lower := fun x => start + lowerSurface m growth micro (normalizedLayerWeight q color) (color i).val x
  let upper := fun x => start + upperSurface m growth micro (normalizedLayerWeight q color) (color i).val x
  have hsmall : 2*a < R/8 := by linarith
  have hsR : 2*a ≤ R/32 := by linarith
  have hq : ∀ j x, 0 ≤ q j x := coordinateFamily_nonneg center graph hsmall
  have hLip : letI : EMetricSpace N := f.boundaryEMetricSpace; ∀ j, LipschitzWith 1 (q j) := by
    intro j
    exact (graph j).coordinateTent_lipschitzWith hsmall
  have hb := (graph i).normalized_shifted_surfaces_bounds q ha hq htotal hLip hoverlap color
    (color i).isLt.le hgrowth hmicro.le hslope hdepth
  have hsub : closedBall (f.projectedBoundary normal (center i) (center i)) (R/32) ⊆
      ball (f.projectedBoundary normal (center i) (center i)) (R/8) := by
    intro v hv
    exact (mem_closedBall.mp hv).trans_lt (by linarith)
  have hlower : LipschitzOnWith (1/48 : ℝ≥0) (lower ∘ (graph i).map)
      (closedBall (f.projectedBoundary normal (center i) (center i)) (R/32)) := hb.1.mono hsub
  have hupper : LipschitzOnWith (1/48 : ℝ≥0) (upper ∘ (graph i).map)
      (closedBall (f.projectedBoundary normal (center i) (center i)) (R/32)) := hb.2.1.mono hsub
  have hlheight : ∀ v ∈ closedBall (f.projectedBoundary normal (center i) (center i)) (R/32),
      |lower ((graph i).map v)| ≤ R/32 := by
    intro v _
    have h := (hb.2.2 ((graph i).map v)).1
    dsimp only [lower] at *
    linarith
  have huheight : ∀ v ∈ closedBall (f.projectedBoundary normal (center i) (center i)) (R/32),
      |upper ((graph i).map v)| ≤ R/32 := by
    intro v _
    have h := (hb.2.2 ((graph i).map v)).2
    dsimp only [upper] at *
    linarith
  have hboundary : ∀ v, dist v (f.projectedBoundary normal (center i) (center i)) = 2*a →
      (lower ∘ (graph i).map) v = (upper ∘ (graph i).map) v := by
    intro v hv
    have h := coordinateFamily_schedule_eq_on_sphere center graph color hR ha hsmall hsep growth micro i hv
    exact congrArg (fun t => start + t) h.symm
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (color i).isLt)
  have hamp : 0 < growth + 4*m*micro := by positivity
  have hinterior : ∀ v, dist v (f.projectedBoundary normal (center i) (center i)) < 2*a →
      (lower ∘ (graph i).map) v < (upper ∘ (graph i).map) v := by
    intro v hv
    have h := coordinateFamily_schedule_strict_on_disk center graph color hR ha hsmall hsep hamp i hv
    change start + _ < start + _
    linarith
  have hs : 0 < 2*a := by positivity
  have hgap : 0 < (upper ∘ (graph i).map) (f.projectedBoundary normal (center i) (center i)) -
      (lower ∘ (graph i).map) (f.projectedBoundary normal (center i) (center i)) :=
    sub_pos.mpr (hinterior _ (by simpa using hs))
  have hgapEq := coordinateFamily_schedule_gap_on_closedDisk center graph color hR ha hsmall
    hsep growth micro i (Metric.mem_closedBall_self hs.le)
  have hweight := normalizedWeight_le_one q hq i
    ((graph i).map (f.projectedBoundary normal (center i) (center i)))
    (ha.trans_le (htotal _))
  have hgapEnclosed : (upper ∘ (graph i).map) (f.projectedBoundary normal (center i) (center i)) -
      (lower ∘ (graph i).map) (f.projectedBoundary normal (center i) (center i)) + micro ≤ 6*(2*a) := by
    change (start + _) - (start + _) + micro ≤ _
    rw [add_sub_add_left_eq_sub, hgapEq]
    have hbound := mul_le_mul_of_nonneg_left hweight hamp.le
    nlinarith
  let recipe := (graph i).pointRecipe hc hR hs hsR hmicro
    (lower ∘ (graph i).map) (upper ∘ (graph i).map) hlheight huheight hgap hgapEnclosed
  have hphysical := (graph i).sourceGraphGate_physical_image hc hR hmicro.le hsize
    (depth := R/32 - 2*micro) (by linarith)
    (lower := lower ∘ (graph i).map) (upper := upper ∘ (graph i).map)
    (fun v _ => (hb.2.2 ((graph i).map v)).1)
    (fun v _ => (hb.2.2 ((graph i).map v)).2)
  have hinj := (graph i).sourceGraphGate_physical_injOn hc hR hmicro.le hsize
    (depth := R/32 - 2*micro) (by linarith)
    (lower := lower ∘ (graph i).map) (upper := upper ∘ (graph i).map)
    (fun v _ => (hb.2.2 ((graph i).map v)).1)
    (fun v _ => (hb.2.2 ((graph i).map v)).2)
  have hsupport : ((graph i).sourceGraphGate hc hR (2*a) (lower ∘ (graph i).map)
      (upper ∘ (graph i).map) micro).support ⊆
      {x | f.boundaryEDist (center i) x ≤ ENNReal.ofReal (2*(2*a + 2*micro))} ×ˢ
        Icc (-R/32) (R/32) := by
    intro p hp
    have h := (graph i).physicalGate_source_support_image_subset
      ((graph i).offsetCoordinateHomeomorph hc hR)
      ((graph i).offsetCoordinateHomeomorph_symm_lipschitz hc hR)
      hs hmicro.le (by linarith : 2*a + 2*micro < R/8)
      (depth := R/32 - 2*micro)
      (lower := lower ∘ (graph i).map) (upper := upper ∘ (graph i).map)
      (fun v _ => (hb.2.2 ((graph i).map v)).1)
      (fun v _ => (hb.2.2 ((graph i).map v)).2) hp
    exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
  rw [show 12*a = 6*(2*a) by ring]
  refine ⟨recipe, ?_, hinj, hsupport⟩
  exact hphysical.trans ((graph i).pointRecipe_configuration_toGate hc hR hs hsR hmicro
    (lower ∘ (graph i).map) (upper ∘ (graph i).map) hlheight huheight hgap hgapEnclosed).symm

/-- All positive ambient dimensions have literal scheduled microscopic
provenance in one fixed Euclidean horizontal model. No equator is assumed
in the one-dimensional case. The support ball is centered in the actual
configuration, so its whole physical neighborhood can be used downstream. -/
theorem shiftedCoordinateSourceGate_has_canonical_configuration
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 < micro)
    (hmicros : micro ≤ 6*a) (hsize : 2*a + 2*micro ≤ R/32)
    (hslope : (growth + 4*m*micro) * (8*(m:ℝ)/a) ≤ 1/48)
    (hdepth : |start| + growth + 4*m*micro + 4*micro ≤ R/32)
    (htotal : ∀ x, a ≤ weightTotal (coordinateTentFamily center graph (2*a)) x)
    (hoverlap : ∀ x, (activeWeights (coordinateTentFamily center graph (2*a)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*a ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j))
    (hgapBudget : growth + 4*m*micro + micro ≤ 12*a) (i : I) :
    ∃ cfg ∈ standardScheduledConfigurations d micro (12*a),
      (shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).image
          (f.sourceOffsetMap normal) = cfg.toGate ∧
      Set.InjOn (f.sourceOffsetMap normal)
        (shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).support ∧
      (shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).support ⊆
        {x | f.boundaryEDist (center i) x ≤ ENNReal.ofReal (2*(2*a + 2*micro))} ×ˢ
          Icc (-R/32) (R/32) ∧
      ∃ c ∈ cfg.support, cfg.support ⊆ ball c (12*a) := by
  by_cases hd : d = 1
  · subst d
    let : Subsingleton (normalHyperplane (normal.map (center i))) :=
      normalHyperplane_subsingleton _ (normal.norm_one _)
    obtain ⟨recipe, hphysical, hinj, hsupport⟩ := exists_shifted_coordinate_pointRecipe
      hc hR center graph color ha hgrowth hmicro hsize hslope hdepth htotal hoverlap hsep i hgapBudget
    let coordinates : Ambient 0 ≃ₗᵢ[ℝ] normalHyperplane (normal.map (center i)) :=
      (normalHyperplaneCoordinates (normal.map (center i)) (normal.norm_one _)).symm
    let canonical := recipe.reparametrize coordinates
    have hmem : canonical.configuration ∈ standardScheduledConfigurations 1 micro (12*a) := by
      simp only [standardScheduledConfigurations]
      exact ⟨canonical, rfl⟩
    refine ⟨canonical.configuration, hmem, ?_, hinj, hsupport,
      standardScheduledConfigurations_support_bounded hmem⟩
    simpa only [canonical, shiftedCoordinateSourceGate,
      StandardPointNearIdentityRecipe.configuration_reparametrize] using hphysical
  · have hd₂ : 2 ≤ d := by have := NeZero.ne d; omega
    obtain ⟨equator, hequator⟩ := exists_unit_normalHyperplane hd₂
      (normal.map (center i)) (normal.norm_one _)
    obtain ⟨recipe, hphysical, hinj, hsupport⟩ := shiftedCoordinateSourceGate_has_standardRecipe
      hc hR center graph color ha hgrowth hmicro hmicros hsize hslope hdepth htotal hoverlap hsep i equator hequator
    let canonical := recipe.reparametrize
      (normalHyperplaneCoordinates (normal.map (center i)) (normal.norm_one _)).symm
    have hmem : canonical.configuration ∈ standardScheduledConfigurations d micro (12*a) := by
      simp only [standardScheduledConfigurations, ite_eq_right hd]
      exact ⟨canonical, rfl⟩
    refine ⟨canonical.configuration, hmem, ?_, hinj, hsupport,
      standardScheduledConfigurations_support_bounded hmem⟩
    simpa only [canonical, StandardNearIdentityRecipe.configuration_reparametrize] using hphysical

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.exists_shifted_coordinate_standardRecipe,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.shiftedCoordinateSourceGate_has_standardRecipe,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.exists_shifted_coordinate_pointRecipe,
      ``ExtendibilityPaper.Geometry.MicroRecipe.standardScheduledConfigurations_support_bounded,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.shiftedCoordinateSourceGate_has_canonical_configuration] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
