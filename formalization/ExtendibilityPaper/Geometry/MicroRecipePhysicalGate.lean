import ExtendibilityPaper.Geometry.MicroRecipeGate
import ExtendibilityPaper.Geometry.MicroRecipeEmbedding

/-!
# Physical distance buffers for graph-recipe gates

A controlled inverse chart transports vertical safety margins to physical
neighborhoods. The neighborhoods are not identified with images of product
neighborhoods: only the proved inverse distance estimate is used.
-/

noncomputable section

open scoped NNReal

namespace ExtendibilityPaper.Geometry.MicroRecipe

open TameGrowth

section Chart

variable {X F : Type*} [PseudoMetricSpace X] [MetricSpace F]
  (e : (X × ℝ) ≃ₜ F) {K : ℝ≥0}

theorem physical_lower_neighborhood_subset {U : Set X} {lower : X → ℝ}
    (hlower : LipschitzWith 1 lower) (he : LipschitzWith K e.symm) (a : ℝ) :
    Metric.thickening a (e '' graphSheet U lower) ⊆
      e '' subgraph (fun x => lower x + 2 * (K : ℝ) * a) := by
  intro p hp
  obtain ⟨q, ⟨z, hz, rfl⟩, hpq⟩ := Metric.mem_thickening_iff.mp hp
  have hd : dist (e.symm p) z ≤ (K : ℝ) * a := by
    simpa using (he.dist_le_mul p (e z)).trans
      (mul_le_mul_of_nonneg_left hpq.le K.coe_nonneg)
  have hh := height_le_of_mem_subgraph_of_dist_le hlower
    (graphSheet_subset_subgraph U lower hz) hd
  refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
  change (e.symm p).2 ≤ lower (e.symm p).1 + 2 * (K : ℝ) * a
  norm_num at hh
  linarith

theorem physical_buffered_subgraph_disjoint_upper {U : Set X} {upper : X → ℝ}
    (hupper : LipschitzWith 1 upper) (he : LipschitzWith K e.symm)
    (hK : 0 < K) (a : ℝ) :
    Disjoint (e '' subgraph (fun x => upper x - 2 * (K : ℝ) * a))
      (Metric.thickening a (e '' graphSheet U upper)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨w, hw, rfl⟩ hp
  obtain ⟨q, ⟨z, hz, rfl⟩, hpq⟩ := Metric.mem_thickening_iff.mp hp
  have hd : dist w z < (K : ℝ) * a := by
    have h := (he.dist_le_mul (e w) (e z)).trans_lt
      (mul_lt_mul_of_pos_left hpq (show 0 < (K : ℝ) from hK))
    simpa using h
  have hres := graphResidual_abs_sub_le hupper w z
  have hlo := neg_abs_le (graphResidual upper w - graphResidual upper z)
  change w.2 ≤ upper w.1 - 2 * (K : ℝ) * a at hw
  have hz' : z.2 = upper z.1 := hz.2
  simp only [graphResidual, NNReal.coe_one] at hres hlo
  rw [hz'] at hres hlo
  nlinarith

/-- Physical radius-`a` neighborhoods are safe after a vertical buffer
`2*K*a`, when the inverse chart is `K`-Lipschitz. -/
theorem physical_graphBand_gate_transforms {U : Set X} {lower upper : X → ℝ}
    {a : ℝ} (ha : 0 ≤ a) (hlower : LipschitzWith 1 lower)
    (hupper : LipschitzWith 1 upper) (hoff : ∀ x ∉ U, lower x = upper x)
    (he : LipschitzWith K e.symm) (hK : 0 < K) :
    (Gate.replacement (e '' graphBand U lower upper)
      (Metric.thickening a (e '' graphSheet U lower))
      (Metric.thickening a (e '' graphSheet U upper))).Transforms
      (e '' subgraph (fun x => lower x + 2 * (K : ℝ) * a))
      (e '' subgraph (fun x => upper x - 2 * (K : ℝ) * a)) := by
  apply Gate.replacement_transforms
    (physical_lower_neighborhood_subset e hlower he a)
    (physical_buffered_subgraph_disjoint_upper e hupper he hK a)
  rintro p ⟨⟨w, hw, rfl⟩, hn⟩
  refine ⟨w, ?_, rfl⟩
  apply buffered_new_points_subset_graphBand (r := (K : ℝ) * a)
    (mul_nonneg K.coe_nonneg ha) hoff
  constructor
  · simpa only [mul_assoc] using hw
  · intro hw'
    apply hn
    exact ⟨w, by simpa only [mul_assoc] using hw', rfl⟩

end Chart

namespace GraphLens

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual microscopic BCDE gate transforms the physical buffered
subgraphs, with all metric distortion recorded by the inverse-chart bound. -/
theorem configuration_transforms_physical_subgraphs (g : GraphLens E)
    (f : GraphFrame E F) (center : F) (r : ℝ) (hr : r ≠ 0)
    {a : ℝ} (ha : 0 < a) {K : ℝ≥0} (hK : 0 < K)
    (he : LipschitzWith K (physicalHomeomorph f center r hr).symm)
    (hoff : ∀ x, 1 < ‖x‖ → g.lower x = g.upper x) :
    let q := g.configuration f center r a
    q.toGate.Transforms
      (physicalMap f center r '' subgraph (fun x => g.lower x + 2 * (K : ℝ) * a))
      (physicalMap f center r '' subgraph (fun x => g.upper x - 2 * (K : ℝ) * a)) := by
  dsimp only
  rw [g.configuration_toGate_eq_graphBand f center r ha]
  have hoff' : ∀ x ∉ Metric.closedBall (0 : E) 1, g.lower x = g.upper x := by
    intro x hx
    exact hoff x (by simpa using hx)
  have h := physical_graphBand_gate_transforms (physicalHomeomorph f center r hr) ha.le
    (g.lower_lipschitz.weaken (by norm_num))
    (g.upper_lipschitz.weaken (by norm_num)) hoff' he hK
  have hl : graphSheet (Metric.closedBall (0 : E) 1) g.lower = g.lowerSheet := by
    ext p
    simp [graphSheet, lowerSheet]
  have hu : graphSheet (Metric.closedBall (0 : E) 1) g.upper = g.upperSheet := by
    ext p
    simp [graphSheet, upperSheet]
  rw [hl, hu] at h
  exact h

end GraphLens

end ExtendibilityPaper.Geometry.MicroRecipe
