import ExtendibilityPaper.Geometry.TameGrowthWeights

/-!
# The individual bumps in a colored growth step

A normalized metric tent is strictly positive throughout its open support
ball and zero on the boundary. Disjoint same-color supports make a whole
color step coincide with its individual bump on each support. These facts
supply the actual positive-gap graph lenses for the local gate recipes.
-/

noncomputable section
open Finset

namespace ExtendibilityPaper.Geometry

variable {I X : Type*} [Fintype I] [DecidableEq I] [PseudoMetricSpace X]

/-- Normalization does not remove any point of the tent's positive support.
This even holds away from the global covering set. -/
theorem partitionWeight_pos_iff (p : I → X) (r : ℝ) (i : I) (x : X) :
    0 < partitionWeight p r i x ↔ dist x (p i) < r := by
  constructor
  · intro hp
    by_contra hdist
    rw [partitionWeight_eq_zero_of_le p r i x (le_of_not_gt hdist)] at hp
    exact (lt_irrefl _ hp)
  · intro hdist
    have ht : 0 < tentWeight p r i x := (tentWeight_pos_iff p r i x).mpr hdist
    have htotal : 0 < tentTotal p r x := ht.trans_le
      (single_le_sum (fun j _ ↦ tentWeight_nonneg p r j x) (mem_univ i))
    exact div_pos ht htotal

theorem partitionWeight_le_one (p : I → X) (r : ℝ) (i : I) (x : X) :
    partitionWeight p r i x ≤ 1 := by
  by_cases htotal : tentTotal p r x = 0
  · simp [partitionWeight, htotal]
  · apply (div_le_one (lt_of_le_of_ne (tentTotal_nonneg p r x) (Ne.symm htotal))).mpr
    exact single_le_sum (fun j _ ↦ tentWeight_nonneg p r j x) (mem_univ i)

namespace TameGrowth

/-- On one support ball, disjoint same-color bumps have exactly one active
summand, not merely an upper bound by a color sum. -/
theorem layerWeight_eq_single_on_ball (p : I → X) (r : ℝ) {n : ℕ}
    (color : I → Fin n)
    (hdisjoint : ∀ i j, i ≠ j → color i = color j →
      Disjoint (Metric.ball (p i) r) (Metric.ball (p j) r))
    (i : I) {x : X} (hx : x ∈ Metric.ball (p i) r) :
    layerWeight p r color (color i).val x = partitionWeight p r i x := by
  unfold layerWeight
  apply sum_eq_single i
  · intro j hj hji
    have hc : color i = color j := Fin.ext (mem_filter.mp hj).2.symm
    have hxj : x ∉ Metric.ball (p j) r :=
      fun hxj ↦ Set.disjoint_left.mp (hdisjoint i j (Ne.symm hji) hc) hx hxj
    exact partitionWeight_eq_zero_of_le p r j x (le_of_not_gt hxj)
  · intro hi
    exact (hi (mem_filter.mpr ⟨mem_univ i, rfl⟩)).elim

/-- The upper sheet for one actual normalized tent. -/
def individualUpper (p : I → X) (r amplitude : ℝ) (i : I) (lower : X → ℝ) (x : X) : ℝ :=
  lower x + amplitude * partitionWeight p r i x

theorem individualUpper_gt_on_ball (p : I → X) (r : ℝ) {amplitude : ℝ}
    (hamplitude : 0 < amplitude) (i : I) (lower : X → ℝ)
    {x : X} (hx : x ∈ Metric.ball (p i) r) :
    lower x < individualUpper p r amplitude i lower x := by
  have hp := (partitionWeight_pos_iff p r i x).mpr hx
  exact lt_add_of_pos_right _ (mul_pos hamplitude hp)

theorem individualUpper_eq_off_ball (p : I → X) (r amplitude : ℝ) (i : I)
    (lower : X → ℝ) {x : X} (hx : x ∉ Metric.ball (p i) r) :
    individualUpper p r amplitude i lower x = lower x := by
  simp [individualUpper, partitionWeight_eq_zero_of_le p r i x (le_of_not_gt hx)]

theorem individualUpper_gap_bounds (p : I → X) (r : ℝ) {amplitude : ℝ}
    (hamplitude : 0 ≤ amplitude) (i : I) (lower : X → ℝ) (x : X) :
    0 ≤ individualUpper p r amplitude i lower x - lower x ∧
      individualUpper p r amplitude i lower x - lower x ≤ amplitude := by
  have hn := mul_nonneg hamplitude (partitionWeight_nonneg p r i x)
  have hu := mul_le_mul_of_nonneg_left (partitionWeight_le_one p r i x) hamplitude
  simp only [individualUpper, add_sub_cancel_left, mul_one] at *
  exact ⟨hn, hu⟩

/-- The two buffered surfaces of the whole color step coincide with the
individual graph lens wherever that tent is active. -/
theorem individualUpper_eq_schedule_on_ball (p : I → X) (r : ℝ) {n : ℕ}
    (color : I → Fin n)
    (hdisjoint : ∀ i j, i ≠ j → color i = color j →
      Disjoint (Metric.ball (p i) r) (Metric.ball (p j) r))
    (growth micro : ℝ) (i : I) {x : X} (hx : x ∈ Metric.ball (p i) r) :
    individualUpper p r (growth + 4*n*micro) i
      (lowerSurface n growth micro (layerWeight p r color) (color i).val) x =
      upperSurface n growth micro (layerWeight p r color) (color i).val x := by
  have h := upper_sub_lower n growth micro (layerWeight p r color) (color i).val x
  rw [layerWeight_eq_single_on_ball p r color hdisjoint i hx] at h
  unfold individualUpper
  linarith

end TameGrowth
end ExtendibilityPaper.Geometry
