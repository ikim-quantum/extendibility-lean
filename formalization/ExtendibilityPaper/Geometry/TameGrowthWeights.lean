import ExtendibilityPaper.Geometry.TameGrowthPartition
import ExtendibilityPaper.Geometry.TameGrowthColoring
import ExtendibilityPaper.Geometry.TameGrowthSchedule

/-! Assemble the concrete normalized tents into colored growth layers.
The number of layers comes from geometric overlap, and cumulative heights
retain the local-overlap Lipschitz estimate, independent of total surface size. -/

noncomputable section

namespace ExtendibilityPaper.Geometry.TameGrowth

open Finset

variable {I X : Type*} [Fintype I] [DecidableEq I] [PseudoMetricSpace X]

/-- The total normalized bump in one color class. -/
def layerWeight (p : I → X) (r : ℝ) {n : ℕ} (color : I → Fin n)
    (k : ℕ) (x : X) : ℝ :=
  ∑ i ∈ univ.filter (fun i => (color i).val = k), partitionWeight p r i x

theorem layerWeight_nonneg (p : I → X) (r : ℝ) {n : ℕ} (color : I → Fin n)
    (k : ℕ) (x : X) : 0 ≤ layerWeight p r color k x :=
  sum_nonneg (fun i _ => partitionWeight_nonneg p r i x)

/-- A cumulative color sum is the sum of one subset of the original tents. -/
theorem sum_layerWeight (p : I → X) (r : ℝ) {n : ℕ} (color : I → Fin n)
    (k : ℕ) (x : X) :
    (∑ j ∈ range k, layerWeight p r color j x) =
      ∑ i ∈ univ.filter (fun i => (color i).val < k), partitionWeight p r i x := by
  simp only [layerWeight, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp [eq_comm]

theorem sum_layerWeight_all (p : I → X) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (color : I → Fin n) (x : X) (hcover : ∃ i, dist x (p i) ≤ r/2) :
    ∑ j ∈ range n, layerWeight p r color j x = 1 := by
  rw [sum_layerWeight]
  simpa using sum_partitionWeight p hr x hcover

/-- Coloring does not amplify the bound on a cumulative partial partition. -/
theorem partial_layerWeight_abs_sub_le (p : I → X) {r : ℝ} (hr : 0 < r)
    {n m : ℕ} (color : I → Fin n)
    (hcover : ∀ x, ∃ i, dist x (p i) ≤ r/2)
    (hoverlap : ∀ x, (activeCenters p r x).card ≤ m)
    (k : ℕ) (x y : X) :
    |(∑ j ∈ range k, layerWeight p r color j x) -
      (∑ j ∈ range k, layerWeight p r color j y)| ≤
      (8 * (m : ℝ) / r) * dist x y := by
  rw [sum_layerWeight, sum_layerWeight]
  exact partition_partialSum_abs_sub_le p hr _ x y
    (hcover x) (hcover y) (hoverlap x) (hoverlap y)

/-- The concrete height schedule has a Lipschitz bound controlled by local
overlap, growth amplitude and scale, rather than by the number of centers. -/
theorem height_abs_sub_le (p : I → X) {r : ℝ} (hr : 0 < r)
    {n m : ℕ} (color : I → Fin n)
    (hcover : ∀ x, ∃ i, dist x (p i) ≤ r/2)
    (hoverlap : ∀ x, (activeCenters p r x).card ≤ m)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (k : ℕ) (x y : X) :
    |height n growth micro (layerWeight p r color) k x -
      height n growth micro (layerWeight p r color) k y| ≤
      ((growth + 4*n*micro) * (8*(m:ℝ)/r)) * dist x y := by
  have h := partial_layerWeight_abs_sub_le p hr color hcover hoverlap k x y
  have hamp : 0 ≤ growth + 4*n*micro := by positivity
  have heq : height n growth micro (layerWeight p r color) k x -
      height n growth micro (layerWeight p r color) k y =
      (growth+4*n*micro) * ((∑ j ∈ range k, layerWeight p r color j x) -
        (∑ j ∈ range k, layerWeight p r color j y)) := by unfold height; ring
  rw [heq, abs_mul, abs_of_nonneg hamp]
  exact (mul_le_mul_of_nonneg_left h hamp).trans_eq (mul_assoc _ _ _).symm

/-- Outside all supports in a color class, that layer has no bump. -/
theorem layerWeight_eq_zero_off_balls (p : I → X) (r : ℝ)
    {n : ℕ} (color : I → Fin n) (k : ℕ) (x : X)
    (hout : ∀ i, (color i).val = k → r ≤ dist x (p i)) :
    layerWeight p r color k x = 0 := by
  apply sum_eq_zero
  intro i hi
  exact partitionWeight_eq_zero_of_le p r i x (hout i (mem_filter.mp hi).2)

/-- A geometric bound on nearby centers gives actual color classes with
disjoint support balls; their concrete tents sum to one. -/
theorem exists_colored_partition (p : I → X) {r spacing : ℝ}
    (hr : 0 < r) (hspacing : 0 < spacing) (hradius : 2*r ≤ spacing)
    {n : ℕ} (hnear : ∀ i,
      (univ.filter (fun j => dist (p i) (p j) < spacing)).card ≤ n)
    (hcover : ∀ x, ∃ i, dist x (p i) ≤ r/2) :
    ∃ color : I → Fin n,
      (∀ i j, i ≠ j → color i = color j →
        Disjoint (Metric.ball (p i) r) (Metric.ball (p j) r)) ∧
      (∀ x, ∑ k ∈ range n, layerWeight p r color k x = 1) := by
  obtain ⟨color, hcolor⟩ := exists_separated_coloring p hspacing hnear
  refine ⟨color, ?_, fun x => sum_layerWeight_all p hr color x (hcover x)⟩
  intro i j hij hc
  apply Metric.ball_disjoint_ball
  exact (by linarith : r+r ≤ spacing).trans (hcolor i j hij hc)

end ExtendibilityPaper.Geometry.TameGrowth
