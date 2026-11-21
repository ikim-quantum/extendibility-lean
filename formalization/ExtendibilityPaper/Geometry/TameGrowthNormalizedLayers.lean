import ExtendibilityPaper.Geometry.TameGrowthNormalizedWeights
import ExtendibilityPaper.Geometry.TameGrowthWeights

/-!
# Colored layers of arbitrary normalized weights

Color classes group the normalized weights without changing the partition
of unity. Cumulative layers are single partial sums, so their Lipschitz
constant depends on pointwise overlap rather than the number of colors.
The definitions apply to general coordinate weights, not only metric tents.
-/

noncomputable section
open Finset

namespace ExtendibilityPaper.Geometry.TameGrowth

variable {I X : Type*} [Fintype I]

/-- The sum of arbitrary normalized weights in one color class. -/
def normalizedLayerWeight (q : I → X → ℝ) {n : ℕ} (color : I → Fin n)
    (k : ℕ) (x : X) : ℝ :=
  ∑ i ∈ univ.filter (fun i => (color i).val = k), normalizedWeight q i x

/-- The cumulative normalized weight before color `k`. -/
def normalizedLayerCumulative (q : I → X → ℝ) {n : ℕ} (color : I → Fin n)
    (k : ℕ) (x : X) : ℝ :=
  ∑ j ∈ range k, normalizedLayerWeight q color j x

theorem normalizedLayerWeight_nonneg (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    {n : ℕ} (color : I → Fin n) (k : ℕ) (x : X) :
    0 ≤ normalizedLayerWeight q color k x :=
  sum_nonneg (fun i _ => normalizedWeight_nonneg q hq i x)

/-- Cumulative layers are precisely the normalized weights whose colors
are below the cutoff. -/
theorem normalizedLayerCumulative_eq_partialSum (q : I → X → ℝ)
    {n : ℕ} (color : I → Fin n) (k : ℕ) (x : X) :
    normalizedLayerCumulative q color k x =
      ∑ i ∈ univ.filter (fun i => (color i).val < k), normalizedWeight q i x := by
  simp only [normalizedLayerCumulative, normalizedLayerWeight, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [eq_comm]

theorem sum_normalizedLayerWeight (q : I → X → ℝ)
    {n : ℕ} (color : I → Fin n) (k : ℕ) (x : X) :
    (∑ j ∈ range k, normalizedLayerWeight q color j x) =
      ∑ i ∈ univ.filter (fun i => (color i).val < k), normalizedWeight q i x :=
  normalizedLayerCumulative_eq_partialSum q color k x

/-- All color layers sum to one wherever the total unnormalized weight is positive. -/
theorem sum_normalizedLayerWeight_all (q : I → X → ℝ)
    {n : ℕ} (color : I → Fin n) (x : X) (htotal : 0 < weightTotal q x) :
    ∑ j ∈ range n, normalizedLayerWeight q color j x = 1 := by
  rw [sum_normalizedLayerWeight]
  simpa using sum_normalizedWeight q x htotal

/-- A layer remains between zero and one. -/
theorem normalizedLayerWeight_bounds (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    {n : ℕ} (color : I → Fin n) (k : ℕ) (x : X) (htotal : 0 < weightTotal q x) :
    0 ≤ normalizedLayerWeight q color k x ∧ normalizedLayerWeight q color k x ≤ 1 :=
  normalized_partialSum_bounds q hq _ x htotal

/-- Every cumulative layer sum remains in the unit interval, including
cutoffs beyond the last color. -/
theorem normalizedLayerCumulative_bounds (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    {n : ℕ} (color : I → Fin n) (k : ℕ) (x : X) (htotal : 0 < weightTotal q x) :
    0 ≤ normalizedLayerCumulative q color k x ∧
      normalizedLayerCumulative q color k x ≤ 1 := by
  rw [normalizedLayerCumulative_eq_partialSum]
  exact normalized_partialSum_bounds q hq _ x htotal

/-- Away from the supports of all weights of a color, the layer vanishes. -/
theorem normalizedLayerWeight_eq_zero (q : I → X → ℝ)
    {n : ℕ} (color : I → Fin n) (k : ℕ) (x : X)
    (hout : ∀ i, (color i).val = k → q i x = 0) :
    normalizedLayerWeight q color k x = 0 := by
  apply sum_eq_zero
  intro i hi
  simp only [normalizedWeight, hout i (mem_filter.mp hi).2, zero_div]

/-- If every other weight of the color vanishes, the layer equals the
specified individual normalized weight. -/
theorem normalizedLayerWeight_eq_of_others_zero (q : I → X → ℝ)
    {n : ℕ} (color : I → Fin n) (k : ℕ) (i : I) (x : X)
    (hcolor : (color i).val = k)
    (hisolated : ∀ j, (color j).val = k → j ≠ i → q j x = 0) :
    normalizedLayerWeight q color k x = normalizedWeight q i x := by
  classical
  apply sum_eq_single i
  · intro j hj hji
    simp only [normalizedWeight, hisolated j (mem_filter.mp hj).2 hji, zero_div]
  · intro hi
    exact False.elim (hi (by simp [hcolor]))

/-- The support-isolation form: `i` is the only weight of its color that
can be nonzero at this source point. -/
theorem normalizedLayerWeight_eq_of_isolated (q : I → X → ℝ)
    {n : ℕ} (color : I → Fin n) (k : ℕ) (i : I) (x : X)
    (hcolor : (color i).val = k)
    (hisolated : ∀ j, (color j).val = k → q j x ≠ 0 → j = i) :
    normalizedLayerWeight q color k x = normalizedWeight q i x := by
  apply normalizedLayerWeight_eq_of_others_zero q color k i x hcolor
  intro j hj hji
  by_contra hq
  exact hji (hisolated j hj hq)

/-- The existing schedule reaches exactly the requested growth with the
general normalized layers. -/
theorem normalized_height_last (q : I → X → ℝ) {n : ℕ} (color : I → Fin n)
    (growth micro : ℝ) (x : X) (htotal : 0 < weightTotal q x) :
    height n growth micro (normalizedLayerWeight q color) n x = growth :=
  height_last n growth micro _ x (sum_normalizedLayerWeight_all q color x htotal)

theorem normalized_height_bounds (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    {n k : ℕ} (color : I → Fin n) (hk : k ≤ n)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (x : X) (htotal : 0 < weightTotal q x) :
    -(4*n*micro) ≤ height n growth micro (normalizedLayerWeight q color) k x ∧
      height n growth micro (normalizedLayerWeight q color) k x ≤ growth + 4*n*micro :=
  height_bounds _ hk hgrowth hmicro x
    (fun j _ => normalizedLayerWeight_nonneg q hq color j x)
    (sum_normalizedLayerWeight_all q color x htotal).le

section EMetric

variable [PseudoEMetricSpace X]

/-- Coloring does not enlarge the Lipschitz bound on cumulative partial sums. -/
theorem normalizedLayerCumulative_lipschitz (q : I → X → ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i x, 0 ≤ q i x) (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : ∀ i, LipschitzWith 1 (q i)) {m n : ℕ}
    (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (color : I → Fin n) (k : ℕ) :
    LipschitzWith ⟨4 * (m : ℝ) / c, by positivity⟩
      (normalizedLayerCumulative q color k) := by
  have heq : normalizedLayerCumulative q color k =
      fun x => ∑ i ∈ univ.filter (fun i => (color i).val < k), normalizedWeight q i x :=
    funext (normalizedLayerCumulative_eq_partialSum q color k)
  rw [heq]
  exact normalized_partialSum_lipschitz q hc hq htotal hLip hoverlap _

theorem normalizedLayerWeight_lipschitz (q : I → X → ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i x, 0 ≤ q i x) (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : ∀ i, LipschitzWith 1 (q i)) {m n : ℕ}
    (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (color : I → Fin n) (k : ℕ) :
    LipschitzWith ⟨4 * (m : ℝ) / c, by positivity⟩ (normalizedLayerWeight q color k) :=
  normalized_partialSum_lipschitz q hc hq htotal hLip hoverlap _

/-- The concrete schedule's Lipschitz estimate is the cumulative bound
multiplied by the growth-and-erosion compensation amplitude. -/
theorem normalized_height_lipschitz (q : I → X → ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i x, 0 ≤ q i x) (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : ∀ i, LipschitzWith 1 (q i)) {m n : ℕ}
    (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (color : I → Fin n)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (k : ℕ) :
    LipschitzWith ⟨(growth + 4*n*micro) * (4 * (m : ℝ) / c), by positivity⟩
      (height n growth micro (normalizedLayerWeight q color) k) := by
  have hamp : 0 ≤ growth + 4*n*micro := by positivity
  have haffine : LipschitzWith ⟨growth + 4*n*micro, hamp⟩
      (fun t : ℝ => (growth + 4*n*micro) * t - 4*k*micro) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [Real.dist_eq]
    rw [show (growth + 4*n*micro) * a - 4*k*micro -
      ((growth + 4*n*micro) * b - 4*k*micro) = (growth + 4*n*micro) * (a-b) by ring,
      abs_mul, abs_of_nonneg hamp]
    exact le_rfl
  exact haffine.comp (normalizedLayerCumulative_lipschitz q hc hq htotal hLip hoverlap color k)

end EMetric
end ExtendibilityPaper.Geometry.TameGrowth
