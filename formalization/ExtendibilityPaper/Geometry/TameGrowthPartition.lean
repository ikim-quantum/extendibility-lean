import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# A concrete partition of unity with bounded overlap

For a finite family of radius-`r / 2` covering balls, normalize the metric
tents `max 0 (r - dist x (p i))`. The normalization is everywhere positive.
If at most `m` radius-`r` balls meet at a point, every partial sum of the
partition has Lipschitz constant at most `8 * m / r`. This bound depends on
local overlap, not on the number of centers or the dimension of the space.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry

open Finset

variable {X I : Type*} [PseudoMetricSpace X] [Fintype I] [DecidableEq I]

/-- The radius-`r` metric tent at a specified center. -/
def tentWeight (p : I → X) (r : ℝ) (i : I) (x : X) : ℝ :=
  max 0 (r - dist x (p i))

/-- The total height of all metric tents. -/
def tentTotal (p : I → X) (r : ℝ) (x : X) : ℝ :=
  ∑ i, tentWeight p r i x

/-- Normalize the metric tents to form a partition of unity. -/
def partitionWeight (p : I → X) (r : ℝ) (i : I) (x : X) : ℝ :=
  tentWeight p r i x / tentTotal p r x

/-- Centers whose metric tents are strictly positive at a point. -/
def activeCenters (p : I → X) (r : ℝ) (x : X) : Finset I :=
  Finset.univ.filter (fun i ↦ dist x (p i) < r)

omit [Fintype I] [DecidableEq I] in
theorem tentWeight_nonneg (p : I → X) (r : ℝ) (i : I) (x : X) :
    0 ≤ tentWeight p r i x := le_max_left _ _

omit [Fintype I] [DecidableEq I] in
theorem tentWeight_eq_zero_of_le (p : I → X) (r : ℝ) (i : I) (x : X)
    (h : r ≤ dist x (p i)) : tentWeight p r i x = 0 := by
  exact max_eq_left (sub_nonpos.mpr h)

omit [Fintype I] [DecidableEq I] in
theorem tentWeight_pos_iff (p : I → X) (r : ℝ) (i : I) (x : X) :
    0 < tentWeight p r i x ↔ dist x (p i) < r := by
  simp [tentWeight, lt_max_iff, sub_pos]

omit [Fintype I] [DecidableEq I] in
/-- Each unnormalized tent is 1-Lipschitz. -/
theorem tentWeight_abs_sub_le (p : I → X) (r : ℝ) (i : I) (x y : X) :
    |tentWeight p r i x - tentWeight p r i y| ≤ dist x y := by
  have h := (abs_le.mp (abs_dist_sub_le x y (p i)))
  have hd := dist_nonneg (x := x) (y := y)
  unfold tentWeight
  rcases le_total 0 (r - dist x (p i)) with hx | hx <;>
    rcases le_total 0 (r - dist y (p i)) with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
    exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  · rw [max_eq_right hx, max_eq_left hy]
    exact abs_le.mpr ⟨by linarith, by linarith [h.1]⟩
  · rw [max_eq_left hx, max_eq_right hy]
    exact abs_le.mpr ⟨by linarith [h.2], by linarith⟩
  · simp [max_eq_left hx, max_eq_left hy]

omit [Fintype I] [DecidableEq I] in
theorem tentWeight_lipschitz (p : I → X) (r : ℝ) (i : I) :
    LipschitzWith 1 (tentWeight p r i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    tentWeight_abs_sub_le p r i x y

theorem tentTotal_nonneg (p : I → X) (r : ℝ) (x : X) :
    0 ≤ tentTotal p r x :=
  Finset.sum_nonneg (fun i _ ↦ tentWeight_nonneg p r i x)

/-- A half-radius cover keeps the normalization uniformly away from zero. -/
theorem half_radius_le_tentTotal (p : I → X) (r : ℝ) (x : X)
    (hcover : ∃ i, dist x (p i) ≤ r / 2) : r / 2 ≤ tentTotal p r x := by
  obtain ⟨i, hi⟩ := hcover
  have hsum : tentWeight p r i x ≤ tentTotal p r x :=
    Finset.single_le_sum (fun j _ ↦ tentWeight_nonneg p r j x) (Finset.mem_univ i)
  have ht : r - dist x (p i) ≤ tentWeight p r i x := le_max_right _ _
  linarith

theorem tentTotal_pos (p : I → X) {r : ℝ} (hr : 0 < r) (x : X)
    (hcover : ∃ i, dist x (p i) ≤ r / 2) : 0 < tentTotal p r x :=
  lt_of_lt_of_le (half_pos hr) (half_radius_le_tentTotal p r x hcover)

theorem partitionWeight_nonneg (p : I → X) (r : ℝ) (i : I) (x : X) :
    0 ≤ partitionWeight p r i x :=
  div_nonneg (tentWeight_nonneg p r i x) (tentTotal_nonneg p r x)

/-- The normalized tents sum to one wherever the half-radius balls cover. -/
theorem sum_partitionWeight (p : I → X) {r : ℝ} (hr : 0 < r) (x : X)
    (hcover : ∃ i, dist x (p i) ≤ r / 2) :
    ∑ i, partitionWeight p r i x = 1 := by
  simp only [partitionWeight, ← Finset.sum_div]
  exact div_self (ne_of_gt (tentTotal_pos p hr x hcover))

/-- Every normalized tent vanishes outside its radius-`r` ball. -/
theorem partitionWeight_eq_zero_of_le (p : I → X) (r : ℝ) (i : I) (x : X)
    (h : r ≤ dist x (p i)) : partitionWeight p r i x = 0 := by
  simp [partitionWeight, tentWeight_eq_zero_of_le p r i x h]

theorem support_partitionWeight_subset_ball (p : I → X) (r : ℝ) (i : I) :
    Function.support (partitionWeight p r i) ⊆ Metric.ball (p i) r := by
  intro x hx
  by_contra h
  have hdist : r ≤ dist x (p i) := le_of_not_gt h
  exact hx (partitionWeight_eq_zero_of_le p r i x hdist)

/-- Every partial numerator is bounded by the full nonnegative numerator. -/
theorem tent_partialSum_le_total (p : I → X) (r : ℝ) (W : Finset I) (x : X) :
    ∑ i ∈ W, tentWeight p r i x ≤ tentTotal p r x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
    (fun i _ _ ↦ tentWeight_nonneg p r i x)

/-- Only the union of the two active sets contributes to a difference.
This is the estimate that removes the total number of centers. -/
theorem tent_partialSum_abs_sub_le (p : I → X) (r : ℝ) (W : Finset I)
    {m : ℕ} (x y : X)
    (hx : (activeCenters p r x).card ≤ m)
    (hy : (activeCenters p r y).card ≤ m) :
    |(∑ i ∈ W, tentWeight p r i x) - (∑ i ∈ W, tentWeight p r i y)| ≤
      (2 * (m : ℝ)) * dist x y := by
  classical
  let U := activeCenters p r x ∪ activeCenters p r y
  have hcard : U.card ≤ 2 * m := by
    calc
      U.card ≤ (activeCenters p r x).card + (activeCenters p r y).card :=
        Finset.card_union_le _ _
      _ ≤ m + m := Nat.add_le_add hx hy
      _ = 2 * m := by omega
  have hout (i : I) (hi : i ∉ U) :
      tentWeight p r i x - tentWeight p r i y = 0 := by
    have hi' : ¬dist x (p i) < r ∧ ¬dist y (p i) < r := by
      simpa [U, activeCenters] using hi
    rw [tentWeight_eq_zero_of_le p r i x (le_of_not_gt hi'.1),
      tentWeight_eq_zero_of_le p r i y (le_of_not_gt hi'.2), sub_self]
  have hrestrict :
      ∑ i ∈ W, |tentWeight p r i x - tentWeight p r i y| =
        ∑ i ∈ W ∩ U, |tentWeight p r i x - tentWeight p r i y| := by
    symm
    apply Finset.sum_subset (Finset.inter_subset_left)
    intro i hi hin
    have hiU : i ∉ U := fun h ↦ hin (Finset.mem_inter.mpr ⟨hi, h⟩)
    simp [hout i hiU]
  calc
    _ = |∑ i ∈ W, (tentWeight p r i x - tentWeight p r i y)| := by
      rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ W, |tentWeight p r i x - tentWeight p r i y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ W ∩ U, |tentWeight p r i x - tentWeight p r i y| := hrestrict
    _ ≤ ∑ i ∈ U, |tentWeight p r i x - tentWeight p r i y| :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ ↦ abs_nonneg _)
    _ ≤ ∑ _i ∈ U, dist x y := Finset.sum_le_sum
      (fun i _ ↦ tentWeight_abs_sub_le p r i x y)
    _ = (U.card : ℝ) * dist x y := by simp
    _ ≤ (2 * (m : ℝ)) * dist x y := by
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      exact_mod_cast hcard

private theorem abs_normalized_sub_le {a b q s : ℝ}
    (hq : 0 < q) (hs : 0 < s) (hb : 0 ≤ b) (hbs : b ≤ s) :
    |a / q - b / s| ≤ (|a - b| + |q - s|) / q := by
  have hid : a / q - b / s = (a - b) / q + (b / s) * ((s - q) / q) := by
    field_simp
    ring
  rw [hid]
  calc
    _ ≤ |(a - b) / q| + |(b / s) * ((s - q) / q)| := abs_add_le _ _
    _ = |a - b| / q + (b / s) * (|q - s| / q) := by
      rw [abs_mul, abs_div (a - b) q, abs_div (s - q) q,
        abs_of_nonneg (div_nonneg hb hs.le), abs_of_pos hq, abs_sub_comm s q]
    _ ≤ |a - b| / q + 1 * (|q - s| / q) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right ((div_le_one hs).mpr hbs)
          (div_nonneg (abs_nonneg _) hq.le))
    _ = _ := by ring

/-- Every partial sum of the normalized partition lies in the unit interval. -/
theorem partition_partialSum_bounds (p : I → X) {r : ℝ} (hr : 0 < r)
    (W : Finset I) (x : X) (hcover : ∃ i, dist x (p i) ≤ r / 2) :
    0 ≤ (∑ i ∈ W, partitionWeight p r i x) ∧
      (∑ i ∈ W, partitionWeight p r i x) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun i _ ↦ partitionWeight_nonneg p r i x)
  · calc
      _ ≤ ∑ i, partitionWeight p r i x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
          (fun i _ _ ↦ partitionWeight_nonneg p r i x)
      _ = 1 := sum_partitionWeight p hr x hcover

/-- The Lipschitz estimate for any subset of the partition, depending only
on the radius and the overlap at the two points. -/
theorem partition_partialSum_abs_sub_le (p : I → X) {r : ℝ} (hr : 0 < r)
    (W : Finset I) {m : ℕ} (x y : X)
    (hcoverx : ∃ i, dist x (p i) ≤ r / 2)
    (hcovery : ∃ i, dist y (p i) ≤ r / 2)
    (hx : (activeCenters p r x).card ≤ m)
    (hy : (activeCenters p r y).card ≤ m) :
    |(∑ i ∈ W, partitionWeight p r i x) -
      (∑ i ∈ W, partitionWeight p r i y)| ≤
      (8 * (m : ℝ) / r) * dist x y := by
  have hqx := tentTotal_pos p hr x hcoverx
  have hqy := tentTotal_pos p hr y hcovery
  have hab := tent_partialSum_abs_sub_le p r W x y hx hy
  have hqs := tent_partialSum_abs_sub_le p r Finset.univ x y hx hy
  change |tentTotal p r x - tentTotal p r y| ≤ (2 * (m : ℝ)) * dist x y at hqs
  simp only [partitionWeight, ← Finset.sum_div]
  calc
    _ ≤ (|(∑ i ∈ W, tentWeight p r i x) - (∑ i ∈ W, tentWeight p r i y)| +
        |tentTotal p r x - tentTotal p r y|) / tentTotal p r x :=
      abs_normalized_sub_le hqx hqy
        (Finset.sum_nonneg (fun i _ ↦ tentWeight_nonneg p r i y))
        (tent_partialSum_le_total p r W y)
    _ ≤ (4 * (m : ℝ) * dist x y) / tentTotal p r x := by
      apply div_le_div_of_nonneg_right _ hqx.le
      linarith
    _ ≤ (4 * (m : ℝ) * dist x y) / (r / 2) := by
      exact div_le_div_of_nonneg_left (by positivity) (half_pos hr)
        (half_radius_le_tentTotal p r x hcoverx)
    _ = (8 * (m : ℝ) / r) * dist x y := by ring

/-- Uniform bounded overlap makes all partial partition sums Lipschitz with
the same constant. No factor involving the total number of centers occurs. -/
theorem partition_partialSum_lipschitz (p : I → X) {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hcover : ∀ x, ∃ i, dist x (p i) ≤ r / 2)
    (hoverlap : ∀ x, (activeCenters p r x).card ≤ m) (W : Finset I) :
    LipschitzWith ⟨8 * (m : ℝ) / r, by positivity⟩
      (fun x ↦ ∑ i ∈ W, partitionWeight p r i x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact partition_partialSum_abs_sub_le p hr W x y
    (hcover x) (hcover y) (hoverlap x) (hoverlap y)

theorem partitionWeight_lipschitz (p : I → X) {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hcover : ∀ x, ∃ i, dist x (p i) ≤ r / 2)
    (hoverlap : ∀ x, (activeCenters p r x).card ≤ m) (i : I) :
    LipschitzWith ⟨8 * (m : ℝ) / r, by positivity⟩ (partitionWeight p r i) := by
  simpa using partition_partialSum_lipschitz p hr hcover hoverlap {i}

theorem partitionWeight_continuous (p : I → X) {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hcover : ∀ x, ∃ i, dist x (p i) ≤ r / 2)
    (hoverlap : ∀ x, (activeCenters p r x).card ≤ m) (i : I) :
    Continuous (partitionWeight p r i) :=
  (partitionWeight_lipschitz p hr hcover hoverlap i).continuous

end ExtendibilityPaper.Geometry
