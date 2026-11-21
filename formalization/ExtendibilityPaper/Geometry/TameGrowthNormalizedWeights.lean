import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Normalizing arbitrary nonnegative weights with bounded overlap

A finite family of one-Lipschitz nonnegative weights with total at least
`c > 0` gives a partition of unity. If at most `m` weights are nonzero at
each point, every normalized partial sum is `4 * m / c`-Lipschitz. The
estimate uses the union of the two endpoint supports, rather than the
cardinality of the whole family. No metric-ball form of the weights is assumed.
-/

noncomputable section
open Finset

namespace ExtendibilityPaper.Geometry

variable {X I : Type*} [Fintype I]

/-- The total of an arbitrary finite family of real weights. -/
def weightTotal (q : I → X → ℝ) (x : X) : ℝ := ∑ i, q i x

/-- Normalize a weight by the full pointwise sum. -/
def normalizedWeight (q : I → X → ℝ) (i : I) (x : X) : ℝ := q i x / weightTotal q x

/-- The finite support of the weights at one point. -/
def activeWeights (q : I → X → ℝ) (x : X) : Finset I :=
  Finset.univ.filter (fun i => q i x ≠ 0)

theorem activeWeights_nonempty (q : I → X → ℝ) (x : X)
    (htotal : 0 < weightTotal q x) : (activeWeights q x).Nonempty := by
  by_contra h
  have hz : ∀ i, q i x = 0 := by
    intro i
    by_contra hi
    exact h ⟨i, by simp [activeWeights, hi]⟩
  have : weightTotal q x = 0 := by simp [weightTotal, hz]
  linarith

theorem weightTotal_nonneg (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x) (x : X) :
    0 ≤ weightTotal q x := Finset.sum_nonneg (fun i _ => hq i x)

theorem normalizedWeight_nonneg (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    (i : I) (x : X) : 0 ≤ normalizedWeight q i x :=
  div_nonneg (hq i x) (weightTotal_nonneg q hq x)

/-- Normalization leaves the positive locus unchanged when the total is positive. -/
theorem normalizedWeight_pos_iff (q : I → X → ℝ) (i : I) (x : X)
    (htotal : 0 < weightTotal q x) :
    0 < normalizedWeight q i x ↔ 0 < q i x := by
  exact div_pos_iff_of_pos_right htotal

theorem normalizedWeight_eq_zero_iff (q : I → X → ℝ) (i : I) (x : X)
    (htotal : 0 < weightTotal q x) :
    normalizedWeight q i x = 0 ↔ q i x = 0 := by
  simp only [normalizedWeight, div_eq_zero_iff, ne_of_gt htotal, or_false]

/-- Normalization preserves the exact support, not merely a containing set. -/
theorem support_normalizedWeight (q : I → X → ℝ) (i : I)
    (htotal : ∀ x, 0 < weightTotal q x) :
    Function.support (normalizedWeight q i) = Function.support (q i) := by
  ext x
  exact not_congr (normalizedWeight_eq_zero_iff q i x (htotal x))

/-- The normalized weights form a partition of unity. -/
theorem sum_normalizedWeight (q : I → X → ℝ) (x : X) (htotal : 0 < weightTotal q x) :
    ∑ i, normalizedWeight q i x = 1 := by
  simp only [normalizedWeight, ← Finset.sum_div]
  exact div_self (ne_of_gt htotal)

/-- Any partial numerator is bounded by the total nonnegative numerator. -/
theorem partialWeightSum_le_total (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    (W : Finset I) (x : X) : ∑ i ∈ W, q i x ≤ weightTotal q x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) (fun i _ _ => hq i x)

/-- All normalized partial sums take values in the unit interval. -/
theorem normalized_partialSum_bounds (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    (W : Finset I) (x : X) (htotal : 0 < weightTotal q x) :
    0 ≤ (∑ i ∈ W, normalizedWeight q i x) ∧ (∑ i ∈ W, normalizedWeight q i x) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => normalizedWeight_nonneg q hq i x)
  · calc
      _ ≤ ∑ i, normalizedWeight q i x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
          (fun i _ _ => normalizedWeight_nonneg q hq i x)
      _ = 1 := sum_normalizedWeight q x htotal

theorem normalizedWeight_le_one (q : I → X → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    (i : I) (x : X) (htotal : 0 < weightTotal q x) : normalizedWeight q i x ≤ 1 := by
  classical
  simpa using (normalized_partialSum_bounds q hq {i} x htotal).2

/-- Only weights active at one of the two endpoints contribute to a partial
sum difference, giving a bound independent of the number of indices. -/
theorem partialWeightSum_abs_sub_le_of_bound (q : I → X → ℝ)
    (W : Finset I) {m : ℕ} (x y : X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ i, |q i x - q i y| ≤ δ)
    (hx : (activeWeights q x).card ≤ m) (hy : (activeWeights q y).card ≤ m) :
    |(∑ i ∈ W, q i x) - (∑ i ∈ W, q i y)| ≤ (2 * (m : ℝ)) * δ := by
  classical
  let U := activeWeights q x ∪ activeWeights q y
  have hcard : U.card ≤ 2 * m := by
    calc
      U.card ≤ (activeWeights q x).card + (activeWeights q y).card := Finset.card_union_le _ _
      _ ≤ m + m := Nat.add_le_add hx hy
      _ = 2 * m := by omega
  have hout (i : I) (hi : i ∉ U) : q i x - q i y = 0 := by
    have hi' : q i x = 0 ∧ q i y = 0 := by simpa [U, activeWeights] using hi
    rw [hi'.1, hi'.2, sub_self]
  have hrestrict : ∑ i ∈ W, |q i x - q i y| = ∑ i ∈ W ∩ U, |q i x - q i y| := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hin
    have hiU : i ∉ U := fun h => hin (Finset.mem_inter.mpr ⟨hi, h⟩)
    simp [hout i hiU]
  calc
    _ = |∑ i ∈ W, (q i x - q i y)| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ W, |q i x - q i y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ W ∩ U, |q i x - q i y| := hrestrict
    _ ≤ ∑ i ∈ U, |q i x - q i y| :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ _i ∈ U, δ := by
      apply Finset.sum_le_sum
      intro i _
      exact hbound i
    _ = (U.card : ℝ) * δ := by simp
    _ ≤ (2 * (m : ℝ)) * δ := by
      apply mul_le_mul_of_nonneg_right _ hδ
      exact_mod_cast hcard

private theorem abs_normalized_sub_le {a b u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hb : 0 ≤ b) (hbv : b ≤ v) :
    |a / u - b / v| ≤ (|a - b| + |u - v|) / u := by
  have hid : a / u - b / v = (a - b) / u + (b / v) * ((v - u) / u) := by
    field_simp
    ring
  rw [hid]
  calc
    _ ≤ |(a - b) / u| + |(b / v) * ((v - u) / u)| := abs_add_le _ _
    _ = |a - b| / u + (b / v) * (|u - v| / u) := by
      rw [abs_mul, abs_div (a - b) u, abs_div (v - u) u,
        abs_of_nonneg (div_nonneg hb hv.le), abs_of_pos hu, abs_sub_comm v u]
    _ ≤ |a - b| / u + 1 * (|u - v| / u) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right ((div_le_one hv).mpr hbv)
        (div_nonneg (abs_nonneg _) hu.le))
    _ = _ := by ring

/-- Pointwise normalized partial-sum estimate, requiring overlap control
only at the two endpoints and a positive lower bound on the total. -/
theorem normalized_partialSum_abs_sub_le_of_bound (q : I → X → ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i x, 0 ≤ q i x) (W : Finset I) {m : ℕ} (x y : X)
    {δ : ℝ} (hδ : 0 ≤ δ) (hbound : ∀ i, |q i x - q i y| ≤ δ)
    (htotalx : c ≤ weightTotal q x) (htotaly : c ≤ weightTotal q y)
    (hx : (activeWeights q x).card ≤ m) (hy : (activeWeights q y).card ≤ m) :
    |(∑ i ∈ W, normalizedWeight q i x) - (∑ i ∈ W, normalizedWeight q i y)| ≤
      (4 * (m : ℝ) / c) * δ := by
  have htx : 0 < weightTotal q x := hc.trans_le htotalx
  have hty : 0 < weightTotal q y := hc.trans_le htotaly
  have hab := partialWeightSum_abs_sub_le_of_bound q W x y hδ hbound hx hy
  have htot := partialWeightSum_abs_sub_le_of_bound q Finset.univ x y hδ hbound hx hy
  change |weightTotal q x - weightTotal q y| ≤ (2 * (m : ℝ)) * δ at htot
  simp only [normalizedWeight, ← Finset.sum_div]
  calc
    _ ≤ (|(∑ i ∈ W, q i x) - (∑ i ∈ W, q i y)| +
        |weightTotal q x - weightTotal q y|) / weightTotal q x :=
      abs_normalized_sub_le htx hty (Finset.sum_nonneg (fun i _ => hq i y))
        (partialWeightSum_le_total q hq W y)
    _ ≤ (4 * (m : ℝ) * δ) / weightTotal q x := by
      apply div_le_div_of_nonneg_right _ htx.le
      linarith
    _ ≤ (4 * (m : ℝ) * δ) / c :=
      div_le_div_of_nonneg_left (by positivity) hc htotalx
    _ = _ := by ring

section Metric

variable [PseudoMetricSpace X]

/-- The support-union estimate for endpoint distances in a metric space. -/
theorem partialWeightSum_abs_sub_le (q : I → X → ℝ)
    (hLip : ∀ i, LipschitzWith 1 (q i)) (W : Finset I) {m : ℕ} (x y : X)
    (hx : (activeWeights q x).card ≤ m) (hy : (activeWeights q y).card ≤ m) :
    |(∑ i ∈ W, q i x) - (∑ i ∈ W, q i y)| ≤ (2 * (m : ℝ)) * dist x y := by
  apply partialWeightSum_abs_sub_le_of_bound q W x y dist_nonneg _ hx hy
  intro i
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (hLip i).dist_le_mul x y

/-- The normalized estimate in terms of a real-valued metric. -/
theorem normalized_partialSum_abs_sub_le (q : I → X → ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i x, 0 ≤ q i x) (hLip : ∀ i, LipschitzWith 1 (q i))
    (W : Finset I) {m : ℕ} (x y : X)
    (htotalx : c ≤ weightTotal q x) (htotaly : c ≤ weightTotal q y)
    (hx : (activeWeights q x).card ≤ m) (hy : (activeWeights q y).card ≤ m) :
    |(∑ i ∈ W, normalizedWeight q i x) - (∑ i ∈ W, normalizedWeight q i y)| ≤
      (4 * (m : ℝ) / c) * dist x y := by
  apply normalized_partialSum_abs_sub_le_of_bound q hc hq W x y dist_nonneg _
    htotalx htotaly hx hy
  intro i
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (hLip i).dist_le_mul x y

end Metric

section EMetric

variable [PseudoEMetricSpace X]

/-- Every normalized partial sum has one uniform Lipschitz bound determined
by overlap and the lower bound for the full total. -/
theorem normalized_partialSum_lipschitz (q : I → X → ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i x, 0 ≤ q i x) (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : ∀ i, LipschitzWith 1 (q i)) {m : ℕ}
    (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (W : Finset I) :
    LipschitzWith ⟨4 * (m : ℝ) / c, by positivity⟩
      (fun x => ∑ i ∈ W, normalizedWeight q i x) := by
  intro x y
  have hm : 0 < m := (Finset.card_pos.mpr
    (activeWeights_nonempty q x (hc.trans_le (htotal x)))).trans_le (hoverlap x)
  have hK : 0 < 4 * (m : ℝ) / c := by positivity
  by_cases hxy : edist x y = ⊤
  · have hne : (⟨4 * (m : ℝ) / c, by positivity⟩ : NNReal) ≠ 0 := by
      exact ne_of_gt hK
    simp only [hxy, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hne), le_top]
  · have hbound : ∀ i, |q i x - q i y| ≤ (edist x y).toReal := by
      intro i
      apply (ENNReal.ofReal_le_iff_le_toReal hxy).mp
      simpa only [edist_dist, Real.dist_eq, ENNReal.coe_one, one_mul] using
        (hLip i).edist_le_mul x y
    have h := normalized_partialSum_abs_sub_le_of_bound q hc hq W x y
      ENNReal.toReal_nonneg hbound (htotal x) (htotal y) (hoverlap x) (hoverlap y)
    rw [edist_dist, Real.dist_eq]
    calc
      _ ≤ ENNReal.ofReal ((4 * (m : ℝ) / c) * (edist x y).toReal) :=
        ENNReal.ofReal_le_ofReal h
      _ = _ := by
        rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_toReal hxy]
        congr 1
        exact ENNReal.ofReal_eq_coe_nnreal hK.le

theorem normalizedWeight_lipschitz (q : I → X → ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i x, 0 ≤ q i x) (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : ∀ i, LipschitzWith 1 (q i)) {m : ℕ}
    (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (i : I) :
    LipschitzWith ⟨4 * (m : ℝ) / c, by positivity⟩ (normalizedWeight q i) := by
  classical
  simpa using normalized_partialSum_lipschitz q hc hq htotal hLip hoverlap {i}

theorem normalizedWeight_continuous (q : I → X → ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i x, 0 ≤ q i x) (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : ∀ i, LipschitzWith 1 (q i)) {m : ℕ}
    (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (i : I) :
    Continuous (normalizedWeight q i) :=
  (normalizedWeight_lipschitz q hc hq htotal hLip hoverlap i).continuous

end EMetric
end ExtendibilityPaper.Geometry
