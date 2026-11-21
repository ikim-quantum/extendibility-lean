import ExtendibilityPaper.Geometry.TameGrowthCoordinateTent
import ExtendibilityPaper.Geometry.TameGrowthNormalizedWeights

/-!
# Finite normalized families of coordinate tents

An intrinsic radius-`s/2` cover by graph centers makes the sum of the actual
coordinate tents at least `s/2`. Their proved source support bound turns a
radius-`2s` center count into an overlap bound. Normalizing then gives a
partition with exact graph-disk support and uniform partial-sum Lipschitz
constant `8m/s`, independently of the total number of centers.
-/

noncomputable section
open Set Finset
open scoped Manifold ContDiff ENNReal NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal}
variable {I : Type*} {r s : ℝ}

/-- The actual zero-extended coordinate tents for a family of source graphs. -/
def coordinateTentFamily (center : I → N)
    (g : ∀ i, f.LocalBoundaryGraph normal (center i) r) (s : ℝ) : I → N → ℝ :=
  fun i => (g i).coordinateTent s

variable [Fintype I]
variable (center : I → N) (g : ∀ i, f.LocalBoundaryGraph normal (center i) r)

omit [Fintype I] in
/-- Every coordinate weight is nonnegative. -/
theorem coordinateFamily_nonneg (hsr : s < r) (i : I) (x : N) :
    0 ≤ coordinateTentFamily center g s i x := (g i).coordinateTent_nonneg hsr x

/-- The active indices are exactly the graph disks containing the point. -/
theorem coordinateFamily_mem_active_iff (hsr : s < r) (i : I) (x : N) :
    i ∈ activeWeights (coordinateTentFamily center g s) x ↔
      x ∈ (g i).map '' Metric.ball (f.projectedBoundary normal (center i) (center i)) s := by
  classical
  change i ∈ Finset.univ.filter (fun i => (g i).coordinateTent s x ≠ 0) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change x ∈ Function.support ((g i).coordinateTent s) ↔ _
  rw [(g i).coordinateTent_support hsr]

variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]

/-- A source cover by half-radius balls supplies the positive normalization
bound using a single tent at each point. -/
theorem coordinateFamily_total_ge_half (hs : 0 < s) (hsr : s < r)
    (hcover : ∀ x : N, ∃ i, f.boundaryEDist x (center i) < ENNReal.ofReal (s / 2)) (x : N) :
    s / 2 ≤ weightTotal (coordinateTentFamily center g s) x := by
  let : EMetricSpace N := f.boundaryEMetricSpace
  obtain ⟨i,hi⟩ := hcover x
  have hi' : f.boundaryEDist (center i) x < ENNReal.ofReal (s / 2) := by
    simpa only [boundaryEDist, edist_comm] using hi
  apply ((g i).half_radius_le_coordinateTent_of_boundaryEDist_lt hs hsr hi').trans
  exact Finset.single_le_sum
    (fun j _ => coordinateFamily_nonneg center g hsr j x) (Finset.mem_univ i)

/-- Active coordinate weights have centers in the intrinsic `2s` ball. -/
theorem coordinateFamily_active_subset_close (hs : 0 < s) (hsr : s < r) (x : N) :
    activeWeights (coordinateTentFamily center g s) x ⊆
      Finset.univ.filter (fun i => f.boundaryEDist x (center i) < ENNReal.ofReal (2 * s)) := by
  classical
  let : EMetricSpace N := f.boundaryEMetricSpace
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ i, ?_⟩
  have hx : x ∈ Function.support ((g i).coordinateTent s) := by
    rw [(g i).coordinateTent_support hsr]
    exact (coordinateFamily_mem_active_iff center g hsr i x).mp hi
  have h := (g i).coordinateTent_support_subset_boundaryBall hs hsr hx
  simpa only [boundaryEDist, edist_comm, Set.mem_ofPred_eq] using h

/-- The geometric center count bounds the actual number of nonzero weights. -/
theorem coordinateFamily_active_card_le (hs : 0 < s) (hsr : s < r) {m : ℕ}
    (hcount : ∀ x : N,
      (Finset.univ.filter (fun i => f.boundaryEDist x (center i) < ENNReal.ofReal (2 * s))).card ≤ m)
    (x : N) : (activeWeights (coordinateTentFamily center g s) x).card ≤ m :=
  (Finset.card_le_card (coordinateFamily_active_subset_close center g hs hsr x)).trans (hcount x)

/-- The normalized tents form an exact partition of unity. -/
theorem coordinateFamily_sum_normalized (hs : 0 < s) (hsr : s < r)
    (hcover : ∀ x : N, ∃ i, f.boundaryEDist x (center i) < ENNReal.ofReal (s / 2)) (x : N) :
    ∑ i, normalizedWeight (coordinateTentFamily center g s) i x = 1 := by
  apply sum_normalizedWeight
  exact (half_pos hs).trans_le (coordinateFamily_total_ge_half center g hs hsr hcover x)

/-- Normalization keeps the precise positive graph disk. -/
theorem coordinateFamily_normalized_pos_iff (hs : 0 < s) (hsr : s < r)
    (hcover : ∀ x : N, ∃ i, f.boundaryEDist x (center i) < ENNReal.ofReal (s / 2))
    (i : I) (x : N) :
    0 < normalizedWeight (coordinateTentFamily center g s) i x ↔
      x ∈ (g i).map '' Metric.ball (f.projectedBoundary normal (center i) (center i)) s := by
  rw [normalizedWeight_pos_iff _ _ _ ((half_pos hs).trans_le
    (coordinateFamily_total_ge_half center g hs hsr hcover x))]
  exact (g i).coordinateTent_pos_iff hsr x

/-- The normalized bump has exactly the same nonzero support as its
coordinate disk, rather than merely a larger source-metric ball. -/
theorem coordinateFamily_support_normalized (hs : 0 < s) (hsr : s < r)
    (hcover : ∀ x : N, ∃ i, f.boundaryEDist x (center i) < ENNReal.ofReal (s / 2)) (i : I) :
    Function.support (normalizedWeight (coordinateTentFamily center g s) i) =
      (g i).map '' Metric.ball (f.projectedBoundary normal (center i) (center i)) s := by
  rw [support_normalizedWeight _ _ (fun x => (half_pos hs).trans_le
    (coordinateFamily_total_ge_half center g hs hsr hcover x))]
  exact (g i).coordinateTent_support hsr

/-- Normalized coordinate tents are nonnegative and at most one. -/
theorem coordinateFamily_normalized_bounds (hs : 0 < s) (hsr : s < r)
    (hcover : ∀ x : N, ∃ i, f.boundaryEDist x (center i) < ENNReal.ofReal (s / 2))
    (i : I) (x : N) :
    0 ≤ normalizedWeight (coordinateTentFamily center g s) i x ∧
      normalizedWeight (coordinateTentFamily center g s) i x ≤ 1 := by
  exact ⟨normalizedWeight_nonneg _ (coordinateFamily_nonneg center g hsr) i x,
    normalizedWeight_le_one _ (coordinateFamily_nonneg center g hsr) i x
      ((half_pos hs).trans_le (coordinateFamily_total_ge_half center g hs hsr hcover x))⟩

/-- Every normalized partial sum has intrinsic source Lipschitz constant
`8m/s`. The overlap bound depends on nearby centers, not the total family size. -/
theorem coordinateFamily_normalized_partialSum_lipschitz
    (hs : 0 < s) (hsr : s < r)
    (hcover : ∀ x : N, ∃ i, f.boundaryEDist x (center i) < ENNReal.ofReal (s / 2))
    {m : ℕ} (hcount : ∀ x : N,
      (Finset.univ.filter (fun i => f.boundaryEDist x (center i) < ENNReal.ofReal (2 * s))).card ≤ m)
    (W : Finset I) :
    letI : EMetricSpace N := f.boundaryEMetricSpace
    LipschitzWith ⟨8 * (m : ℝ) / s, by positivity⟩
      (fun x => ∑ i ∈ W, normalizedWeight (coordinateTentFamily center g s) i x) := by
  let : EMetricSpace N := f.boundaryEMetricSpace
  have h := normalized_partialSum_lipschitz (coordinateTentFamily center g s) (half_pos hs)
    (coordinateFamily_nonneg center g hsr)
    (coordinateFamily_total_ge_half center g hs hsr hcover)
    (fun i => (g i).coordinateTent_lipschitzWith hsr)
    (coordinateFamily_active_card_le center g hs hsr hcount) W
  have hconstant : (⟨4 * (m : ℝ) / (s / 2), by positivity⟩ : ℝ≥0) =
      ⟨8 * (m : ℝ) / s, by positivity⟩ := by
    ext
    dsimp
    ring
  rwa [hconstant] at h

/-- Each normalized coordinate bump has the same quantitative Lipschitz
bound as all partial sums. -/
theorem coordinateFamily_normalized_lipschitz
    (hs : 0 < s) (hsr : s < r)
    (hcover : ∀ x : N, ∃ i, f.boundaryEDist x (center i) < ENNReal.ofReal (s / 2))
    {m : ℕ} (hcount : ∀ x : N,
      (Finset.univ.filter (fun i => f.boundaryEDist x (center i) < ENNReal.ofReal (2 * s))).card ≤ m)
    (i : I) :
    letI : EMetricSpace N := f.boundaryEMetricSpace
    LipschitzWith ⟨8 * (m : ℝ) / s, by positivity⟩
      (normalizedWeight (coordinateTentFamily center g s) i) := by
  classical
  simpa using coordinateFamily_normalized_partialSum_lipschitz center g hs hsr hcover hcount {i}

/-- The normalized bump is continuous in the original boundary topology. -/
theorem coordinateFamily_normalized_continuous
    (hs : 0 < s) (hsr : s < r)
    (hcover : ∀ x : N, ∃ i, f.boundaryEDist x (center i) < ENNReal.ofReal (s / 2))
    {m : ℕ} (hcount : ∀ x : N,
      (Finset.univ.filter (fun i => f.boundaryEDist x (center i) < ENNReal.ofReal (2 * s))).card ≤ m)
    (i : I) : Continuous (normalizedWeight (coordinateTentFamily center g s) i) := by
  let : EMetricSpace N := f.boundaryEMetricSpace
  exact (coordinateFamily_normalized_lipschitz center g hs hsr hcover hcount i).continuous

/-- Exact preservation of support also preserves compact support. -/
theorem coordinateFamily_normalized_hasCompactSupport
    (hs : 0 < s) (hsr : s < r)
    (hcover : ∀ x : N, ∃ i, f.boundaryEDist x (center i) < ENNReal.ofReal (s / 2))
    (i : I) : HasCompactSupport (normalizedWeight (coordinateTentFamily center g s) i) := by
  have heq := support_normalizedWeight (coordinateTentFamily center g s) i
    (fun x => (half_pos hs).trans_le (coordinateFamily_total_ge_half center g hs hsr hcover x))
  change IsCompact (closure (Function.support (normalizedWeight (coordinateTentFamily center g s) i)))
  rw [heq]
  exact (g i).coordinateTent_hasCompactSupport hsr

end ExtendibilityPaper.Geometry.ImmersedRegion
