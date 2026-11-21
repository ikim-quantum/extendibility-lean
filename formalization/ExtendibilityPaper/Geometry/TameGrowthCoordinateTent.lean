import ExtendibilityPaper.Geometry.TameGrowthGraphContainment

/-!
# Coordinate tents on actual boundary graph disks

The radial tent on a tangent disk is transported to its embedded source
graph and extended by zero. The graph-disk margin theorem proves the
inside-to-outside Lipschitz estimate. Thus these are actual globally
continuous source bumps with explicit values, support and lower bounds.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {r s : ℝ}

namespace LocalBoundaryGraph

/-- A radial coordinate tent on a graph disk, extended by zero on the rest
of the source boundary. -/
def coordinateTent (g : f.LocalBoundaryGraph normal y r) (s : ℝ) (x : N) : ℝ := by
  classical
  exact if x ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s then
    s - dist (f.projectedBoundary normal y x) (f.projectedBoundary normal y y) else 0

@[simp]
theorem coordinateTent_of_mem (g : f.LocalBoundaryGraph normal y r) {x : N}
    (hx : x ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s) :
    g.coordinateTent s x =
      s - dist (f.projectedBoundary normal y x) (f.projectedBoundary normal y y) := by
  simp only [coordinateTent, ite_eq_left hx]

@[simp]
theorem coordinateTent_of_notMem (g : f.LocalBoundaryGraph normal y r) {x : N}
    (hx : x ∉ g.map '' Metric.ball (f.projectedBoundary normal y y) s) :
    g.coordinateTent s x = 0 := by
  simp only [coordinateTent, ite_eq_right hx]

/-- Positivity holds exactly on the selected source graph disk. -/
theorem coordinateTent_pos_iff (g : f.LocalBoundaryGraph normal y r) (hsr : s < r) (x : N) :
    0 < g.coordinateTent s x ↔ x ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s := by
  constructor
  · intro h
    by_contra hx
    rw [g.coordinateTent_of_notMem hx] at h
    exact lt_irrefl _ h
  · rintro ⟨v,hv,rfl⟩
    rw [g.coordinateTent_of_mem ⟨v,hv,rfl⟩,
      g.projection v ((Metric.ball_subset_ball hsr.le) hv)]
    exact sub_pos.mpr hv

/-- Coordinate tents are everywhere nonnegative. -/
theorem coordinateTent_nonneg (g : f.LocalBoundaryGraph normal y r) (hsr : s < r) (x : N) :
    0 ≤ g.coordinateTent s x := by
  by_cases hx : x ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s
  · exact ((g.coordinateTent_pos_iff hsr x).mpr hx).le
  · rw [g.coordinateTent_of_notMem hx]

/-- The height is at most the disk radius. -/
theorem coordinateTent_le (g : f.LocalBoundaryGraph normal y r) (hs : 0 ≤ s) (x : N) :
    g.coordinateTent s x ≤ s := by
  by_cases hx : x ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s
  · rw [g.coordinateTent_of_mem hx]
    exact sub_le_self _ dist_nonneg
  · rw [g.coordinateTent_of_notMem hx]
    exact hs

/-- On the whole graph, the source bump is exactly the ordinary radial tent. -/
theorem coordinateTent_map (g : f.LocalBoundaryGraph normal y r) (hsr : s < r)
    {v : normalHyperplane (normal.map y)}
    (hv : v ∈ Metric.ball (f.projectedBoundary normal y y) r) :
    g.coordinateTent s (g.map v) = max 0 (s - dist v (f.projectedBoundary normal y y)) := by
  by_cases hvs : v ∈ Metric.ball (f.projectedBoundary normal y y) s
  · rw [g.coordinateTent_of_mem ⟨v,hvs,rfl⟩, g.projection v hv]
    exact (max_eq_right (sub_nonneg.mpr hvs.le)).symm
  · have hnot : g.map v ∉ g.map '' Metric.ball (f.projectedBoundary normal y y) s := by
      rintro ⟨w,hw,heq⟩
      have hp := congrArg (f.projectedBoundary normal y) heq
      rw [g.projection w ((Metric.ball_subset_ball hsr.le) hw), g.projection v hv] at hp
      exact hvs (hp ▸ hw)
    rw [g.coordinateTent_of_notMem hnot]
    exact (max_eq_left (sub_nonpos.mpr (le_of_not_gt hvs))).symm

/-- The radial graph sphere is a zero set of the bump. -/
theorem coordinateTent_map_eq_zero_of_dist_eq (g : f.LocalBoundaryGraph normal y r)
    (hsr : s < r) {v : normalHyperplane (normal.map y)}
    (hv : dist v (f.projectedBoundary normal y y) = s) :
    g.coordinateTent s (g.map v) = 0 := by
  rw [g.coordinateTent_map hsr (show v ∈ Metric.ball _ r by change dist v _ < r; rwa [hv]),
    hv, sub_self, max_self]

@[simp]
theorem coordinateTent_center (g : f.LocalBoundaryGraph normal y r) (hs : 0 < s) :
    g.coordinateTent s y = s := by
  rw [g.coordinateTent_of_mem ⟨f.projectedBoundary normal y y, Metric.mem_ball_self hs, g.basepoint⟩,
    dist_self, sub_zero]

/-- The nonzero support is exactly the embedded open coordinate disk. -/
theorem coordinateTent_support (g : f.LocalBoundaryGraph normal y r) (hsr : s < r) :
    Function.support (g.coordinateTent s) =
      g.map '' Metric.ball (f.projectedBoundary normal y y) s := by
  ext x
  change g.coordinateTent s x ≠ 0 ↔ _
  rw [← g.coordinateTent_pos_iff hsr x]
  exact ⟨fun h => lt_of_le_of_ne (g.coordinateTent_nonneg hsr x) h.symm, ne_of_gt⟩

variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]

/-- Crossing the edge of the graph disk costs at least the remaining tent
height in intrinsic source distance. -/
theorem coordinateTent_le_boundaryEDist_of_notMem
    (g : f.LocalBoundaryGraph normal y r) (hsr : s < r) {x z : N}
    (hx : x ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s)
    (hz : z ∉ g.map '' Metric.ball (f.projectedBoundary normal y y) s) :
    ENNReal.ofReal (g.coordinateTent s x) ≤ f.boundaryEDist x z := by
  obtain ⟨v,hv,rfl⟩ := hx
  rw [g.coordinateTent_of_mem ⟨v,hv,rfl⟩,
    g.projection v ((Metric.ball_subset_ball hsr.le) hv)]
  exact g.margin_le_boundaryEDist_of_notMem hsr hv hz

/-- The zero extension is one-Lipschitz for the intrinsic extended source
distance. The mixed case uses the proved graph-disk margin estimate. -/
theorem coordinateTent_edist_le (g : f.LocalBoundaryGraph normal y r) (hsr : s < r)
    (x z : N) : edist (g.coordinateTent s x) (g.coordinateTent s z) ≤ f.boundaryEDist x z := by
  let : EMetricSpace N := f.boundaryEMetricSpace
  by_cases hx : x ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s
  · by_cases hz : z ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s
    · rw [g.coordinateTent_of_mem hx, g.coordinateTent_of_mem hz]
      have hdist (a b : ℝ) : dist (s - a) (s - b) = dist a b := by
        rw [Real.dist_eq, Real.dist_eq, show s - a - (s - b) = -(a - b) by ring, abs_neg]
      calc
        _ = ENNReal.ofReal (dist (dist (f.projectedBoundary normal y x)
            (f.projectedBoundary normal y y)) (dist (f.projectedBoundary normal y z)
              (f.projectedBoundary normal y y))) := by rw [edist_dist, hdist]
        _ ≤ edist (f.projectedBoundary normal y x) (f.projectedBoundary normal y z) := by
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (dist_dist_dist_le_left _ _ _)
        _ ≤ _ := f.projectedBoundary_edist_le_boundaryEDist normal y x z
    · rw [g.coordinateTent_of_notMem hz, edist_dist, dist_zero_right,
        Real.norm_of_nonneg (g.coordinateTent_nonneg hsr x)]
      exact g.coordinateTent_le_boundaryEDist_of_notMem hsr hx hz
  · by_cases hz : z ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s
    · rw [g.coordinateTent_of_notMem hx, edist_comm, edist_dist, dist_zero_right,
        Real.norm_of_nonneg (g.coordinateTent_nonneg hsr z)]
      have h := g.coordinateTent_le_boundaryEDist_of_notMem hsr hz hx
      simpa only [boundaryEDist, edist_comm] using h
    · rw [g.coordinateTent_of_notMem hx, g.coordinateTent_of_notMem hz, edist_self]
      exact bot_le

/-- The global Lipschitz form, using the source extended metric constructed
from the immersion. -/
theorem coordinateTent_lipschitzWith (g : f.LocalBoundaryGraph normal y r) (hsr : s < r) :
    letI : EMetricSpace N := f.boundaryEMetricSpace
    LipschitzWith 1 (g.coordinateTent s) := by
  let : EMetricSpace N := f.boundaryEMetricSpace
  intro x z
  simpa only [boundaryEDist, ENNReal.coe_one, one_mul] using g.coordinateTent_edist_le hsr x z

/-- The transported zero-extended coordinate tent is continuous on the whole
source boundary with its original topology. -/
theorem coordinateTent_continuous (g : f.LocalBoundaryGraph normal y r) (hsr : s < r) :
    Continuous (g.coordinateTent s) := by
  let : EMetricSpace N := f.boundaryEMetricSpace
  exact (g.coordinateTent_lipschitzWith hsr).continuous

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- The closed support stays in the image of the closed coordinate disk. -/
theorem coordinateTent_tsupport_subset_image_closedBall
    (g : f.LocalBoundaryGraph normal y r) (hsr : s < r) :
    tsupport (g.coordinateTent s) ⊆
      g.map '' Metric.closedBall (f.projectedBoundary normal y y) s := by
  have hsub : Metric.closedBall (f.projectedBoundary normal y y) s ⊆
      Metric.ball (f.projectedBoundary normal y y) r := fun _ hv => hv.trans_lt hsr
  have hclosed : IsClosed (g.map '' Metric.closedBall (f.projectedBoundary normal y y) s) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (g.smooth.continuousOn.mono hsub)).isClosed
  change closure (Function.support (g.coordinateTent s)) ⊆ _
  rw [g.coordinateTent_support hsr]
  exact closure_minimal (image_mono Metric.ball_subset_closedBall) hclosed

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- The constructed coordinate tent has compact support, even without
compactness of the entire source boundary. -/
theorem coordinateTent_hasCompactSupport
    (g : f.LocalBoundaryGraph normal y r) (hsr : s < r) :
    HasCompactSupport (g.coordinateTent s) := by
  have hsub : Metric.closedBall (f.projectedBoundary normal y y) s ⊆
      Metric.ball (f.projectedBoundary normal y y) r := fun _ hv => hv.trans_lt hsr
  exact ((isCompact_closedBall _ _).image_of_continuousOn
    (g.smooth.continuousOn.mono hsub)).of_isClosed_subset (isClosed_tsupport _)
      (g.coordinateTent_tsupport_subset_image_closedBall hsr)

/-- The nonzero source support lies within intrinsic distance `2s` of the
graph basepoint. -/
theorem coordinateTent_support_subset_boundaryBall (g : f.LocalBoundaryGraph normal y r)
    (hs : 0 < s) (hsr : s < r) :
    Function.support (g.coordinateTent s) ⊆ {x | f.boundaryEDist y x < ENNReal.ofReal (2 * s)} := by
  rw [g.coordinateTent_support hsr]
  rintro x ⟨v,hv,rfl⟩
  have hc : f.projectedBoundary normal y y ∈ Metric.ball (f.projectedBoundary normal y y) r :=
    Metric.mem_ball_self (hs.trans hsr)
  have h := g.boundaryEDist_le_two_mul hc ((Metric.ball_subset_ball hsr.le) hv)
  rw [g.basepoint] at h
  apply h.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * s)).mpr
  rw [← dist_eq_norm]
  exact mul_lt_mul_of_pos_left hv (by norm_num)

/-- The closed support lies in the intrinsic closed ball of radius `2s`. -/
theorem coordinateTent_tsupport_subset_boundaryClosedBall
    (g : f.LocalBoundaryGraph normal y r) (hs : 0 < s) (hsr : s < r) :
    tsupport (g.coordinateTent s) ⊆ {x | f.boundaryEDist y x ≤ ENNReal.ofReal (2 * s)} := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := g.coordinateTent_tsupport_subset_image_closedBall hsr hx
  have hc : f.projectedBoundary normal y y ∈ Metric.ball (f.projectedBoundary normal y y) r :=
    Metric.mem_ball_self (hs.trans hsr)
  have h := g.boundaryEDist_le_two_mul hc (hv.trans_lt hsr)
  rw [g.basepoint] at h
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

/-- Every source point at intrinsic distance less than `s/2` has bump height
at least `s/2`. This gives a concrete positive denominator for normalization. -/
theorem half_radius_le_coordinateTent_of_boundaryEDist_lt
    (g : f.LocalBoundaryGraph normal y r) (hs : 0 < s) (hsr : s < r) {x : N}
    (hx : f.boundaryEDist y x < ENNReal.ofReal (s / 2)) :
    s / 2 ≤ g.coordinateTent s x := by
  have hxs : f.boundaryEDist y x < ENNReal.ofReal s :=
    hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  rw [g.coordinateTent_of_mem (g.mem_image_of_boundaryEDist_lt hs hsr hxs)]
  have hp := (f.projectedBoundary_edist_le_boundaryEDist normal y y x).trans_lt hx
  rw [edist_comm, edist_dist] at hp
  have hd := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < s / 2)).mp hp
  linarith

end LocalBoundaryGraph
end ExtendibilityPaper.Geometry.ImmersedRegion
