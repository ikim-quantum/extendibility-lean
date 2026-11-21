import ExtendibilityPaper.Geometry.TameGrowthSchedule
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Quantitative distance buffers for Lipschitz subgraphs

The product carries its standard maximum metric. A height function with
Lipschitz constant `K` has vertical residual `t - h x` with Lipschitz constant
`K + 1`. Consequently a vertical buffer `(K + 1) * r` absorbs a metric
thickening of radius `r`. Local inverse Lipschitz estimates for a chart
transport these concrete buffers to its image.
-/

noncomputable section

open scoped NNReal

namespace ExtendibilityPaper.Geometry.TameGrowth

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Signed vertical displacement above the graph of a height function. -/
def graphResidual (h : X → ℝ) (p : X × ℝ) : ℝ := p.2 - h p.1

/-- The vertical residual of a `K`-Lipschitz graph is `(K + 1)`-Lipschitz
for the maximum metric on the product. -/
theorem graphResidual_abs_sub_le {h : X → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) (p q : X × ℝ) :
    |graphResidual h p - graphResidual h q| ≤ ((K : ℝ) + 1) * dist p q := by
  have hfst : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have hsnd : |p.2 - q.2| ≤ dist p q := le_max_right _ _
  have hheight : |h p.1 - h q.1| ≤ (K : ℝ) * dist p q :=
    (hh.dist_le_mul p.1 q.1).trans (mul_le_mul_of_nonneg_left hfst K.coe_nonneg)
  calc
    _ = |(p.2 - q.2) - (h p.1 - h q.1)| := by congr 1; unfold graphResidual; ring
    _ ≤ |p.2 - q.2| + |h p.1 - h q.1| := abs_sub _ _
    _ ≤ dist p q + (K : ℝ) * dist p q := add_le_add hsnd hheight
    _ = _ := by ring

theorem graphResidual_lipschitz {h : X → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) : LipschitzWith (K + 1) (graphResidual h) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  exact graphResidual_abs_sub_le hh p q

/-- Moving a point a distance at most `r` raises its residual by at most
`(K + 1) * r`. -/
theorem graphResidual_le_add_of_dist_le {h : X → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) {p q : X × ℝ} {r : ℝ} (hpq : dist p q ≤ r) :
    graphResidual h p ≤ graphResidual h q + ((K : ℝ) + 1) * r := by
  have h := (le_abs_self (graphResidual h p - graphResidual h q)).trans
    (graphResidual_abs_sub_le hh p q)
  have hb := mul_le_mul_of_nonneg_left hpq (by positivity : 0 ≤ (K : ℝ) + 1)
  linarith

theorem height_le_of_mem_subgraph_of_dist_le {h : X → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) {p q : X × ℝ} {r : ℝ}
    (hq : q ∈ subgraph h) (hpq : dist p q ≤ r) :
    p.2 ≤ h p.1 + ((K : ℝ) + 1) * r := by
  have htransfer := graphResidual_le_add_of_dist_le hh hpq
  change q.2 ≤ h q.1 at hq
  unfold graphResidual at htransfer
  linarith

/-- Thickening a subgraph by radius `r` lies below its buffered height. -/
theorem thickening_subgraph_subset {h : X → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) (r : ℝ) :
    Metric.thickening r (subgraph h) ⊆
      subgraph (fun x ↦ h x + ((K : ℝ) + 1) * r) := by
  intro p hp
  obtain ⟨q, hq, hpq⟩ := Metric.mem_thickening_iff.mp hp
  exact height_le_of_mem_subgraph_of_dist_le hh hq hpq.le

/-- A downward buffer absorbs a radius-`r` thickening. -/
theorem thickening_lowered_subgraph_subset {h : X → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) (r : ℝ) :
    Metric.thickening r (subgraph (fun x ↦ h x - ((K : ℝ) + 1) * r)) ⊆
      subgraph h := by
  intro p hp
  obtain ⟨q, hq, hpq⟩ := Metric.mem_thickening_iff.mp hp
  have htransfer := graphResidual_le_add_of_dist_le hh hpq.le
  change q.2 ≤ h q.1 - ((K : ℝ) + 1) * r at hq
  change p.2 ≤ h p.1
  unfold graphResidual at htransfer
  linarith

/-- The manuscript's two-radius buffer is sufficient for slope at most one. -/
theorem thickening_lowered_subgraph_subset_of_slope_one {h : X → ℝ}
    (hh : LipschitzWith 1 h) (r : ℝ) :
    Metric.thickening r (subgraph (fun x ↦ h x - 2 * r)) ⊆ subgraph h := by
  convert thickening_lowered_subgraph_subset hh r using 1 <;> norm_num

/-- Lower and upper buffered subgraphs have a quantitative pairwise gap. -/
theorem buffer_le_mul_dist {h : X → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) {p q : X × ℝ} {buffer : ℝ}
    (hp : p.2 ≤ h p.1) (hq : h q.1 + buffer ≤ q.2) :
    buffer ≤ ((K : ℝ) + 1) * dist p q := by
  have h := (le_abs_self (graphResidual h q - graphResidual h p)).trans
    (graphResidual_abs_sub_le hh q p)
  rw [dist_comm q p] at h
  unfold graphResidual at h
  linarith

/-- A vertical buffer at least `(K + 1) * r` forces distance at least `r`. -/
theorem dist_ge_of_vertical_buffer {h : X → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) {p q : X × ℝ} {buffer r : ℝ}
    (hp : p.2 ≤ h p.1) (hq : h q.1 + buffer ≤ q.2)
    (hbuffer : ((K : ℝ) + 1) * r ≤ buffer) : r ≤ dist p q := by
  have h := hbuffer.trans (buffer_le_mul_dist hh hp hq)
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (K : ℝ) + 1)).mp h

/-- In particular, the original graph and its vertical translate are separated. -/
theorem graph_translate_dist_ge {h : X → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) (x y : X) {buffer r : ℝ}
    (hbuffer : ((K : ℝ) + 1) * r ≤ buffer) :
    r ≤ dist (x, h x) (y, h y + buffer) :=
  dist_ge_of_vertical_buffer hh le_rfl le_rfl hbuffer

/-- Local chart transport needs only the inverse distance estimate on its
actual source; no global invertibility or assumed gate is required. -/
theorem buffer_le_mul_dist_chart {h : X → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) {F : X × ℝ → Y} {S : Set (X × ℝ)} {L : ℝ}
    (hF : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ L * dist (F p) (F q))
    {p q : X × ℝ} (hpS : p ∈ S) (hqS : q ∈ S) {buffer : ℝ}
    (hp : p.2 ≤ h p.1) (hq : h q.1 + buffer ≤ q.2) :
    buffer ≤ (((K : ℝ) + 1) * L) * dist (F p) (F q) := by
  calc
    _ ≤ ((K : ℝ) + 1) * dist p q := buffer_le_mul_dist hh hp hq
    _ ≤ ((K : ℝ) + 1) * (L * dist (F p) (F q)) :=
      mul_le_mul_of_nonneg_left (hF p hpS q hqS) (by positivity)
    _ = _ := by ring

theorem dist_ge_of_vertical_buffer_chart {h : X → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) {F : X × ℝ → Y} {S : Set (X × ℝ)}
    {L : ℝ} (hL : 0 < L)
    (hF : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ L * dist (F p) (F q))
    {p q : X × ℝ} (hpS : p ∈ S) (hqS : q ∈ S) {buffer r : ℝ}
    (hp : p.2 ≤ h p.1) (hq : h q.1 + buffer ≤ q.2)
    (hbuffer : (((K : ℝ) + 1) * L) * r ≤ buffer) :
    r ≤ dist (F p) (F q) := by
  have h := hbuffer.trans (buffer_le_mul_dist_chart hh hF hpS hqS hp hq)
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < ((K : ℝ) + 1) * L)).mp h

/-- Ambient thickening of a lowered subgraph pulls back into the original
subgraph, provided both points lie in the chart's controlled source. -/
theorem thickening_lowered_subgraph_chart_subset {h : X → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) {F : X × ℝ → Y} {S : Set (X × ℝ)}
    {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ L * dist (F p) (F q)) (r : ℝ) :
    S ∩ F ⁻¹' Metric.thickening r
        (F '' (S ∩ subgraph (fun x ↦ h x - (((K : ℝ) + 1) * L) * r))) ⊆
      subgraph h := by
  intro p hp
  obtain ⟨z, hz, hpz⟩ := Metric.mem_thickening_iff.mp hp.2
  obtain ⟨q, ⟨hqS, hq⟩, rfl⟩ := hz
  have hpq : dist p q ≤ L * r :=
    (hF p hp.1 q hqS).trans (mul_le_mul_of_nonneg_left hpz.le hL)
  have htransfer := graphResidual_le_add_of_dist_le hh hpq
  change q.2 ≤ h q.1 - (((K : ℝ) + 1) * L) * r at hq
  change p.2 ≤ h p.1
  unfold graphResidual at htransfer
  nlinarith

/-- A global antilipschitz chart supplies the required lower distance bound. -/
theorem dist_ge_of_vertical_buffer_antilipschitz {h : X → ℝ} {K L : ℝ≥0}
    (hh : LipschitzWith K h) {F : X × ℝ → Y} (hF : AntilipschitzWith L F)
    (hL : 0 < L) {p q : X × ℝ} {buffer r : ℝ}
    (hp : p.2 ≤ h p.1) (hq : h q.1 + buffer ≤ q.2)
    (hbuffer : (((K : ℝ) + 1) * L) * r ≤ buffer) :
    r ≤ dist (F p) (F q) := by
  apply dist_ge_of_vertical_buffer_chart hh (S := Set.univ)
    (show 0 < (L : ℝ) from hL) (fun a _ b _ ↦ hF.le_mul_dist a b)
    (Set.mem_univ p) (Set.mem_univ q) hp hq hbuffer

end ExtendibilityPaper.Geometry.TameGrowth
