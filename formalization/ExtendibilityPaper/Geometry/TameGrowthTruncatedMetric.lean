import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# A finite source metric without a connectedness assumption

The intrinsic Riemannian distance can be infinite between distinct connected
components. Capping it at a positive finite scale gives an ordinary metric,
preserves the source topology exactly, and leaves every smaller distance
unchanged. In particular, this does not identify distinct immersed sheets.
-/

noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal

namespace ExtendibilityPaper.Geometry

variable {X : Type*} [EMetricSpace X]

private theorem truncated_edist_triangle (r : ℝ≥0) (x y z : X) :
    min (r : ℝ≥0∞) (edist x z) ≤ min (r : ℝ≥0∞) (edist x y) +
      min (r : ℝ≥0∞) (edist y z) := by
  calc
    _ ≤ min (r : ℝ≥0∞) (edist x y + edist y z) := min_le_min_left _ (edist_triangle x y z)
    _ ≤ _ := by rw [min_add_distrib]; exact min_le_right _ _

private theorem truncated_edist_nhds (r : ℝ≥0) (hr : 0 < r) (x : X) :
    (𝓝 x).HasBasis (fun c : ℝ≥0∞ ↦ 0 < c)
      (fun c ↦ {y | min (r : ℝ≥0∞) (edist x y) < c}) := by
  constructor
  intro s
  rw [EMetric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨min ε (r : ℝ≥0∞), lt_min hε (by exact_mod_cast hr), ?_⟩
    intro y hy
    apply hsub
    change min (r : ℝ≥0∞) (edist x y) < min ε (r : ℝ≥0∞) at hy
    have hd : edist x y < min ε (r : ℝ≥0∞) := by
      rcases min_lt_iff.mp hy with hbad | hdist
      · exact (not_lt_of_ge (min_le_right ε (r : ℝ≥0∞)) hbad).elim
      · exact hdist
    simpa only [Metric.mem_eball, edist_comm y x] using hd.trans_le (min_le_left ε (r : ℝ≥0∞))
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨ε, hε, ?_⟩
    intro y hy
    apply hsub
    have hd : edist x y < ε := by simpa only [Metric.mem_eball, edist_comm y x] using hy
    exact (min_le_right _ _).trans_lt hd

/-- Capping extended distance preserves the original topology by construction. -/
abbrev truncatedEMetric (r : ℝ≥0) (hr : 0 < r) : EMetricSpace X := by
  let pm := PseudoEMetricSpace.ofEDistOfTopology
      (fun x y : X ↦ min (r : ℝ≥0∞) (edist x y))
      (by intro x; simp) (by intro x y; rw [edist_comm])
      (truncated_edist_triangle r) (truncated_edist_nhds r hr)
  refine { toPseudoEMetricSpace := pm, eq_of_edist_eq_zero := ?_ }
  intro x y hzero
  change min (r : ℝ≥0∞) (edist x y) = 0 at hzero
  by_contra hne
  have hpos : 0 < min (r : ℝ≥0∞) (edist x y) :=
    lt_min (by exact_mod_cast hr) (edist_pos.mpr hne)
  rw [hzero] at hpos
  exact (lt_irrefl _ hpos)

/-- An ordinary metric even when the original intrinsic distance is infinite
between different source components. -/
abbrev truncatedMetric (r : ℝ≥0) (hr : 0 < r) : MetricSpace X := by
  letI := truncatedEMetric (X := X) r hr
  exact EMetricSpace.toMetricSpace (fun x y ↦ by
    change min (r : ℝ≥0∞) _ ≠ ⊤
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))

theorem truncatedMetric_dist (r : ℝ≥0) (hr : 0 < r) (x y : X) :
    @dist X (truncatedMetric (X := X) r hr).toDist x y =
      (min (r : ℝ≥0∞) (edist x y)).toReal := rfl

/-- Every distance below the cap is unchanged. -/
theorem truncatedMetric_dist_of_edist_le (r : ℝ≥0) (hr : 0 < r) (x y : X)
    (hxy : edist x y ≤ r) :
    @dist X (truncatedMetric (X := X) r hr).toDist x y = (edist x y).toReal := by
  rw [truncatedMetric_dist, min_eq_right hxy]

/-- At every radius at most the cap, the ordinary metric ball is exactly
the original intrinsic extended-metric ball. -/
theorem truncatedMetric_dist_lt_iff (r s : ℝ≥0) (hr : 0 < r) (hs : s ≤ r) (x y : X) :
    @dist X (truncatedMetric (X := X) r hr).toDist x y < (s : ℝ) ↔ edist x y < s := by
  rw [truncatedMetric_dist, ← ENNReal.coe_toReal s,
    ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
      ENNReal.coe_ne_top, min_lt_iff]
  exact or_iff_right (not_lt_of_ge (by exact_mod_cast hs))

/-- The construction keeps the source topology definitionally unchanged. -/
theorem truncatedMetric_topology (r : ℝ≥0) (hr : 0 < r) :
    (truncatedMetric (X := X) r hr).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X) := rfl

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.truncatedMetric,
      ``ExtendibilityPaper.Geometry.truncatedMetric_dist_lt_iff,
      ``ExtendibilityPaper.Geometry.truncatedMetric_topology] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
