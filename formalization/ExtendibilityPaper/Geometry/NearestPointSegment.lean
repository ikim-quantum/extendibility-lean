import ExtendibilityPaper.Geometry.NearestPointContinuity
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-!
# Nearest points along the backward segment

If a point of a set minimizes distance from an ambient point, it continues
to minimize distance at every point of the segment joining them. This is a
triangle-inequality fact, requiring neither reach nor compactness.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set E} {p y : E} {c : ℝ}

/-- Distance to the initial endpoint scales linearly along its ray. -/
theorem segment_dist (hc : 0 ≤ c) :
    dist (p + c • (y - p)) p = c * dist y p := by
  have heq : p + c • (y - p) - p = c • (y - p) := by abel
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
    dist_eq_norm]

/-- The remaining distance to the final endpoint of the segment. -/
theorem dist_segment (hc : c ≤ 1) :
    dist y (p + c • (y - p)) = (1 - c) * dist y p := by
  have heq : y - (p + c • (y - p)) = (1 - c) • (y - p) := by module
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hc), dist_eq_norm]

/-- A minimizer remains a minimizer all along the segment towards it. No
existence or uniqueness of other minimizers is required. -/
theorem segment_dist_le
    (hmin : ∀ q ∈ S, dist y p ≤ dist y q) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (q : E) (hq : q ∈ S) :
    dist (p + c • (y - p)) p ≤ dist (p + c • (y - p)) q := by
  have ht := dist_triangle y (p + c • (y - p)) q
  rw [dist_segment hc1] at ht
  rw [segment_dist hc0]
  linarith [hmin q hq]

/-- Exact distance to an arbitrary set along a segment towards one of its
distance minimizers. -/
theorem infDist_segment (hp : p ∈ S)
    (hmin : ∀ q ∈ S, dist y p ≤ dist y q) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    infDist (p + c • (y - p)) S = c * dist y p := by
  apply le_antisymm
  · exact (infDist_le_dist_of_mem hp).trans_eq (segment_dist hc0)
  · apply (le_infDist ⟨p, hp⟩).mpr
    intro q hq
    exact (segment_dist hc0).symm.trans_le (segment_dist_le hmin hc0 hc1 q hq)

/-- Equality with `infDist` is preserved when moving back towards the
chosen nearest point. This form directly feeds nearest-point arguments. -/
theorem segment_dist_eq_infDist (hp : p ∈ S)
    (hyd : dist y p = infDist y S) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    dist (p + c • (y - p)) p = infDist (p + c • (y - p)) S := by
  have hmin : ∀ q ∈ S, dist y p ≤ dist y q :=
    fun _ hq => hyd.trans_le (infDist_le_dist_of_mem hq)
  exact (segment_dist hc0).trans (infDist_segment hp hmin hc0 hc1).symm

/-- The exact linear distance formula also follows from the usual
`dist = infDist` formulation of being a nearest point. -/
theorem infDist_segment_of_eq (hp : p ∈ S)
    (hyd : dist y p = infDist y S) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    infDist (p + c • (y - p)) S = c * dist y p :=
  infDist_segment hp (fun _ hq => hyd.trans_le (infDist_le_dist_of_mem hq)) hc0 hc1

end ExtendibilityPaper.Geometry.NearestPoint

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [MetricSpace E] {S : Set E}

/-- At a point with a unique nearest point, the canonical compact-set
choice equals any point that realizes the minimum. -/
theorem map_eq_of_existsUnique (hS : IsCompact S) (R : ℝ)
    (x : thickening R S) {p : E} (hp : p ∈ S)
    (hpd : dist x.val p = infDist x.val S)
    (hunique : ∃! q : E, q ∈ S ∧ dist x.val q = infDist x.val S) :
    (map hS R x).val = p := by
  obtain ⟨q, _, hq⟩ := hunique
  exact (hq _ ⟨(map hS R x).property, map_dist hS R x⟩).trans (hq p ⟨hp,hpd⟩).symm

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.segment_dist,
      ``ExtendibilityPaper.Geometry.NearestPoint.dist_segment,
      ``ExtendibilityPaper.Geometry.NearestPoint.segment_dist_le,
      ``ExtendibilityPaper.Geometry.NearestPoint.infDist_segment,
      ``ExtendibilityPaper.Geometry.NearestPoint.segment_dist_eq_infDist,
      ``ExtendibilityPaper.Geometry.NearestPoint.infDist_segment_of_eq,
      ``ExtendibilityPaper.Geometry.NearestPoint.map_eq_of_existsUnique] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
