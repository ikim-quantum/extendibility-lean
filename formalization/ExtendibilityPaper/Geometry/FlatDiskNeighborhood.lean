import ExtendibilityPaper.Geometry.TameGrowthProjection
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Convex
import Lean.Util.CollectAxioms

/-!
# The actual metric neighborhood of a flat closed disk is a ball

This convex model is the domain for the capped normal-cone parametrization
of a curved hemisphere neighborhood. The closed metric neighborhood itself,
rather than an asserted product, is the source of the homeomorphism.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.FlatDisk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- The closed unit disk in the hyperplane perpendicular to n. -/
def disk (n : E) : Set E := (normalHyperplane n : Set E) ∩ closedBall 0 1

omit [ProperSpace E] in
theorem zero_mem_disk (n : E) : (0 : E) ∈ disk n := by
  constructor
  · exact (normalHyperplane n).zero_mem
  · simp

omit [ProperSpace E] in
theorem isClosed_disk (n : E) : IsClosed (disk n) := by
  have hh : IsClosed (normalHyperplane n : Set E) := by
    have he : (normalHyperplane n : Set E) = {x : E | inner ℝ n x = 0} := by
      ext x
      exact Submodule.mem_orthogonal_singleton_iff_inner_right
    rw [he]
    exact isClosed_eq ((continuous_const (y := n)).inner (𝕜 := ℝ) continuous_id) continuous_const
  exact hh.inter isClosed_closedBall

theorem isCompact_disk (n : E) : IsCompact (disk n) :=
  (isCompact_closedBall (0 : E) 1).of_isClosed_subset (isClosed_disk n) inter_subset_right

omit [ProperSpace E] in
theorem convex_disk (n : E) : Convex ℝ (disk n) :=
  (normalHyperplane n).convex.inter (convex_closedBall _ _)

theorem isCompact_neighborhood (n : E) (a : ℝ) : IsCompact (cthickening a (disk n)) :=
  (isCompact_disk n).cthickening

omit [ProperSpace E] in
theorem convex_neighborhood (n : E) (a : ℝ) : Convex ℝ (cthickening a (disk n)) :=
  (convex_disk n).cthickening a

omit [ProperSpace E] in
theorem interior_neighborhood_nonempty (n : E) {a : ℝ} (ha : 0 < a) :
    (interior (cthickening a (disk n))).Nonempty :=
  ⟨0,thickening_subset_interior_cthickening a _
    (self_subset_thickening ha _ (zero_mem_disk n))⟩

/-- The genuine rounded-cylinder metric neighborhood is homeomorphic to
the closed unit ball of the same Euclidean space. -/
def neighborhoodBallHomeomorph (n : E) {a : ℝ} (ha : 0 < a) :
    cthickening a (disk n) ≃ₜ closedBall (0 : E) 1 := by
  have hc := isCompact_neighborhood n a
  have hex := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_neighborhood n a) (interior_neighborhood_nonempty n ha) hc.isBounded
  let h := hex.choose
  have himage : h '' cthickening a (disk n) = closedBall (0 : E) 1 :=
    (congrArg (fun T : Set E => h '' T) hc.isClosed.closure_eq.symm).trans hex.choose_spec.2.1
  exact (h.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr himage)

end ExtendibilityPaper.Geometry.FlatDisk

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.FlatDisk.disk,
      ``ExtendibilityPaper.Geometry.FlatDisk.zero_mem_disk,
      ``ExtendibilityPaper.Geometry.FlatDisk.isClosed_disk,
      ``ExtendibilityPaper.Geometry.FlatDisk.isCompact_disk,
      ``ExtendibilityPaper.Geometry.FlatDisk.convex_disk,
      ``ExtendibilityPaper.Geometry.FlatDisk.isCompact_neighborhood,
      ``ExtendibilityPaper.Geometry.FlatDisk.convex_neighborhood,
      ``ExtendibilityPaper.Geometry.FlatDisk.interior_neighborhood_nonempty,
      ``ExtendibilityPaper.Geometry.FlatDisk.neighborhoodBallHomeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
