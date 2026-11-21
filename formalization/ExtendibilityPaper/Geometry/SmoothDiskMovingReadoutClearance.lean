import ExtendibilityPaper.Geometry.CompactMotionClearance
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHost
import ExtendibilityPaper.Geometry.WorkingCollarMetricBuffer

/-!
# Uniform physical clearance for the actual moving readouts

The half-scale smoothed readout avoids the actual regular quarter-scale
hole by the proved neighborhood sandwiches.  Moving both by the same
ambient injection preserves a positive clearance uniformly on a compact
parameter set.  The two copies may use different motions; no global
injectivity of the doubled physical host is assumed.

This proves the inner-hole clearance for the whole completed readout.
Identification of the common outer attachment remains a separate source
gluing obligation, rather than a hidden conclusion of a distance estimate.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a L : ℝ} (ha : 0<a)

theorem halfUpperReadout_disjoint_regularQuarterHole :
    Disjoint (F.smoothedUpperComplement i (closedBall F.outerBallCenter L)
      (2*a) (by positivity)) (F.regularCompatibleUpperHole i (a/4) (by positivity)) := by
  apply disjoint_left.mpr
  intro z hz hhole
  apply QuarterNeighborhood.exterior_avoids_inner_thickening (2*a) (by positivity) hz.2
  apply thickening_mono (show 3*a/8 ≤ (2*a)/4-(2*a)/4096 by linarith) _
  exact F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha hhole

theorem halfLowerReadout_disjoint_regularQuarterHole :
    Disjoint (F.smoothedLowerComplement i (closedBall F.outerBallCenter L)
      (2*a) (by positivity)) (F.regularCompatibleLowerHole i (a/4) (by positivity)) := by
  apply disjoint_left.mpr
  intro z hz hhole
  apply QuarterNeighborhood.exterior_avoids_inner_thickening (2*a) (by positivity) hz.2
  apply thickening_mono (show 3*a/8 ≤ (2*a)/4-(2*a)/4096 by linarith) _
  exact F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha hhole

/-- Both actual native readouts retain one common positive closed buffer
from their corresponding moved host holes for the entire compact motion.
All geometric clearance premises have been discharged. -/
theorem exists_uniform_moving_readout_clearance
    {P : Type*} [TopologicalSpace P] {T : Set P} (hT : IsCompact T)
    (upper lower : P → Ambient d → Ambient d)
    (hu : Continuous (fun z : P × Ambient d => upper z.1 z.2))
    (hl : Continuous (fun z : P × Ambient d => lower z.1 z.2))
    (hui : ∀ p ∈ T, Function.Injective (upper p))
    (hli : ∀ p ∈ T, Function.Injective (lower p)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ p∈T,
      Disjoint (cthickening δ (upper p '' F.smoothedUpperComplement i
        (closedBall F.outerBallCenter L) (2*a) (by positivity)))
        (cthickening δ (upper p '' F.regularCompatibleUpperHole i (a/4) (by positivity))) ∧
      Disjoint (cthickening δ (lower p '' F.smoothedLowerComplement i
        (closedBall F.outerBallCenter L) (2*a) (by positivity)))
        (cthickening δ (lower p '' F.regularCompatibleLowerHole i (a/4) (by positivity))) := by
  obtain ⟨δu,hδu,hU⟩ := CompactMotion.exists_uniform_disjoint_cthickenings hT
    ((isCompact_closedBall F.outerBallCenter L).diff isOpen_interior)
    (F.isCompact_regularCompatibleUpperHole i (w := a/4) (by positivity))
    (F.halfUpperReadout_disjoint_regularQuarterHole i ha) upper hu hui
  obtain ⟨δl,hδl,hL⟩ := CompactMotion.exists_uniform_disjoint_cthickenings hT
    ((isCompact_closedBall F.outerBallCenter L).diff isOpen_interior)
    (F.isCompact_regularCompatibleLowerHole i (w := a/4) (by positivity))
    (F.halfLowerReadout_disjoint_regularQuarterHole i ha) lower hl hli
  refine ⟨min δu δl,lt_min hδu hδl,?_⟩
  intro p hp
  exact ⟨(hU p hp).mono (cthickening_mono (min_le_left _ _) _)
      (cthickening_mono (min_le_left _ _) _),
    (hL p hp).mono (cthickening_mono (min_le_right _ _) _)
      (cthickening_mono (min_le_right _ _) _)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``halfUpperReadout_disjoint_regularQuarterHole,
      ``halfLowerReadout_disjoint_regularQuarterHole,
      ``exists_uniform_moving_readout_clearance] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
