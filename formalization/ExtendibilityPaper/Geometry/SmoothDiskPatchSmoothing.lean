import ExtendibilityPaper.Geometry.QuarterNeighborhoodSmoothing
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches
import ExtendibilityPaper.Geometry.SmoothDiskWitnessDomains

/-!
# Constructive smoothing of the two actual embedded hemisphere neighborhoods

The input is the raw smooth disk, its tame boundary, and equator reach.
Hemisphere reach is derived, and the smoothing radius is the literal
`a/4096`, chosen before all microscopic data. The resulting compact regions
have actual regular boundaries of reach `a/512`. The selected half-scale
readouts retain their entire closed `2r` buffers when `16r ≤ a`.
-/

noncomputable section
open Set Metric MeasureTheory Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

theorem lowerPatch_nonempty : (F.lowerPatch i).Nonempty := by
  let n : RoundBall.Boundary d := ⟨-EuclideanSpace.single i 1, by simp⟩
  refine ⟨F.boundaryMap n, n, ?_, rfl⟩
  simp [RoundBall.lowerHemisphere, n]

theorem upperPatch_nonempty : (F.upperPatch i).Nonempty := by
  let n : RoundBall.Boundary d := ⟨EuclideanSpace.single i 1, by simp⟩
  refine ⟨F.boundaryMap n, n, ?_, rfl⟩
  simp [RoundBall.upperHemisphere, n]

def smoothedLowerNeighborhood (a : ℝ) (ha : 0 < a) : Set (Ambient d) :=
  QuarterNeighborhood.region (F.lowerPatch i) a ha

def smoothedUpperNeighborhood (a : ℝ) (ha : 0 < a) : Set (Ambient d) :=
  QuarterNeighborhood.region (F.upperPatch i) a ha

theorem isCompact_smoothedLowerNeighborhood (a : ℝ) (ha : 0 < a) :
    IsCompact (F.smoothedLowerNeighborhood i a ha) :=
  QuarterNeighborhood.isCompact_region (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) a ha

theorem isCompact_smoothedUpperNeighborhood (a : ℝ) (ha : 0 < a) :
    IsCompact (F.smoothedUpperNeighborhood i a ha) :=
  QuarterNeighborhood.isCompact_region (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) a ha

variable {R a : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/2)

include htame hΓ haR in
theorem smoothedLowerNeighborhood_frontier_reach :
    HasReach (frontier (F.smoothedLowerNeighborhood i a ha)) (a/512) :=
  QuarterNeighborhood.frontier_reach (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) ha haR (F.lowerPatch_nonempty i)

include htame hΓ haR in
theorem smoothedUpperNeighborhood_frontier_reach :
    HasReach (frontier (F.smoothedUpperNeighborhood i a ha)) (a/512) :=
  QuarterNeighborhood.frontier_reach (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) ha haR (F.upperPatch_nonempty i)

def lowerPatch_smoothingHomeomorph :
    {x : Ambient d | infDist x (F.lowerPatch i) = a/4} ≃ₜ
      frontier (F.smoothedLowerNeighborhood i a ha) :=
  QuarterNeighborhood.frontierHomeomorph (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) ha haR

def upperPatch_smoothingHomeomorph :
    {x : Ambient d | infDist x (F.upperPatch i) = a/4} ≃ₜ
      frontier (F.smoothedUpperNeighborhood i a ha) :=
  QuarterNeighborhood.frontierHomeomorph (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) ha haR

omit htame hΓ haR in
/-- The lower-side readout excludes the upper smoothed neighborhood with
its full ambient closed buffer, including points outside the chosen outer ball. -/
theorem upperComplement_buffer_disjoint_smoothed {X0 : Set (Ambient d)} (hX : IsCompact X0)
    {r : ℝ} (hr : 0 ≤ r) (hra : 16*r ≤ a) :
    Disjoint (cthickening (2*r) (F.upperComplement i X0 (a/2)))
      (F.smoothedUpperNeighborhood i a ha) := by
  exact QuarterNeighborhood.readout_buffer_disjoint ha (F.upperPatch_nonempty i)
    (F.isCompact_upperComplement i X0 (a/2) hX) (fun _ hx => hx.2) hr hra

omit htame hΓ haR in
theorem lowerComplement_buffer_disjoint_smoothed {X0 : Set (Ambient d)} (hX : IsCompact X0)
    {r : ℝ} (hr : 0 ≤ r) (hra : 16*r ≤ a) :
    Disjoint (cthickening (2*r) (F.lowerComplement i X0 (a/2)))
      (F.smoothedLowerNeighborhood i a ha) := by
  exact QuarterNeighborhood.readout_buffer_disjoint ha (F.lowerPatch_nonempty i)
    (F.isCompact_lowerComplement i X0 (a/2) hX) (fun _ hx => hx.2) hr hra

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatch_nonempty,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatch_nonempty,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_smoothedLowerNeighborhood,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_smoothedUpperNeighborhood,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerNeighborhood_frontier_reach,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperNeighborhood_frontier_reach,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatch_smoothingHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatch_smoothingHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperComplement_buffer_disjoint_smoothed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerComplement_buffer_disjoint_smoothed] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
