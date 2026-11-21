import ExtendibilityPaper.Geometry.SmoothDiskSmoothedDouble
import ExtendibilityPaper.Geometry.SmoothDiskOuterBall

/-!
# An actual round outer boundary for the smoothed doubled source

Compactness of the original disk chooses an outer radius with any requested
collar margin. Both actual smoothed holes lie strictly inside that ball, the
whole buffered recipe lies inside, and the shared outer part is nonempty.
This supplies the missing nonemptiness input for the actual compact double.
No smooth-gluing or annulus classification is asserted here.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
  {a depth : ℝ} (ha : 0 < a)

theorem smoothed_holes_subset_half_image_thickening :
    F.smoothedLowerNeighborhood i a ha ∪ F.smoothedUpperNeighborhood i a ha ⊆
      thickening (a/2) F.image := by
  apply union_subset
  · exact (F.smoothedLowerNeighborhood_subset_half_thickening i a ha).trans
      (thickening_subset_of_subset _ (F.lowerPatch_subset_image i))
  · exact (F.smoothedUpperNeighborhood_subset_half_thickening i a ha).trans
      (thickening_subset_of_subset _ (F.upperPatch_subset_image i))

theorem outerBallShell_subset_smoothedSharedRegion (L : ℝ) :
    F.outerBallShell a L ⊆
      F.smoothedSharedRegion i (closedBall F.outerBallCenter L) a ha := by
  have h := F.surrounding_subset_smoothedSharedRegion i
    (closedBall F.outerBallCenter L) a ha
  rw [F.configuration_support_eq_thickening i ha] at h
  exact h

/-- The outer radius is constructed before any microscopic choices, with
the full `a`-buffer of the recipe and both smoothed holes inside its collar. -/
theorem exists_smoothed_outerBall (hdepth : 0 ≤ depth) :
    ∃ L : ℝ, 0 < L ∧ depth < L ∧
      thickening a (F.configuration i a).support ⊆ ball F.outerBallCenter (L-depth) ∧
      F.smoothedLowerNeighborhood i a ha ∪ F.smoothedUpperNeighborhood i a ha ⊆
        ball F.outerBallCenter (L-depth) ∧
      sphere F.outerBallCenter L ⊆
        F.smoothedSharedRegion i (closedBall F.outerBallCenter L) a ha ∧
      (F.smoothedSharedRegion i (closedBall F.outerBallCenter L) a ha).Nonempty ∧
      CompactSpace (F.SmoothedDoubleSource i (closedBall F.outerBallCenter L) a ha) ∧
      IsLocallyInjective (F.smoothedDoublePhysical i (closedBall F.outerBallCenter L) a ha) := by
  obtain ⟨L,hL,hdL,hcover,hsphere,hne,_⟩ :=
    F.exists_outerBall_with_margin (a := 2*a) (by positivity) hdepth
  have hshell : F.outerBallShell (2*a) L ⊆ F.outerBallShell a L := by
    exact sdiff_subset_sdiff (Subset.refl _) (thickening_mono (by linarith) _)
  have hshared : F.outerBallShell (2*a) L ⊆
      F.smoothedSharedRegion i (closedBall F.outerBallCenter L) a ha :=
    hshell.trans (F.outerBallShell_subset_smoothedSharedRegion i ha L)
  have hG := hne.mono hshared
  refine ⟨L,hL,hdL,?_,?_,hsphere.trans hshared,hG,
    F.compactSpace_smoothedDoubleSource i (closedBall F.outerBallCenter L) a ha
      (isCompact_closedBall _ _),
    F.smoothedDoublePhysical_isLocallyInjective i (closedBall F.outerBallCenter L) a ha
      isClosed_closedBall hG⟩
  · rw [F.configuration_support_eq_thickening i ha,
      thickening_thickening_eq_add F.image ha ha]
    simpa only [two_mul] using hcover
  · exact (F.smoothed_holes_subset_half_image_thickening i ha).trans
      ((thickening_mono (by linarith : a/2 ≤ 2*a) _).trans hcover)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothed_holes_subset_half_image_thickening,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBallShell_subset_smoothedSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_smoothed_outerBall] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
