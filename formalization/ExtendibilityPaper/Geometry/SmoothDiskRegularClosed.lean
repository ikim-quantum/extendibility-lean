import ExtendibilityPaper.Geometry.SmoothDiskCoordinates

/-!
# A raw smooth embedded disk is the closure of its physical interior

These facts follow from the actual closed-ball embedding. No inward collar
or choice of outward normal is needed.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- Every point of the physical disk is approached by its physical interior. -/
theorem closure_interior_image : closure (interior F.image) = F.image := by
  apply Subset.antisymm F.isClosed_image.closure_interior_subset
  rw [← F.ambientMap_image_ball, ← F.ambientMap_image_closedBall]
  rintro y ⟨x,hx,rfl⟩
  apply ((F.contDiffOn_ambientMap.continuousOn x hx).mono
    (ball_subset_closedBall : ball (0 : Ambient d) 1 ⊆ closedBall 0 1)).mem_closure_image
  simpa only [closure_ball (0 : Ambient d) one_ne_zero] using hx

/-- The disk has an actual nonempty ambient interior. -/
theorem interior_image_nonempty : (interior F.image).Nonempty := by
  rw [← F.ambientMap_image_ball]
  exact ⟨F.ambientMap 0, ⟨0, mem_ball_self (by norm_num), rfl⟩⟩

/-- Its physical frontier has empty ambient interior. -/
theorem interior_frontier_image : interior (frontier F.image) = ∅ :=
  interior_frontier F.isClosed_image

/-- The original closed ball is homeomorphic to the literal physical disk. -/
def imageHomeomorph : RoundBall.Source d ≃ₜ F.image :=
  F.isClosedEmbedding_map.isEmbedding.toHomeomorph

@[simp] theorem imageHomeomorph_apply (x : RoundBall.Source d) :
    (F.imageHomeomorph x).val = F.map x := rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.closure_interior_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interior_image_nonempty,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interior_frontier_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.imageHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.imageHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
