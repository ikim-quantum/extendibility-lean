import ExtendibilityPaper.Geometry.SmoothDiskReadoutManifolds
import ExtendibilityPaper.Geometry.SmoothDistanceRelativeExterior

/-!
# Relative smoothing homeomorphisms for the actual readout sources

The original half-radius metric-hole exterior is homeomorphic to the actual
smooth readout manifold source. The map moves points by at most a/2048 and
fixes the entire exterior of the a-neighborhood of the patch, so it fixes any
buffered outer collar. This proves a relative smoothing equivalence, without
assuming or asserting that either source is already an annulus.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable {S : Set (Ambient d)} (hS : IsCompact S) (hne : S.Nonempty)
  (hSI : S ⊆ F.image) {R a L depth : ℝ}
  (hreach : HasReach S R) (ha : 0 < a) (haR : a ≤ R/4)
  (hL : 0 < L) (hdepth : 0 ≤ depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))

include hSI ha hdepth hcover in
private theorem patchSmoothing_outer_cover :
    thickening (2*(2*a/4)) S ⊆ closedBall F.outerBallCenter L := by
  exact (thickening_mono (by linarith : 2*(2*a/4) ≤ 2*a) S).trans
    ((thickening_subset_of_subset _ hSI).trans
      (hcover.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)))

/-- The ambient map is the previously constructed actual normal-graph
motion for the half-scale smoothed level. -/
def patchReadoutSmoothing : Ambient d ≃ₜ Ambient d :=
  smoothDistanceAmbientHomeomorph hS R hreach (show 0 < 2*a/4 by positivity)
    (by linarith) (QuarterNeighborhood.radius (2*a))
    (QuarterNeighborhood.radius_pos (show 0 < 2*a by positivity))
    (by dsimp [QuarterNeighborhood.radius]; linarith)

/-- The actual scalar-sublevel manifold source has the same topology as
the original closed exterior of the half-radius patch neighborhood. -/
def patchReadoutSmoothingHomeomorph :
    ↥(closedBall F.outerBallCenter L \ thickening (a/2) S) ≃ₜ
      F.PatchReadoutSource S a ha L := by
  let e := smoothDistanceExteriorHomeomorph hS hne R hreach
    (show 0 < 2*a/4 by positivity) (by linarith)
    (QuarterNeighborhood.radius (2*a))
    (QuarterNeighborhood.radius_pos (show 0 < 2*a by positivity))
    (by dsimp [QuarterNeighborhood.radius]; linarith)
    (F.patchSmoothing_outer_cover hSI ha hdepth hcover)
  have he : closedBall F.outerBallCenter L \ thickening (a/2) S =
      closedBall F.outerBallCenter L \ thickening (2*a/4) S := by
    rw [show 2*a/4 = a/2 by ring]
  exact (Homeomorph.setCongr he).trans
    (e.trans (F.patchReadoutHomeomorph hS hne hSI hreach ha haR hL hdepth hcover).symm)

@[simp] theorem patchReadoutSmoothingHomeomorph_apply
    (x : ↥(closedBall F.outerBallCenter L \ thickening (a/2) S)) :
    (F.patchReadoutSmoothingHomeomorph hS hne hSI hreach ha haR hL hdepth hcover x).val =
      patchReadoutSmoothing hS hreach ha haR x.val := rfl

theorem patchReadoutSmoothingHomeomorph_displacement
    (x : ↥(closedBall F.outerBallCenter L \ thickening (a/2) S)) :
    dist (F.patchReadoutSmoothingHomeomorph hS hne hSI hreach ha haR hL hdepth hcover x).val x.val ≤
      a/2048 := by
  rw [patchReadoutSmoothingHomeomorph_apply]
  have hh := smoothDistanceAmbientHomeomorph_dist_le hS R hreach
    (show 0 < 2*a/4 by positivity) (by linarith)
    (QuarterNeighborhood.radius (2*a))
    (QuarterNeighborhood.radius_pos (show 0 < 2*a by positivity))
    (by dsimp [QuarterNeighborhood.radius]; linarith) x.val
  calc
    _ ≤ QuarterNeighborhood.radius (2*a) := hh
    _ = a/2048 := by dsimp [QuarterNeighborhood.radius]; ring

theorem patchReadoutSmoothingHomeomorph_fixed
    (x : ↥(closedBall F.outerBallCenter L \ thickening (a/2) S))
    (hx : x.val ∉ thickening a S) :
    (F.patchReadoutSmoothingHomeomorph hS hne hSI hreach ha haR hL hdepth hcover x).val = x.val := by
  rw [patchReadoutSmoothingHomeomorph_apply]
  apply smoothDistanceAmbientHomeomorph_eq_self_outside hS hne R hreach
    (show 0 < 2*a/4 by positivity) (by linarith)
    (QuarterNeighborhood.radius (2*a))
    (QuarterNeighborhood.radius_pos (show 0 < 2*a by positivity))
    (by dsimp [QuarterNeighborhood.radius]; linarith)
  simpa only [show 2*(2*a/4) = a by ring] using hx

section ActualReadouts
variable (i : Fin d) (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)

def upperReadoutSmoothingHomeomorph :
    F.upperComplement i (closedBall F.outerBallCenter L) (a/2) ≃ₜ
      F.SmoothedUpperReadoutSource i a ha L :=
  F.patchReadoutSmoothingHomeomorph (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover

def lowerReadoutSmoothingHomeomorph :
    F.lowerComplement i (closedBall F.outerBallCenter L) (a/2) ≃ₜ
      F.SmoothedLowerReadoutSource i a ha L :=
  F.patchReadoutSmoothingHomeomorph (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover

end ActualReadouts
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutSmoothing,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutSmoothingHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutSmoothingHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutSmoothingHomeomorph_displacement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutSmoothingHomeomorph_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperReadoutSmoothingHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerReadoutSmoothingHomeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
