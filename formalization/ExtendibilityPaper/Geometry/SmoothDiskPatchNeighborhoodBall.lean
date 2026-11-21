import ExtendibilityPaper.Geometry.SmoothDiskPatchCappedHomeomorph
import ExtendibilityPaper.Geometry.CappedDiskFlat
import ExtendibilityPaper.Geometry.SmoothDiskPatchSmoothing
import ExtendibilityPaper.Geometry.SmoothDistanceAmbientHomeomorph

/-!
# Actual hemisphere neighborhoods and their smoothed holes are balls

The capped normal-cone model is identified with both the actual curved
metric neighborhood and a flat convex metric neighborhood. This gives a
closed-ball homeomorphism for every radius below reach. The independently
proved ambient smoothing motion then identifies the literal smoothed holes
with closed balls as well. No neighborhood-ball hypothesis is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The genuine closed metric tube of the actual smooth patch is a ball. -/
def patchNeighborhoodBallHomeomorph
    (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
    {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0<R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R))
    (hreach : HasReach (F.stereographicBoundaryParam n hn '' closedBall 0 1) R)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    cthickening a (F.stereographicBoundaryParam n hn '' closedBall 0 1) ≃ₜ
      closedBall (0 : Ambient d) 1 :=
  (F.patchCappedHomeomorph normal n hn hc hR hTube hreach ha.le haR).symm.trans
    (CappedDisk.ballHomeomorph n hn ha)

theorem stereographic_upperPatch_eq (i : Fin d) :
    F.stereographicBoundaryParam (EuclideanSpace.single i 1) (by simp) '' closedBall 0 1 =
      F.upperPatch i := by
  rw [F.image_stereographicBoundaryParam_closedBall]
  congr 1
  ext x
  simp [RoundBall.upperHemisphere,EuclideanSpace.inner_single_left]

theorem stereographic_lowerPatch_eq (i : Fin d) :
    F.stereographicBoundaryParam (-EuclideanSpace.single i 1) (by simp) '' closedBall 0 1 =
      F.lowerPatch i := by
  rw [F.image_stereographicBoundaryParam_closedBall]
  congr 1
  ext x
  simp [RoundBall.lowerHemisphere,EuclideanSpace.inner_single_left]

/-- The upper closed metric neighborhood is an actual d-ball at every
strictly positive radius below the manuscript's tameness radius. -/
def upperNeighborhoodBallHomeomorph (i : Fin d) {R : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    cthickening a (F.upperPatch i) ≃ₜ closedBall (0 : Ambient d) 1 := by
  let hR := htame.1
  let normal := htame.2.choose
  let hc := htame.2.choose_spec.1
  let hTube := htame.2.choose_spec.2
  let he := F.stereographic_upperPatch_eq i
  let hreach := F.upperPatch_hasReach i htame hΓ
  exact (Homeomorph.setCongr (congrArg (cthickening a) he.symm)).trans
    (F.patchNeighborhoodBallHomeomorph normal (EuclideanSpace.single i 1) (by simp)
      hc hR hTube (by simpa only [he] using hreach) ha haR)

def lowerNeighborhoodBallHomeomorph (i : Fin d) {R : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    cthickening a (F.lowerPatch i) ≃ₜ closedBall (0 : Ambient d) 1 := by
  let hR := htame.1
  let normal := htame.2.choose
  let hc := htame.2.choose_spec.1
  let hTube := htame.2.choose_spec.2
  let he := F.stereographic_lowerPatch_eq i
  let hreach := F.lowerPatch_hasReach i htame hΓ
  exact (Homeomorph.setCongr (congrArg (cthickening a) he.symm)).trans
    (F.patchNeighborhoodBallHomeomorph normal (-EuclideanSpace.single i 1) (by simp)
      hc hR hTube (by simpa only [he] using hreach) ha haR)

/-- The literal quarter-scale smoothed upper hole has actual ball topology. -/
def smoothedUpperNeighborhoodBallHomeomorph (i : Fin d) {R a : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    (ha : 0<a) (haR : a≤R/2) :
    F.smoothedUpperNeighborhood i a ha ≃ₜ closedBall (0 : Ambient d) 1 := by
  let h := smoothDistanceClosedRegionHomeomorph (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) (show 0<a/4 by linarith) (show a/4≤R/8 by linarith)
    (QuarterNeighborhood.radius a) (QuarterNeighborhood.radius_pos ha)
    (show QuarterNeighborhood.radius a≤(a/4)/64 by dsimp [QuarterNeighborhood.radius]; linarith)
    (F.upperPatch_nonempty i)
  exact h.symm.trans (F.upperNeighborhoodBallHomeomorph i htame hΓ
    (show 0<a/4 by linarith) (show a/4<R by linarith [htame.1]))

/-- The lower smoothed hole is a ball by the same actual smoothing motion. -/
def smoothedLowerNeighborhoodBallHomeomorph (i : Fin d) {R a : ℝ}
    (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    (ha : 0<a) (haR : a≤R/2) :
    F.smoothedLowerNeighborhood i a ha ≃ₜ closedBall (0 : Ambient d) 1 := by
  let h := smoothDistanceClosedRegionHomeomorph (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) (show 0<a/4 by linarith) (show a/4≤R/8 by linarith)
    (QuarterNeighborhood.radius a) (QuarterNeighborhood.radius_pos ha)
    (show QuarterNeighborhood.radius a≤(a/4)/64 by dsimp [QuarterNeighborhood.radius]; linarith)
    (F.lowerPatch_nonempty i)
  exact h.symm.trans (F.lowerNeighborhoodBallHomeomorph i htame hΓ
    (show 0<a/4 by linarith) (show a/4<R by linarith [htame.1]))

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchNeighborhoodBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographic_upperPatch_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographic_lowerPatch_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperNeighborhoodBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerNeighborhoodBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperNeighborhoodBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerNeighborhoodBallHomeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
