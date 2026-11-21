import ExtendibilityPaper.Geometry.SmoothDiskCompatibleAmbientHomeomorph
import ExtendibilityPaper.Geometry.SmoothDiskPatchNeighborhoodBall

/-! # The actual corrected compatible holes are closed balls

The actual ambient correction identifies the literal compatible sublevel
with the metric hemisphere neighborhood. The existing capped-disk model
then identifies that neighborhood with the closed unit ball. These are
homeomorphisms; no smooth isotopy is asserted here.
-/
noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R w : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (hw : 0<w) (hwR : w≤R/8)

/-- The complete corrected upper hole, including its regular boundary,
is homeomorphic to the closed unit ball. -/
def regularCompatibleUpperHoleBallHomeomorph :
    F.regularCompatibleUpperHole i w hw ≃ₜ closedBall (0 : Ambient d) 1 :=
  (F.regularCompatibleUpperClosedRegionHomeomorph i htame hΓ hw hwR).symm.trans
    (F.upperNeighborhoodBallHomeomorph i htame hΓ hw (by linarith))

/-- The complete corrected lower hole has the same derived ball topology. -/
def regularCompatibleLowerHoleBallHomeomorph :
    F.regularCompatibleLowerHole i w hw ≃ₜ closedBall (0 : Ambient d) 1 :=
  (F.regularCompatibleLowerClosedRegionHomeomorph i htame hΓ hw hwR).symm.trans
    (F.lowerNeighborhoodBallHomeomorph i htame hΓ hw (by linarith))

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHoleBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHoleBallHomeomorph] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration: {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
