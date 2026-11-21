import ExtendibilityPaper.Geometry.SmoothDiskPrescribedSmoothingRoundification
import ExtendibilityPaper.Geometry.SmoothDiskReadoutManifolds
import ExtendibilityPaper.Geometry.SmoothDiskPatchNeighborhoodBall
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyCenter

/-! # Roundification of the literal half-scale readout holes

The actual readout function is retained: its level is a/2 and its smoothing
radius is a/2048. No finer kernel or different source is substituted in the
conclusions, and both readouts can use any common physical center.
-/
noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)

include htame hΓ in
theorem upperPatch_smoothDistance_roundifiable {w σ : ℝ}
    (hw : 0<w) (hwR : w≤R/8) (hσ : 0<σ) (hσw : σ≤w/1024) (c : Ambient d) :
    SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel (F.upperPatch i) w σ hσ)
      {z | smoothDistance (F.upperPatch i) σ hσ z<w} c := by
  obtain ⟨hR,normal,hc,hTube⟩ := htame
  have htame : F.IsTameBoundary R := ⟨hR,normal,hc,hTube⟩
  have hreach : HasReach
      (F.stereographicBoundaryParam (EuclideanSpace.single i 1) (by simp) '' closedBall 0 1) R := by
    rw [F.stereographic_upperPatch_eq i]
    exact F.upperPatch_hasReach i htame hΓ
  have hround := F.patch_smoothDistance_roundifiable normal (EuclideanSpace.single i 1)
    (by simp) hc hTube hR hreach hw hwR hσ hσw
  rw [F.stereographic_upperPatch_eq i] at hround
  exact hround.change_center c

include htame hΓ in
theorem lowerPatch_smoothDistance_roundifiable {w σ : ℝ}
    (hw : 0<w) (hwR : w≤R/8) (hσ : 0<σ) (hσw : σ≤w/1024) (c : Ambient d) :
    SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel (F.lowerPatch i) w σ hσ)
      {z | smoothDistance (F.lowerPatch i) σ hσ z<w} c := by
  obtain ⟨hR,normal,hc,hTube⟩ := htame
  have htame : F.IsTameBoundary R := ⟨hR,normal,hc,hTube⟩
  have hreach : HasReach
      (F.stereographicBoundaryParam (-EuclideanSpace.single i 1) (by simp) '' closedBall 0 1) R := by
    rw [F.stereographic_lowerPatch_eq i]
    exact F.lowerPatch_hasReach i htame hΓ
  have hround := F.patch_smoothDistance_roundifiable normal (-EuclideanSpace.single i 1)
    (by simp) hc hTube hR hreach hw hwR hσ hσw
  rw [F.stereographic_lowerPatch_eq i] at hround
  exact hround.change_center c

include htame hΓ in
theorem patchReadoutHoles_roundifiable {a : ℝ} (ha : 0<a) (haR : a≤R/4) (c : Ambient d) :
    SmoothRoundIsotopy.Roundifiable
      {z | patchReadoutFunction (F.upperPatch i) a ha z≤2*a/4}
      {z | patchReadoutFunction (F.upperPatch i) a ha z<2*a/4} c ∧
    SmoothRoundIsotopy.Roundifiable
      {z | patchReadoutFunction (F.lowerPatch i) a ha z≤2*a/4}
      {z | patchReadoutFunction (F.lowerPatch i) a ha z<2*a/4} c := by
  have hw : 0<2*a/4 := by positivity
  have hwR : 2*a/4≤R/8 := by linarith
  have hσ : 0<QuarterNeighborhood.radius (2*a) := QuarterNeighborhood.radius_pos (by positivity)
  have hσw : QuarterNeighborhood.radius (2*a)≤(2*a/4)/1024 := by
    dsimp [QuarterNeighborhood.radius]
    linarith
  constructor
  · exact F.upperPatch_smoothDistance_roundifiable i htame hΓ hw hwR hσ hσw c
  · exact F.lowerPatch_smoothDistance_roundifiable i htame hΓ hw hwR hσ hσw c

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperPatch_smoothDistance_roundifiable,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerPatch_smoothDistance_roundifiable,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutHoles_roundifiable] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
