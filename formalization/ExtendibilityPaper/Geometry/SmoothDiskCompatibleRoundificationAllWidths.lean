import ExtendibilityPaper.Geometry.SmoothDiskRoundificationAllWidths
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleSmoothIsotopy
import ExtendibilityPaper.Geometry.SmoothDiskPatchNeighborhoodBall
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyCenter

/-! # Original compatible holes roundify at every allowed width

The original corrected function and its prescribed smoothing radius are
retained exactly. An internal small reference level is rounded and moved
through finitely many actual smooth level shifts to the requested width.
The reference-to-corrected isotopy then identifies both entire closed and
strict sublevels. No additional shape-dependent width cutoff is imposed.

The paired theorem permits an arbitrary common round center. Every common
exterior support radius in `Roundifiable` precedes the final requested size.
-/
noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d:ℕ} [NeZero d] (F:SmoothDiskEmbedding d) (i:Fin d)
variable {R:ℝ} (htame:F.IsTameBoundary R) (hΓ:HasReach (F.equator i) R)

include htame hΓ in
/-- The original corrected upper hole admits an actual supported C∞
isotopy to an exactly round closed ball, with its strict interior matching
the open ball under the same map. -/
theorem regularCompatibleUpperHole_roundifiable {w:ℝ} (hw:0<w) (hwR:w≤R/8) :
    SmoothRoundIsotopy.Roundifiable (F.regularCompatibleUpperHole i w hw)
        {z:Ambient d|F.regularCompatibleUpperFunction i w hw z<w}
        (F.stereographicBoundaryParam (EuclideanSpace.single i 1) (by simp) 0) := by
  obtain ⟨hR,normal,hc,hTube⟩:=htame
  have htame:F.IsTameBoundary R:=⟨hR,normal,hc,hTube⟩
  have hreach:HasReach (F.stereographicBoundaryParam (EuclideanSpace.single i 1) (by simp) '' closedBall 0 1) R := by
    rw [F.stereographic_upperPatch_eq i]
    exact F.upperPatch_hasReach i htame hΓ
  obtain ⟨η,hη,hηρ,_hηw,hroundη⟩:=F.exists_patch_round_isotopy_at_width normal
    (EuclideanSpace.single i 1) (by simp) hc hTube hR hreach hw hwR
    (CompatibleSmoothingScale.radius w) (CompatibleSmoothingScale.radius_pos hw)
  rw [F.stereographic_upperPatch_eq i] at hroundη
  apply SmoothRoundIsotopy.of_image hroundη
    (F.regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ)
    (F.contDiff_regularCompatibleUpperSmoothIsotopy i htame hΓ hw hwR hη hηρ)
    (F.regularCompatibleUpperSmoothIsotopy_zero i htame hΓ hw hwR hη hηρ)
    ((F.isCompact_upperPatch i).cthickening (r:=2*w))
    (fun u z hz=>F.regularCompatibleUpperSmoothIsotopy_fixed_outside_patch i htame hΓ hw hwR hη hηρ u hz)
    (F.regularCompatibleUpperSmoothIsotopy_one_image_hole i htame hΓ hw hwR hη hηρ)
  exact (F.regularCompatibleUpperSmoothIsotopy_one_image_interior i htame hΓ hw hwR hη hηρ).trans
    (F.interior_regularCompatibleUpperHole i htame hΓ hw hwR)

include htame hΓ in
/-- The original corrected lower hole admits an actual supported C∞
isotopy to an exactly round closed ball, with its strict interior matching
the open ball under the same map. -/
theorem regularCompatibleLowerHole_roundifiable {w:ℝ} (hw:0<w) (hwR:w≤R/8) :
    SmoothRoundIsotopy.Roundifiable (F.regularCompatibleLowerHole i w hw)
        {z:Ambient d|F.regularCompatibleLowerFunction i w hw z<w}
        (F.stereographicBoundaryParam (-EuclideanSpace.single i 1) (by simp) 0) := by
  obtain ⟨hR,normal,hc,hTube⟩:=htame
  have htame:F.IsTameBoundary R:=⟨hR,normal,hc,hTube⟩
  have hreach:HasReach (F.stereographicBoundaryParam (-EuclideanSpace.single i 1) (by simp) '' closedBall 0 1) R := by
    rw [F.stereographic_lowerPatch_eq i]
    exact F.lowerPatch_hasReach i htame hΓ
  obtain ⟨η,hη,hηρ,_hηw,hroundη⟩:=F.exists_patch_round_isotopy_at_width normal
    (-EuclideanSpace.single i 1) (by simp) hc hTube hR hreach hw hwR
    (CompatibleSmoothingScale.radius w) (CompatibleSmoothingScale.radius_pos hw)
  rw [F.stereographic_lowerPatch_eq i] at hroundη
  apply SmoothRoundIsotopy.of_image hroundη
    (F.regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ)
    (F.contDiff_regularCompatibleLowerSmoothIsotopy i htame hΓ hw hwR hη hηρ)
    (F.regularCompatibleLowerSmoothIsotopy_zero i htame hΓ hw hwR hη hηρ)
    ((F.isCompact_lowerPatch i).cthickening (r:=2*w))
    (fun u z hz=>F.regularCompatibleLowerSmoothIsotopy_fixed_outside_patch i htame hΓ hw hwR hη hηρ u hz)
    (F.regularCompatibleLowerSmoothIsotopy_one_image_hole i htame hΓ hw hwR hη hηρ)
  exact (F.regularCompatibleLowerSmoothIsotopy_one_image_interior i htame hΓ hw hwR hη hηρ).trans
    (F.interior_regularCompatibleLowerHole i htame hΓ hw hwR)

include htame hΓ in
/-- Both unchanged compatible holes admit actual supported smooth round
isotopies at every allowed width and at any chosen common physical center. -/
theorem regularCompatibleHoles_roundifiable {w:ℝ} (hw:0<w) (hwR:w≤R/8)
    (c:Ambient d) :
    SmoothRoundIsotopy.Roundifiable (F.regularCompatibleUpperHole i w hw)
      {z:Ambient d|F.regularCompatibleUpperFunction i w hw z<w} c ∧
    SmoothRoundIsotopy.Roundifiable (F.regularCompatibleLowerHole i w hw)
      {z:Ambient d|F.regularCompatibleLowerFunction i w hw z<w} c := by
  exact ⟨(F.regularCompatibleUpperHole_roundifiable i htame hΓ hw hwR).change_center c,
    (F.regularCompatibleLowerHole_roundifiable i htame hΓ hw hwR).change_center c⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHole_roundifiable,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHole_roundifiable,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHoles_roundifiable] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
