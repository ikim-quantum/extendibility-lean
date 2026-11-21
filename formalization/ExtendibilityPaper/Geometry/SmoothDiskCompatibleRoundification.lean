import ExtendibilityPaper.Geometry.SmoothDiskAdaptiveRoundification
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleSmoothIsotopy
import ExtendibilityPaper.Geometry.SmoothDiskPatchNeighborhoodBall

/-! # Smooth roundification of the original regular compatible holes

The correction is retained verbatim at its original universal smoothing
scale. A smaller adaptive reference kernel is constructed, its actual
smoothed neighborhood is rounded, and the proved smooth reference-to-target
isotopy transfers the result to the entire corrected closed and open holes.
The exterior support radius is chosen before the requested final ball size.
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
theorem exists_regularCompatibleUpperHole_roundifiable :
    ∃w₀:ℝ,0<w₀ ∧ w₀≤R/8 ∧ ∀(w:ℝ)(hw:0<w),w≤w₀ →
      SmoothRoundIsotopy.Roundifiable (F.regularCompatibleUpperHole i w hw)
        {z:Ambient d|F.regularCompatibleUpperFunction i w hw z<w}
        (F.stereographicBoundaryParam (EuclideanSpace.single i 1) (by simp) 0) := by
  obtain ⟨hR,normal,hc,hTube⟩:=htame
  have htame:F.IsTameBoundary R:=⟨hR,normal,hc,hTube⟩
  have hreach:HasReach (F.stereographicBoundaryParam (EuclideanSpace.single i 1) (by simp) '' closedBall 0 1) R := by
    rw [F.stereographic_upperPatch_eq i]
    exact F.upperPatch_hasReach i htame hΓ
  obtain ⟨w₀,hw₀,hw₀R,hround⟩:=F.exists_adaptive_patch_round_isotopy normal
    (EuclideanSpace.single i 1) (by simp) hc hTube hR hreach
  refine ⟨w₀,hw₀,hw₀R,?_⟩
  intro w hw hww
  have hwR:w≤R/8:=hww.trans hw₀R
  obtain ⟨η,hη,hηρ,_hηw,hroundη⟩:=hround w hw hww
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
theorem exists_regularCompatibleLowerHole_roundifiable :
    ∃w₀:ℝ,0<w₀ ∧ w₀≤R/8 ∧ ∀(w:ℝ)(hw:0<w),w≤w₀ →
      SmoothRoundIsotopy.Roundifiable (F.regularCompatibleLowerHole i w hw)
        {z:Ambient d|F.regularCompatibleLowerFunction i w hw z<w}
        (F.stereographicBoundaryParam (-EuclideanSpace.single i 1) (by simp) 0) := by
  obtain ⟨hR,normal,hc,hTube⟩:=htame
  have htame:F.IsTameBoundary R:=⟨hR,normal,hc,hTube⟩
  have hreach:HasReach (F.stereographicBoundaryParam (-EuclideanSpace.single i 1) (by simp) '' closedBall 0 1) R := by
    rw [F.stereographic_lowerPatch_eq i]
    exact F.lowerPatch_hasReach i htame hΓ
  obtain ⟨w₀,hw₀,hw₀R,hround⟩:=F.exists_adaptive_patch_round_isotopy normal
    (-EuclideanSpace.single i 1) (by simp) hc hTube hR hreach
  refine ⟨w₀,hw₀,hw₀R,?_⟩
  intro w hw hww
  have hwR:w≤R/8:=hww.trans hw₀R
  obtain ⟨η,hη,hηρ,_hηw,hroundη⟩:=hround w hw hww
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
/-- One actual shape-dependent width threshold works for both unchanged
compatible holes. Each enclosing support radius still precedes every final
requested ball radius. -/
theorem exists_regularCompatibleHoles_roundifiable :
    ∃w₀:ℝ,0<w₀ ∧ w₀≤R/8 ∧ ∀(w:ℝ)(hw:0<w),w≤w₀ →
      SmoothRoundIsotopy.Roundifiable (F.regularCompatibleUpperHole i w hw)
        {z:Ambient d|F.regularCompatibleUpperFunction i w hw z<w}
        (F.stereographicBoundaryParam (EuclideanSpace.single i 1) (by simp) 0) ∧
      SmoothRoundIsotopy.Roundifiable (F.regularCompatibleLowerHole i w hw)
        {z:Ambient d|F.regularCompatibleLowerFunction i w hw z<w}
        (F.stereographicBoundaryParam (-EuclideanSpace.single i 1) (by simp) 0) := by
  obtain ⟨wu,hwu,hwuR,hu⟩:=F.exists_regularCompatibleUpperHole_roundifiable i htame hΓ
  obtain ⟨wl,hwl,_hwlR,hl⟩:=F.exists_regularCompatibleLowerHole_roundifiable i htame hΓ
  refine ⟨min wu wl,lt_min hwu hwl,(min_le_left _ _).trans hwuR,?_⟩
  intro w hw hww
  exact ⟨hu w hw (hww.trans (min_le_left _ _)),hl w hw (hww.trans (min_le_right _ _))⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleUpperHole_roundifiable,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleLowerHole_roundifiable,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHoles_roundifiable] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
