import ExtendibilityPaper.Geometry.SmoothDiskLargeOuterRelativeShrink

/-! # Compatible-hole shrinking with one common outer sphere

The actual upper and lower regular compatible holes share one positive
width threshold and one lower bound on the outer radius. Every larger
outer sphere supports both actual relative shrinking constructions. The
outer radius is selected before the width and final target sizes. The two
constructed tame radii and references need not agree.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)

include htame hΓ in
/-- Both literal regular compatible holes admit actual relative shrinking
paths inside every sufficiently large common outer sphere. All choices
through the outer radius precede the hole width and requested final size. -/
theorem exists_regularCompatibleHoles_relative_shrink_commonOuter (c : Ambient d) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ ≤ R/8 ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ L : ℝ, L₀ ≤ L → ∃ hL : 0 < L,
        ∀ (w : ℝ) (hw : 0 < w), w ≤ w₀ →
          SmoothHoledBall.HasRelativeShrink (F.regularCompatibleUpperFunction i w hw)
            w c L hL
            (F.stereographicBoundaryParam (EuclideanSpace.single i 1) (by simp) 0) ∧
          SmoothHoledBall.HasRelativeShrink (F.regularCompatibleLowerFunction i w hw)
            w c L hL
            (F.stereographicBoundaryParam (-EuclideanSpace.single i 1) (by simp) 0) := by
  obtain ⟨hR, normal, hc, hTube⟩ := htame
  have htame : F.IsTameBoundary R := ⟨hR, normal, hc, hTube⟩
  obtain ⟨δu, Lu, hδu, hLu, hupper⟩ :=
    F.exists_thinHole_relative_shrink_largeOuter normal
      (EuclideanSpace.single i 1) (by simp) hR hc hTube c
  obtain ⟨δl, Ll, hδl, hLl, hlower⟩ :=
    F.exists_thinHole_relative_shrink_largeOuter normal
      (-EuclideanSpace.single i 1) (by simp) hR hc hTube c
  let w₀ := min (R/8) (2 * min δu δl / 3)
  have hw₀ : 0 < w₀ := lt_min (by positivity) (by positivity)
  refine ⟨w₀, hw₀, min_le_left _ _, max Lu Ll,
    hLu.trans_le (le_max_left _ _), ?_⟩
  intro L hLmax
  obtain ⟨hL, hu⟩ := hupper L ((le_max_left _ _).trans hLmax)
  obtain ⟨_hL', hl⟩ := hlower L ((le_max_right _ _).trans hLmax)
  refine ⟨hL, ?_⟩
  intro w hw hww₀
  have hwR : w ≤ R/8 := hww₀.trans (min_le_left _ _)
  have hδw : 3*w/2 ≤ min δu δl := by
    have hwδ : w ≤ 2 * min δu δl / 3 := hww₀.trans (min_le_right _ _)
    linarith
  constructor
  · have hreg : ∀ z, F.regularCompatibleUpperFunction i w hw z = w →
        0 < ‖fderiv ℝ (F.regularCompatibleUpperFunction i w hw) z‖ := by
      intro z hz
      have := F.half_le_norm_fderiv_regularCompatibleUpper i htame hΓ hw hwR hz
      linarith
    have hpatch : F.upperPatch i =
        F.boundaryMap '' {x : Boundary d |
          0 ≤ ⟪EuclideanSpace.single i 1, x.val⟫_ℝ} := by
      change F.boundaryMap '' upperHemisphere i = _
      congr 1
      ext x
      simp [upperHemisphere, EuclideanSpace.inner_single_left]
    have hthin := (F.regularCompatibleUpperHole_subset_three_halves i hw).trans
      ((thickening_subset_cthickening _ _).trans
        (cthickening_mono (hδw.trans (min_le_left _ _)) _))
    rw [hpatch] at hthin
    exact hu _ w (F.contDiff_regularCompatibleUpperFunction i w hw) hreg hthin
  · have hreg : ∀ z, F.regularCompatibleLowerFunction i w hw z = w →
        0 < ‖fderiv ℝ (F.regularCompatibleLowerFunction i w hw) z‖ := by
      intro z hz
      have := F.half_le_norm_fderiv_regularCompatibleLower i htame hΓ hw hwR hz
      linarith
    have hpatch : F.lowerPatch i =
        F.boundaryMap '' {x : Boundary d |
          0 ≤ ⟪-EuclideanSpace.single i 1, x.val⟫_ℝ} := by
      change F.boundaryMap '' lowerHemisphere i = _
      congr 1
      ext x
      simp [lowerHemisphere, EuclideanSpace.inner_single_left]
    have hthin := (F.regularCompatibleLowerHole_subset_three_halves i hw).trans
      ((thickening_subset_cthickening _ _).trans
        (cthickening_mono (hδw.trans (min_le_right _ _)) _))
    rw [hpatch] at hthin
    exact hl _ w (F.contDiff_regularCompatibleLowerFunction i w hw) hreg hthin

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_regularCompatibleHoles_relative_shrink_commonOuter] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
