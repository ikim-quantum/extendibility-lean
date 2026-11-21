import ExtendibilityPaper.Geometry.SmoothDiskEquatorSmoothing
import ExtendibilityPaper.Geometry.SmoothDiskPatchSmoothing

/-!
# Quantitative regularity of the common smoothed equator function

The entire positive small level of the convolved hemisphere maximum is
exactly the smoothed equator level. Its gradient and shape bounds are
therefore inherited from the proved reach smoothing estimates. The argument
also handles an empty equator: the positive levels in question are empty.
-/

noncomputable section
open Set Metric
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

theorem lipschitz_patchMaximum :
    LipschitzWith 1 (fun x => max (infDist x (F.lowerPatch i)) (infDist x (F.upperPatch i))) := by
  simpa only [max_self] using (lipschitz_infDist_pt (F.lowerPatch i)).max
    (lipschitz_infDist_pt (F.upperPatch i))

theorem smoothedPatchMaximum_error_le (ρ : ℝ) (hρ : 0 < ρ) (x : Ambient d) :
    |F.smoothedPatchMaximum i ρ hρ x -
      max (infDist x (F.lowerPatch i)) (infDist x (F.upperPatch i))| ≤ ρ := by
  simpa only [smoothedPatchMaximum,Real.dist_eq,NNReal.coe_one,one_mul,distanceMollifier] using
    dist_normalizedConvolution_le (distanceMollifier ρ hρ) (F.lipschitz_patchMaximum i) x

variable {R w ρ : ℝ} (htame : F.IsTameBoundary R)
  (hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)

include htame hwR hρw in
theorem smoothedPatchMaximum_level_mem_equatorTube {x : Ambient d}
    (hx : F.smoothedPatchMaximum i ρ hρ x = w) :
    x ∈ thickening (R-ρ) (F.equator i) := by
  have hb := (abs_le.mp (F.smoothedPatchMaximum_error_le i ρ hρ x)).1
  rw [hx] at hb
  have hL := le_max_left (infDist x (F.lowerPatch i)) (infDist x (F.upperPatch i))
  have hU := le_max_right (infDist x (F.lowerPatch i)) (infDist x (F.upperPatch i))
  rw [← F.thickening_lowerPatch_inter_upperPatch i htame (by linarith : R-ρ ≤ R)]
  exact ⟨(mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty i)).mpr (by linarith),
    (mem_thickening_iff_infDist_lt (F.upperPatch_nonempty i)).mpr (by linarith)⟩

include htame hwR hρw in
/-- Equality of the complete level sets, not only a local matching patch. -/
theorem smoothedPatchMaximum_level_eq_smoothEquator :
    {x | F.smoothedPatchMaximum i ρ hρ x = w} =
      {x | smoothDistance (F.equator i) ρ hρ x = w} := by
  ext x
  constructor
  · intro hx
    exact (F.smoothedPatchMaximum_eq_smoothEquator i htame hρ
      (F.smoothedPatchMaximum_level_mem_equatorTube i htame hwR hρ hρw hx)).symm.trans hx
  · intro hx
    have hb := smoothDistance_level_distance_bounds ρ hρ hx
    have hne : (F.equator i).Nonempty := by
      by_contra hn
      have he : F.equator i = ∅ := not_nonempty_iff_eq_empty.mp hn
      rw [he,infDist_empty] at hb
      linarith [hb.1]
    have hz : x ∈ thickening (R-ρ) (F.equator i) :=
      (mem_thickening_iff_infDist_lt hne).mpr (by linarith [hb.2])
    exact (F.smoothedPatchMaximum_eq_smoothEquator i htame hρ hz).trans hx

variable (hΓ : HasReach (F.equator i) R)

include htame hw hwR hρw hΓ in
/-- Genuine regularity and normal derivative control of the common smooth
function follow from actual equator reach, with the same uniform constants. -/
theorem smoothedPatchMaximum_level_regular {x : Ambient d}
    (hx : F.smoothedPatchMaximum i ρ hρ x = w) :
    (1/2 : ℝ) ≤ ‖fderiv ℝ (F.smoothedPatchMaximum i ρ hρ) x‖ ∧
      ‖SmoothLevel.normal (F.smoothedPatchMaximum i ρ hρ) x‖ = 1 ∧
      ‖fderiv ℝ (SmoothLevel.normal (F.smoothedPatchMaximum i ρ hρ)) x‖ ≤ 32/w := by
  have hz := F.smoothedPatchMaximum_level_mem_equatorTube i htame hwR hρ hρw hx
  have he := F.eventually_smoothedPatchMaximum_eq_smoothEquator i htame hρ hz
  have hx' : smoothDistance (F.equator i) ρ hρ x = w :=
    (F.smoothedPatchMaximum_eq_smoothEquator i htame hρ hz).symm.trans hx
  have hb := smoothDistance_level_regular (F.isCompact_equator i) R hΓ hw hwR ρ hρ hρw hx'
  have hn : SmoothLevel.normal (F.smoothedPatchMaximum i ρ hρ) =ᶠ[nhds x]
      SmoothLevel.normal (smoothDistance (F.equator i) ρ hρ) := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    simp only [SmoothLevel.normal,SmoothLevel.scalarGradient,hy.fderiv_eq]
  rw [he.fderiv_eq,hn.eq_of_nhds,hn.fderiv_eq]
  exact hb

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lipschitz_patchMaximum,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedPatchMaximum_error_le,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedPatchMaximum_level_mem_equatorTube,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedPatchMaximum_level_eq_smoothEquator,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedPatchMaximum_level_regular] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
