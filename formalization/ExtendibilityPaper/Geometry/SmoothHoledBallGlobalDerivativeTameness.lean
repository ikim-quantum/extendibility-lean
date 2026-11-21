import ExtendibilityPaper.Geometry.SmoothRegularLevelCurvature
import ExtendibilityPaper.Geometry.SmoothHoledBallTameness

/-!
# Quantitative tameness of a holed ball from its defining function

The actual global derivative bound and regular-level gradient bound produce
both normal-strip injectivity and curvature control. The remaining geometric
conditions simply separate the inner level from the outer sphere.
-/

noncomputable section
open Set Metric
open scoped ContDiff Manifold NNReal

namespace ExtendibilityPaper.Geometry.SmoothHoledBall

variable {d : ℕ} [NeZero d] {g : Ambient d → ℝ} {w L r m : ℝ}
  {c : Ambient d} {M : ℝ≥0}
  (hg : ContDiff ℝ ∞ g) (hL : 0 < L)
  (hhole : {z | g z ≤ w} ⊆ ball c L)
  (hD : LipschitzWith M (fderiv ℝ g)) (hm : 0 < m) (hM : 0 < (M : ℝ))
  (hgrad : ∀ z, g z = w → m ≤ ‖fderiv ℝ g z‖)
  (hr : 0 < r) (hrM : r ≤ m/(4*(M : ℝ))) (hrL : r ≤ L)
  (hdepth : {z | g z = w} ⊆ closedBall c (L-2*r))

include hD hM hr hrM hrL hdepth in
/-- A genuine tame immersion of the literal holed ball, at an explicitly
chosen radius. No tube, curvature, collar, or inverse-map certificate is used. -/
theorem isTame_of_lipschitz_fderiv :
    let hreg := fun z : {z : Ambient d | g z = w} => hm.trans_le (hgrad z.val z.property)
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    (immersedRegion hg hL hhole hreg).IsTame r := by
  let hreg := fun z : {z : Ambient d | g z = w} => hm.trans_le (hgrad z.val z.property)
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  apply isTame_of_normal_fderiv_bound hg hL hhole hreg hr hrL hdepth
  · apply (SmoothLevel.regularLevel_normalMap_injOn
      (hg.differentiable (by simp)) hD hm hM hgrad).mono
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    exact ⟨hz,⟨(neg_le_neg hrM).trans_lt ht.1,ht.2.trans_le hrM⟩⟩
  · intro z hz
    exact SmoothLevel.regularLevel_curvature_bound hD hm hM hr.le hrM hgrad hz

end ExtendibilityPaper.Geometry.SmoothHoledBall

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.isTame_of_lipschitz_fderiv do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "isTame_of_lipschitz_fderiv depends on forbidden axiom {ax}"
