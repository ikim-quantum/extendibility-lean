import ExtendibilityPaper.Geometry.SmoothHoledBallTube
import ExtendibilityPaper.Geometry.RegularSublevelCollar
import ExtendibilityPaper.Geometry.RoundBallCharts

/-!
# Actual inward collars and tameness of smooth holed balls

The two physical boundary components have a common injective normal strip.
The intrinsic curvature estimate, together with the regular-sublevel collar
construction, supplies a genuine smooth inward collar of that same depth.
No collar or inverse-map regularity is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothHoledBall

variable {d : ℕ} [NeZero d] {g : Ambient d → ℝ} {w L r : ℝ} {c : Ambient d}
  (hg : ContDiff ℝ ∞ g) (hL : 0 < L)
  (hhole : {z | g z ≤ w} ⊆ ball c L)
  (hreg : ∀ z : {z : Ambient d | g z = w}, 0 < ‖fderiv ℝ g z.val‖)

include hg hL hhole in
omit [NeZero d] in
theorem isCompact_zero_level :
    IsCompact {z : Ambient d | definingFunction g w c L z = 0} := by
  apply (isCompact_source hg hL hhole).of_isClosed_subset
    (isClosed_eq (contDiff_definingFunction hg w c L).continuous continuous_const)
  intro z hz
  exact hz.le

include hL in
theorem zero_level_nonempty :
    {z : Ambient d | definingFunction g w c L z = 0}.Nonempty := by
  rw [zero_level_eq hL]
  refine ⟨c + L • RoundBall.e0 d, Or.inr ?_⟩
  simp only [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,
    RoundBall.norm_e0,mul_one,Real.norm_of_nonneg hL.le]

variable (hr : 0 < r) (hrL : r ≤ L)
  (hdepth : {z | g z = w} ⊆ closedBall c (L-2*r))
  (hInnerTube : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z = w} => z.val)
    (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioo (-r) r))
  (hshape : ∀ z : Ambient d, g z = w → ∀ v : Ambient d,
    fderiv ℝ g z v = 0 → r * ‖fderiv ℝ (SmoothLevel.normal g) z v‖ ≤ ‖v‖)

/-- The actual inward normal collar includes both the inner hole boundary
and the fixed outer sphere, with the same specified depth. -/
def normalCollar :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    (immersedRegion hg hL hhole hreg).InnerNormalCollar (unitNormal hg hL hhole hreg) r := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  exact SmoothSublevel.normalCollar_of_curvature
    (contDiff_definingFunction hg w c L) (norm_fderiv_pos_zero hg hL hhole hreg)
    (isCompact_zero_level hg hL hhole) (zero_level_nonempty (g := g) (w := w) (c := c) hL)
    hr (normalMap_injOn hg hL hhole hreg hr hrL hdepth hInnerTube)
    (curvatureBound hg hL hhole hreg hr.le hrL hshape)

include hr hrL hdepth hInnerTube hshape in
/-- Tameness is proved for the constructed holed-ball immersion itself. -/
theorem isTame :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    (immersedRegion hg hL hhole hreg).IsTame r := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  exact ⟨hr,unitNormal hg hL hhole hreg,
    curvatureBound hg hL hhole hreg hr.le hrL hshape,
    ⟨normalCollar hg hL hhole hreg hr hrL hdepth hInnerTube hshape⟩⟩

include hr hrL hdepth hInnerTube in
/-- A full ambient derivative estimate on the original hole normal is a
sufficient specialization; the product defining function needs no such bound. -/
theorem isTame_of_normal_fderiv_bound
    (hbound : ∀ z : Ambient d, g z = w → r * ‖fderiv ℝ (SmoothLevel.normal g) z‖ ≤ 1) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    (immersedRegion hg hL hhole hreg).IsTame r := by
  apply isTame hg hL hhole hreg hr hrL hdepth hInnerTube
  intro z hz v _
  calc
    r * ‖fderiv ℝ (SmoothLevel.normal g) z v‖ ≤
        r * (‖fderiv ℝ (SmoothLevel.normal g) z‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ (SmoothLevel.normal g) z).le_opNorm v) hr.le
    _ = (r * ‖fderiv ℝ (SmoothLevel.normal g) z‖) * ‖v‖ := by ring
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hbound z hz) (norm_nonneg _)
    _ = ‖v‖ := one_mul _

end ExtendibilityPaper.Geometry.SmoothHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.isCompact_zero_level,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.zero_level_nonempty,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.normalCollar,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.isTame,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.isTame_of_normal_fderiv_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
