import ExtendibilityPaper.Geometry.SmoothHoledBallRelativeReference
import ExtendibilityPaper.Geometry.SmoothDiskReadoutCompletion
import ExtendibilityPaper.Geometry.SmoothDiskReadoutCommonCollar

/-!
# Actual relative references of the smoothed upper and lower readouts

The reference bases are the already constructed tame readout points. Their
canonical full closed collars agree with the literal common radial source
occurrences, and therefore become the same source points in the double.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

abbrev patchReadoutFixed (S : Set (Ambient d)) (a : ℝ) (ha : 0 < a) (L : ℝ) :=
  SmoothHoledBall.outerBoundary (patchReadoutFunction S a ha) (2*a/4) F.outerBallCenter L

section Patch
variable {S : Set (Ambient d)} (hS : IsCompact S) (hne : S.Nonempty)
  (hSI : S ⊆ F.image) {R a L depth : ℝ}
  (hreach : HasReach S R) (ha : 0 < a) (haR : a ≤ R/4)
  (hL : 0 < L) (hdepth : 0 ≤ depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth)

include hS hreach haR in
omit F [NeZero d] in
private theorem patchReadout_shape : ∀ z : Ambient d, patchReadoutFunction S a ha z = 2*a/4 →
    ∀ v : Ambient d, fderiv ℝ (patchReadoutFunction S a ha) z v = 0 →
      (a/512) * ‖fderiv ℝ (SmoothLevel.normal (patchReadoutFunction S a ha)) z v‖ ≤ ‖v‖ := by
  intro z hz v _
  calc
    _ ≤ (a/512) * (‖fderiv ℝ (SmoothLevel.normal (patchReadoutFunction S a ha)) z‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
    _ = ((a/512)*‖fderiv ℝ (SmoothLevel.normal (patchReadoutFunction S a ha)) z‖) * ‖v‖ := by ring
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right
      (patchReadout_normal_fderiv_bound hS hreach ha haR z hz) (norm_nonneg _)
    _ = ‖v‖ := one_mul _

/-- The actual relative reference fixes the full outer boundary component. -/
def patchReadoutReference :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    TameRelative.Reference
      (F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).boundary
      (a/512) (F.patchReadoutFixed S a ha L) := by
  have hdL := F.patchReadout_depth_lt_radius ha hcover
  exact SmoothHoledBall.relativeReference
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)
    (QuarterNeighborhood.boundary_regular hS R hreach (by positivity) (by linarith))
    (by positivity) (by linarith)
    (F.patchReadout_level_depth hS hne hSI ha hcover hmargin)
    (patchReadout_normalTube_injOn hS hreach ha haR)
    (patchReadout_shape hS hreach ha haR)

@[simp] theorem patchReadoutReference_base :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    (F.patchReadoutReference hS hne hSI hreach ha haR hL hdepth hcover hmargin).base =
      F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin := rfl

/-- The canonical reference collar has the full closed radial formula. -/
theorem patchReadoutReference_collar_radial (n : RoundBall.Boundary d) (t : Icc (0 : ℝ) (a/512)) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    ((F.patchReadoutReference hS hne hSI hreach ha haR hL hdepth hcover hmargin).collar.map
      (SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction S a ha)
        (w := 2*a/4) (c := F.outerBallCenter) hL n,t)).val =
      F.outerBallCenter+(L-t.val) • n.val := by
  have hdL := F.patchReadout_depth_lt_radius ha hcover
  exact SmoothHoledBall.closedFixedNormalCollar_radial
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)
    (QuarterNeighborhood.boundary_regular hS R hreach (by positivity) (by linarith))
    (by positivity) (by linarith)
    (F.patchReadout_level_depth hS hne hSI ha hcover hmargin)
    (patchReadout_normalTube_injOn hS hreach ha haR)
    (patchReadout_shape hS hreach ha haR) _ n t

/-- The whole fixed reference source region physically equals the closed round shell. -/
theorem patchReadoutReference_region_image :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    (fun x : F.PatchReadoutSource S a ha L => x.val) ''
      (F.patchReadoutReference hS hne hSI hreach ha haR hL hdepth hcover hmargin).collar.region =
      {x : Ambient d | L-a/512 ≤ dist x F.outerBallCenter ∧ dist x F.outerBallCenter ≤ L} := by
  have hdL := F.patchReadout_depth_lt_radius ha hcover
  exact SmoothHoledBall.relativeReference_region_image
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)
    (QuarterNeighborhood.boundary_regular hS R hreach (by positivity) (by linarith))
    (by positivity) (by linarith)
    (F.patchReadout_level_depth hS hne hSI ha hcover hmargin)
    (patchReadout_normalTube_injOn hS hreach ha haR)
    (patchReadout_shape hS hreach ha haR)
end Patch

section ActualReadouts
variable (i : Fin d) {R a L depth : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/4) (hL : 0 < L) (hdepth : 0 ≤ depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth)

abbrev smoothedUpperReadoutFixed := F.patchReadoutFixed (F.upperPatch i) a ha L
abbrev smoothedLowerReadoutFixed := F.patchReadoutFixed (F.lowerPatch i) a ha L

def smoothedUpperReadoutReference :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    TameRelative.Reference
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
      (a/512) (F.smoothedUpperReadoutFixed i ha) :=
  F.patchReadoutReference (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin

def smoothedLowerReadoutReference :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    TameRelative.Reference
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
      (a/512) (F.smoothedLowerReadoutFixed i ha) :=
  F.patchReadoutReference (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin

@[simp] theorem smoothedUpperReadoutReference_base :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedUpperReadoutReference i htame hΓ ha haR hL hdepth hcover hmargin).base =
      F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin := rfl

@[simp] theorem smoothedLowerReadoutReference_base :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedLowerReadoutReference i htame hΓ ha haR hL hdepth hcover hmargin).base =
      F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin := rfl

/-- The canonical upper reference collar is the previously constructed literal occurrence. -/
theorem smoothedUpperReadoutReference_collar_eq (n : RoundBall.Boundary d) (t : Icc (0 : ℝ) (a/512)) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedUpperReadoutReference i htame hΓ ha haR hL hdepth hcover hmargin).collar.map
      (SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction (F.upperPatch i) a ha)
        (w := 2*a/4) (c := F.outerBallCenter) hL n,t) =
    F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth (n,t) := by
  apply Subtype.ext
  exact F.patchReadoutReference_collar_radial (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin n t

/-- The canonical lower reference collar is the previously constructed literal occurrence. -/
theorem smoothedLowerReadoutReference_collar_eq (n : RoundBall.Boundary d) (t : Icc (0 : ℝ) (a/512)) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedLowerReadoutReference i htame hΓ ha haR hL hdepth hcover hmargin).collar.map
      (SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction (F.lowerPatch i) a ha)
        (w := 2*a/4) (c := F.outerBallCenter) hL n,t) =
    F.lowerReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth (n,t) := by
  apply Subtype.ext
  exact F.patchReadoutReference_collar_radial (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin n t

/-- The two actual relative references agree as source occurrences on the
whole closed fixed collar, not only in physical coordinates. -/
theorem smoothedReadoutReference_collars_intoDouble_eq
    (n : RoundBall.Boundary d) (t : Icc (0 : ℝ) (a/512)) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    F.smoothedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover
      ((F.smoothedUpperReadoutReference i htame hΓ ha haR hL hdepth hcover hmargin).collar.map
        (SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction (F.upperPatch i) a ha)
          (w := 2*a/4) (c := F.outerBallCenter) hL n,t)) =
    F.smoothedLowerReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover
      ((F.smoothedLowerReadoutReference i htame hΓ ha haR hL hdepth hcover hmargin).collar.map
        (SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction (F.lowerPatch i) a ha)
          (w := 2*a/4) (c := F.outerBallCenter) hL n,t)) := by
  rw [F.smoothedUpperReadoutReference_collar_eq i htame hΓ ha haR hL hdepth hcover hmargin,
    F.smoothedLowerReadoutReference_collar_eq i htame hΓ ha haR hL hdepth hcover hmargin]
  exact F.readoutClosedCollar_intoDouble_eq ha hcover hmargin i htame hΓ haR hL hdepth (n,t)

end ActualReadouts
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutReference,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutReference_base,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutReference_collar_radial,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutReference_region_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReference,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReference,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReference_collar_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReference_collar_eq,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedReadoutReference_collars_intoDouble_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
