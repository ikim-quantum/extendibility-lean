import ExtendibilityPaper.Geometry.SmoothDiskReadoutTameness
import ExtendibilityPaper.Geometry.RegularSublevelCompletion
import ExtendibilityPaper.Geometry.TameParameterCollar
import ExtendibilityPaper.Geometry.SmoothHoledBallOuterCollar

/-!
# Entire completed sources of the actual smoothed disk readouts

The readout point uses the constructed holed-ball immersion, its actual
normalized-gradient normal and its proved smooth collar. Its full completed
physical map is a closed embedding onto the closed buffer of the literal
readout, including the closed outer collar endpoint.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
section Patch

variable {S : Set (Ambient d)} (hS : IsCompact S) (hne : S.Nonempty)
  (hSI : S ⊆ F.image) {R a L depth : ℝ}
  (hreach : HasReach S R) (ha : 0 < a) (haR : a ≤ R/4)
  (hL : 0 < L) (hdepth : 0 ≤ depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth)

abbrev patchReadoutDefiningFunction (S : Set (Ambient d)) (a : ℝ) (ha : 0 < a) (L : ℝ) :=
  SmoothHoledBall.definingFunction (patchReadoutFunction S a ha) (2*a/4) F.outerBallCenter L

theorem contDiff_patchReadoutDefiningFunction :
    ContDiff ℝ ∞ (F.patchReadoutDefiningFunction S a ha L) :=
  SmoothHoledBall.contDiff_definingFunction
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) _ _ _

include hS hne hSI hL hdepth hcover in
theorem isCompact_patchReadoutSource :
    IsCompact {z | F.patchReadoutDefiningFunction S a ha L z ≤ 0} :=
  SmoothHoledBall.isCompact_source
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)

include hL in
theorem patchReadoutSource_nonempty :
    {z | F.patchReadoutDefiningFunction S a ha L z ≤ 0}.Nonempty := by
  obtain ⟨z,hz⟩ := SmoothHoledBall.zero_level_nonempty
    (g := patchReadoutFunction S a ha) (w := 2*a/4) (c := F.outerBallCenter) hL
  exact ⟨z,hz.le⟩

include hS hne hSI hreach haR hL hdepth hcover in
theorem patchReadout_zero_regular
    (z : {z : Ambient d | F.patchReadoutDefiningFunction S a ha L z=0}) :
    0 < ‖fderiv ℝ (F.patchReadoutDefiningFunction S a ha L) z.val‖ :=
  SmoothHoledBall.norm_fderiv_pos_zero
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)
    (QuarterNeighborhood.boundary_regular hS R hreach (by positivity) (by linarith)) z

include hS hne hSI hreach haR hL hdepth hcover hmargin in
theorem patchReadout_full_normalTube_injOn :
    InjOn (NormalTube.normalMap
      (Subtype.val : {z : Ambient d | F.patchReadoutDefiningFunction S a ha L z=0} → Ambient d)
      (fun z => SmoothLevel.normal (F.patchReadoutDefiningFunction S a ha L) z.val))
      (univ ×ˢ Ioo (-(a/512)) (a/512)) := by
  have hdL := F.patchReadout_depth_lt_radius ha hcover
  exact SmoothHoledBall.normalMap_injOn
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)
    (QuarterNeighborhood.boundary_regular hS R hreach (by positivity) (by linarith))
    (by positivity) (by linarith)
    (F.patchReadout_level_depth hS hne hSI ha hcover hmargin)
    (patchReadout_normalTube_injOn hS hreach ha haR)

/-- The actual tame parameter for the smoothed patch readout. Both its
normal field and its collar are the ones constructed for the literal holed ball. -/
def patchReadoutPoint :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    TameParameterSpace.Point
      (F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).boundary (a/512) := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let hg := QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)
  let hh := F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover
  let hreg := QuarterNeighborhood.boundary_regular hS R hreach (show 0<2*a by positivity) (by linarith)
  have hdL := F.patchReadout_depth_lt_radius ha hcover
  have hrL : a/512≤L := by linarith
  exact SmoothHoledBall.point_of_normal_fderiv_bound hg hL hh hreg
    (by positivity) hrL (F.patchReadout_level_depth hS hne hSI ha hcover hmargin)
    (patchReadout_normalTube_injOn hS hreach ha haR)
    (patchReadout_normal_fderiv_bound hS hreach ha haR)

@[simp] theorem patchReadoutPoint_map (x : F.PatchReadoutSource S a ha L) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    (F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin).f.map x=x.val := rfl

/-- The full completion is embedded globally, not only on its original readout. -/
theorem patchReadoutPoint_completedMap_isClosedEmbedding {b : ℝ} (hb : 0≤b) (hbr : b<a/512) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    IsClosedEmbedding
      ((F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin).completedMap b) := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  exact SmoothSublevel.extendedMap_isClosedEmbedding
    (F.contDiff_patchReadoutDefiningFunction ha)
    (F.patchReadout_zero_regular hS hne hSI hreach ha haR hL hdepth hcover)
    (F.patchReadout_full_normalTube_injOn hS hne hSI hreach ha haR hL hdepth hcover hmargin)
    hb hbr (F.isCompact_patchReadoutSource hS hne hSI ha hL hdepth hcover)

/-- Its range is the exact closed buffer of the literal smoothed readout. -/
theorem patchReadoutPoint_completedMap_range {b : ℝ} (hb : 0≤b) (hbr : b<a/512) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    range ((F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin).completedMap b) =
      cthickening b (closedBall F.outerBallCenter L \
        interior (QuarterNeighborhood.region S (2*a) (by positivity))) := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  rw [← F.patchReadout_sublevel_eq_complement hS hne hSI hreach ha haR hL hdepth hcover]
  exact SmoothSublevel.range_extendedMap
    (F.contDiff_patchReadoutDefiningFunction ha)
    (F.patchReadout_zero_regular hS hne hSI hreach ha haR hL hdepth hcover)
    (F.patchReadout_full_normalTube_injOn hS hne hSI hreach ha haR hL hdepth hcover hmargin)
    hb hbr (F.isCompact_patchReadoutSource hS hne hSI ha hL hdepth hcover)
    (F.patchReadoutSource_nonempty ha hL)

/-- An actual homeomorphism of the whole completed source onto that buffer. -/
def patchReadoutCompletionHomeomorph {b : ℝ} (hb : 0≤b) (hbr : b<a/512) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).boundary b ≃ₜ
      cthickening b (closedBall F.outerBallCenter L \
        interior (QuarterNeighborhood.region S (2*a) (by positivity))) := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  exact (F.patchReadoutPoint_completedMap_isClosedEmbedding hS hne hSI hreach ha haR hL hdepth
    hcover hmargin hb hbr).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (F.patchReadoutPoint_completedMap_range hS hne hSI hreach ha haR hL hdepth
        hcover hmargin hb hbr))

@[simp] theorem patchReadoutCompletionHomeomorph_apply {b : ℝ} (hb : 0≤b) (hbr : b<a/512) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    ∀ z, (F.patchReadoutCompletionHomeomorph hS hne hSI hreach ha haR hL hdepth hcover hmargin hb hbr z).val =
      (F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin).completedMap b z := by
  intros
  rfl

include hS hne hSI hL hdepth hcover in
/-- Compactness is inherited from the actual closed holed-ball subset. -/
theorem compactSpace_patchReadoutSource :
    CompactSpace (F.PatchReadoutSource S a ha L) :=
  isCompact_iff_compactSpace.mp (F.isCompact_patchReadoutSource hS hne hSI ha hL hdepth hcover)

include hL in
/-- The actual outer sphere supplies a point of the readout source. -/
theorem nonempty_patchReadoutSource : Nonempty (F.PatchReadoutSource S a ha L) := by
  obtain ⟨x,hx⟩ := F.patchReadoutSource_nonempty (S := S) ha hL
  exact ⟨⟨x,hx⟩⟩

end Patch

section ActualReadouts
variable (i : Fin d) {R a L depth : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/4) (hL : 0 < L) (hdepth : 0 ≤ depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth)

/-- The actual upper readout as a tame parameter, retaining both boundary components. -/
def smoothedUpperReadoutPoint :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    TameParameterSpace.Point
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary (a/512) :=
  F.patchReadoutPoint (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin

@[simp] theorem smoothedUpperReadoutPoint_map (x : F.SmoothedUpperReadoutSource i a ha L) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).f.map x=x.val := rfl

theorem smoothedUpperReadoutPoint_completedMap_isClosedEmbedding {b : ℝ} (hb : 0≤b) (hbr : b<a/512) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding ((F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b) :=
  F.patchReadoutPoint_completedMap_isClosedEmbedding (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin hb hbr

theorem smoothedUpperReadoutPoint_completedMap_range {b : ℝ} (hb : 0≤b) (hbr : b<a/512) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    range ((F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b) =
      cthickening b (F.smoothedUpperComplement i (closedBall F.outerBallCenter L)
        (2*a) (by positivity)) :=
  F.patchReadoutPoint_completedMap_range (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin hb hbr

def smoothedUpperReadoutCompletionHomeomorph {b : ℝ} (hb : 0≤b) (hbr : b<a/512) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b ≃ₜ
      cthickening b (F.smoothedUpperComplement i (closedBall F.outerBallCenter L)
        (2*a) (by positivity)) :=
  F.patchReadoutCompletionHomeomorph (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin hb hbr

@[simp] theorem smoothedUpperReadoutCompletionHomeomorph_apply {b : ℝ} (hb : 0≤b) (hbr : b<a/512) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀ z, (F.smoothedUpperReadoutCompletionHomeomorph i htame hΓ ha haR hL hdepth hcover hmargin hb hbr z).val =
      (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z := by
  intros
  rfl

/-- The actual lower readout as a tame parameter, retaining both boundary components. -/
def smoothedLowerReadoutPoint :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    TameParameterSpace.Point
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary (a/512) :=
  F.patchReadoutPoint (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin

@[simp] theorem smoothedLowerReadoutPoint_map (x : F.SmoothedLowerReadoutSource i a ha L) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).f.map x=x.val := rfl

theorem smoothedLowerReadoutPoint_completedMap_isClosedEmbedding {b : ℝ} (hb : 0≤b) (hbr : b<a/512) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding ((F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b) :=
  F.patchReadoutPoint_completedMap_isClosedEmbedding (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin hb hbr

theorem smoothedLowerReadoutPoint_completedMap_range {b : ℝ} (hb : 0≤b) (hbr : b<a/512) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    range ((F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b) =
      cthickening b (F.smoothedLowerComplement i (closedBall F.outerBallCenter L)
        (2*a) (by positivity)) :=
  F.patchReadoutPoint_completedMap_range (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin hb hbr

def smoothedLowerReadoutCompletionHomeomorph {b : ℝ} (hb : 0≤b) (hbr : b<a/512) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b ≃ₜ
      cthickening b (F.smoothedLowerComplement i (closedBall F.outerBallCenter L)
        (2*a) (by positivity)) :=
  F.patchReadoutCompletionHomeomorph (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin hb hbr

@[simp] theorem smoothedLowerReadoutCompletionHomeomorph_apply {b : ℝ} (hb : 0≤b) (hbr : b<a/512) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀ z, (F.smoothedLowerReadoutCompletionHomeomorph i htame hΓ ha haR hL hdepth hcover hmargin hb hbr z).val =
      (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z := by
  intros
  rfl

end ActualReadouts

open Lean Elab Command in
run_cmd do
  for decl in #[``contDiff_patchReadoutDefiningFunction, ``isCompact_patchReadoutSource,
      ``patchReadoutSource_nonempty, ``patchReadout_zero_regular, ``patchReadout_full_normalTube_injOn,
      ``patchReadoutPoint, ``patchReadoutPoint_map, ``patchReadoutPoint_completedMap_isClosedEmbedding,
      ``patchReadoutPoint_completedMap_range, ``patchReadoutCompletionHomeomorph,
      ``patchReadoutCompletionHomeomorph_apply,
      ``compactSpace_patchReadoutSource,
      ``nonempty_patchReadoutSource,
      ``smoothedUpperReadoutPoint,
      ``smoothedUpperReadoutPoint_map,
      ``smoothedUpperReadoutPoint_completedMap_isClosedEmbedding,
      ``smoothedUpperReadoutPoint_completedMap_range,
      ``smoothedUpperReadoutCompletionHomeomorph,
      ``smoothedUpperReadoutCompletionHomeomorph_apply,
      ``smoothedLowerReadoutPoint,
      ``smoothedLowerReadoutPoint_map,
      ``smoothedLowerReadoutPoint_completedMap_isClosedEmbedding,
      ``smoothedLowerReadoutPoint_completedMap_range,
      ``smoothedLowerReadoutCompletionHomeomorph,
      ``smoothedLowerReadoutCompletionHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
