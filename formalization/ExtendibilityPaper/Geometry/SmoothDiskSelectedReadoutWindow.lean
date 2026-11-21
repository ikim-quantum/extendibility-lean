import ExtendibilityPaper.Geometry.SmoothDiskReadoutReferences
import ExtendibilityPaper.Geometry.SelectedWitnessImageBounds
import ExtendibilityPaper.MainScaleConstants

/-!
# Selected witnesses of the actual smoothed readouts stay in the round window

The original holed-ball source is contained in the closed outer ball. Its
moving inner boundary has the proved a/256 margin, while the fixed outer
boundary contributes no exterior witness points. Thus the strict selected
2r witness stays in the original window at every common main scale. Physical
injectivity follows separately from the existing full-completion embedding.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open WorkingCollar
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
section Patch
variable {S : Set (Ambient d)} (hS : IsCompact S) (hne : S.Nonempty)
  (hSI : S ⊆ F.image) {R a L depth : ℝ}
  (hreach : HasReach S R) (ha : 0 < a) (haR : a ≤ R/4)
  (hL : 0 < L) (hdepth : 0 ≤ depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth)

/-- The physical original source lies in the same closed round window. -/
theorem patchReadoutPoint_range_subset_window :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    range (F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin).f.map ⊆
      closedBall F.outerBallCenter L := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  rintro _ ⟨x,rfl⟩
  change x.val ∈ closedBall F.outerBallCenter L
  have hx := x.property
  change x.val ∈ {z | SmoothHoledBall.definingFunction (patchReadoutFunction S a ha)
    (2*a/4) F.outerBallCenter L z ≤ 0} at hx
  rw [F.patchReadout_sublevel_eq_complement hS hne hSI hreach ha haR hL hdepth hcover] at hx
  exact hx.1

/-- A boundary point outside the fixed outer sphere is on the inner level,
where the actual smoothing leaves the required physical margin. -/
theorem patchReadoutPoint_moving_boundary_mem_window {w : ℝ} (hw : w ≤ a/256) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    ∀ n, n ∉ F.patchReadoutFixed S a ha L →
      (F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin).f.map
        ((F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).boundary.inclusion n) ∈
      closedBall F.outerBallCenter (L-w) := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  intro n hn
  change n.val ∈ closedBall F.outerBallCenter (L-w)
  have hz := n.property
  change n.val ∈ {z | SmoothHoledBall.definingFunction (patchReadoutFunction S a ha)
    (2*a/4) F.outerBallCenter L z = 0} at hz
  rw [SmoothHoledBall.zero_level_eq hL] at hz
  have hi : patchReadoutFunction S a ha n.val = 2*a/4 := hz.resolve_right hn
  exact (closedBall_subset_closedBall (by linarith : L-2*(a/512) ≤ L-w))
    (F.patchReadout_level_depth hS hne hSI ha hcover hmargin hi)

/-- Only the selected exterior collar is claimed to stay inside the ball;
the unselected exterior collar of the fixed sphere is excluded. -/
theorem patchReadoutPoint_selected_image_subset_window (β : ℝ) {w : ℝ} (hw : w ≤ a/256) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    (F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin).completedMap β ''
      selectedWitnessRegion
        (F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).boundary
        β (F.patchReadoutFixed S a ha L) w ⊆ closedBall F.outerBallCenter L := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  exact TameParameterSpace.Point.completedMap_selectedWitness_subset_closedBall
    (F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin)
    β (F.patchReadoutFixed S a ha L) w F.outerBallCenter L
    (F.patchReadoutPoint_range_subset_window hS hne hSI hreach ha haR hL hdepth hcover hmargin)
    (F.patchReadoutPoint_moving_boundary_mem_window hS hne hSI hreach ha haR hL hdepth hcover hmargin hw)

/-- The selected physical witness is injective because the entire actual
completed physical map already has a proved closed embedding. -/
theorem patchReadoutPoint_selected_injOn {β : ℝ} (hβ : 0≤β) (hβR : β<a/512) (w : ℝ) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    InjOn ((F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin).completedMap β)
      (selectedWitnessRegion
        (F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).boundary
        β (F.patchReadoutFixed S a ha L) w) := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  exact (F.patchReadoutPoint_completedMap_isClosedEmbedding hS hne hSI hreach ha haR
    hL hdepth hcover hmargin hβ hβR).injective.injOn

variable {r : ℝ} (hr : 0<r)
  (hscale : r ≤ (MainScales.constants d).macroscopic*(a/512))

include hr hscale in
/-- The strict 2r selected witness on the 8r completion uses precisely the
common main scale at the actual tame readout radius a/512. -/
theorem patchReadoutPoint_selected_image_subset_window_mainScale :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    (F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin).completedMap (8*r) ''
      selectedWitnessRegion
        (F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).boundary
        (8*r) (F.patchReadoutFixed S a ha L) (2*r) ⊆ closedBall F.outerBallCenter L := by
  have hb := MainScales.constants_working_width_lt hr hscale
  exact F.patchReadoutPoint_selected_image_subset_window hS hne hSI hreach ha haR
    hL hdepth hcover hmargin (8*r) (by linarith)

include hr hscale in
theorem patchReadoutPoint_selected_injOn_mainScale :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    InjOn ((F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin).completedMap (8*r))
      (selectedWitnessRegion
        (F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).boundary
        (8*r) (F.patchReadoutFixed S a ha L) (2*r)) := by
  exact F.patchReadoutPoint_selected_injOn hS hne hSI hreach ha haR hL hdepth hcover hmargin
    (by positivity) (MainScales.constants_working_width_lt hr hscale) (2*r)

end Patch

section ActualReadouts
variable (i : Fin d) {R a L depth : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/4) (hL : 0 < L) (hdepth : 0 ≤ depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth) {r : ℝ} (hr : 0<r)
  (hscale : r ≤ (MainScales.constants d).macroscopic*(a/512))

include hr hscale in
/-- The actual upper selected witness stays in the original closed ball. -/
theorem smoothedUpperReadoutPoint_selected_image_subset_window :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap (8*r) ''
      selectedWitnessRegion (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
        (8*r) (F.smoothedUpperReadoutFixed (L:=L) i ha) (2*r) ⊆ closedBall F.outerBallCenter L :=
  F.patchReadoutPoint_selected_image_subset_window_mainScale (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin hr hscale

include hr hscale in
/-- Physical injectivity of the actual upper selected witness. -/
theorem smoothedUpperReadoutPoint_selected_injOn :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    InjOn ((F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap (8*r))
      (selectedWitnessRegion (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
        (8*r) (F.smoothedUpperReadoutFixed (L:=L) i ha) (2*r)) :=
  F.patchReadoutPoint_selected_injOn_mainScale (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin hr hscale

include hr hscale in
/-- The actual lower selected witness stays in the original closed ball. -/
theorem smoothedLowerReadoutPoint_selected_image_subset_window :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap (8*r) ''
      selectedWitnessRegion (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
        (8*r) (F.smoothedLowerReadoutFixed (L:=L) i ha) (2*r) ⊆ closedBall F.outerBallCenter L :=
  F.patchReadoutPoint_selected_image_subset_window_mainScale (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin hr hscale

include hr hscale in
/-- Physical injectivity of the actual lower selected witness. -/
theorem smoothedLowerReadoutPoint_selected_injOn :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    InjOn ((F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap (8*r))
      (selectedWitnessRegion (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
        (8*r) (F.smoothedLowerReadoutFixed (L:=L) i ha) (2*r)) :=
  F.patchReadoutPoint_selected_injOn_mainScale (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin hr hscale

end ActualReadouts
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutPoint_range_subset_window,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutPoint_moving_boundary_mem_window,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutPoint_selected_image_subset_window,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutPoint_selected_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutPoint_selected_image_subset_window_mainScale,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutPoint_selected_injOn_mainScale,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutPoint_selected_image_subset_window,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutPoint_selected_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutPoint_selected_image_subset_window,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutPoint_selected_injOn] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
