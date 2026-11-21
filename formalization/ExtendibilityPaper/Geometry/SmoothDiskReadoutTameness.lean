import ExtendibilityPaper.Geometry.SmoothDiskReadoutManifolds
import ExtendibilityPaper.Geometry.SmoothHoledBallTameness

/-!
# Quantitative tameness of the actual smoothed readout sources

All inputs to the holed-ball collar theorem are derived from the original
patch reach, the fixed convolution smoothing, and an actual containing
outer ball. The readout radius is the uniform value a/512.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable {S : Set (Ambient d)} (hS : IsCompact S) (hne : S.Nonempty)
  (hSI : S ⊆ F.image) {R a L depth : ℝ}
  (hreach : HasReach S R) (ha : 0 < a) (haR : a ≤ R/4)
  (hL : 0 < L) (hdepth : 0 ≤ depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))

include hS hne hSI hcover in
/-- The closed hole lies inside the buffered outer ball, not merely the outer ball. -/
theorem patchReadout_hole_subset_bufferedBall :
    {z | patchReadoutFunction S a ha z ≤ 2*a/4} ⊆ ball F.outerBallCenter (L-depth) := by
  have hs := (QuarterNeighborhood.region_trapping hS hne (2*a) (by positivity)).2
  have ht : cthickening (2*a/4+2*a/4096) S ⊆ thickening (2*a) S :=
    cthickening_subset_thickening' (by positivity) (by linarith) _
  exact (hs.trans ht).trans ((thickening_subset_of_subset _ hSI).trans hcover)

include ha hcover in
/-- The actual disk center witnesses that the collar margin is below the outer radius. -/
theorem patchReadout_depth_lt_radius : depth < L := by
  have hc : F.outerBallCenter ∈ thickening (2*a) F.image :=
    mem_thickening_iff.mpr ⟨F.outerBallCenter,F.outerBallCenter_mem_image,by simpa using (show 0 < 2*a by positivity)⟩
  have hh := hcover hc
  simp only [mem_ball,dist_self] at hh
  linarith

include hS hne hSI hcover in
/-- The original outer margin gives the exact twice-radius component separation. -/
theorem patchReadout_level_depth (hmargin : a/256 ≤ depth) :
    {z | patchReadoutFunction S a ha z = 2*a/4} ⊆
      closedBall F.outerBallCenter (L-2*(a/512)) := by
  intro z hz
  have hh := F.patchReadout_hole_subset_bufferedBall hS hne hSI ha hcover
    (show patchReadoutFunction S a ha z ≤ 2*a/4 from hz.le)
  change dist z F.outerBallCenter ≤ L-2*(a/512)
  change dist z F.outerBallCenter < L-depth at hh
  linarith

include hS hreach haR in
omit F [NeZero d] in
/-- The actual quarter-neighborhood normal tube at scale 2a contains the chosen strip. -/
theorem patchReadout_normalTube_injOn :
    InjOn (NormalTube.normalMap
      (fun z : {z : Ambient d | patchReadoutFunction S a ha z = 2*a/4} => z.val)
      (fun z => SmoothLevel.normal (patchReadoutFunction S a ha) z.val))
      (univ ×ˢ Ioo (-(a/512)) (a/512)) := by
  have h := QuarterNeighborhood.normalMap_tube_injOn hS R hreach
    (show 0 < 2*a by positivity) (by linarith)
  apply h.mono
  intro p hp
  exact ⟨hp.1,by constructor <;> linarith [hp.2.1,hp.2.2]⟩

include hS hreach haR in
omit F [NeZero d] in
/-- The actual normal derivative leaves quantitative room at radius a/512. -/
theorem patchReadout_normal_fderiv_bound (z : Ambient d)
    (hz : patchReadoutFunction S a ha z = 2*a/4) :
    (a/512) * ‖fderiv ℝ (SmoothLevel.normal (patchReadoutFunction S a ha)) z‖ ≤ 1 := by
  have hz' : z ∈ frontier (QuarterNeighborhood.region S (2*a) (by positivity)) := by
    rw [QuarterNeighborhood.frontier_region hS R hreach (by positivity) (by linarith)]
    exact hz
  have hh := (QuarterNeighborhood.frontier_regular hS R hreach
    (show 0 < 2*a by positivity) (by linarith) hz').2.2
  have hb := mul_le_mul_of_nonneg_left hh (show 0 ≤ a/512 by positivity)
  have hc : (a/512)*(128/(2*a)) = (1/8 : ℝ) := by field_simp; ring
  rw [hc] at hb
  exact hb.trans (by norm_num)


/-- The actual smoothed patch readout is tame at the dimension-independent
radius a/512. The collar is constructed from its physical normal tube. -/
theorem patchReadoutImmersion_isTame (hmargin : a/256 ≤ depth) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    (F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).IsTame (a/512) := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  have hdL := F.patchReadout_depth_lt_radius ha hcover
  exact SmoothHoledBall.isTame_of_normal_fderiv_bound
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover)
    (QuarterNeighborhood.boundary_regular hS R hreach (by positivity) (by linarith))
    (show 0 < a/512 by positivity) (by linarith)
    (F.patchReadout_level_depth hS hne hSI ha hcover hmargin)
    (patchReadout_normalTube_injOn hS hreach ha haR)
    (patchReadout_normal_fderiv_bound hS hreach ha haR)

section ActualReadouts
variable (i : Fin d) (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)

/-- The actual upper smoothed readout source has the proved uniform tame radius. -/
theorem smoothedUpperReadoutImmersion_isTame (hmargin : a/256 ≤ depth) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).IsTame (a/512) :=
  F.patchReadoutImmersion_isTame (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin

/-- The actual lower smoothed readout source has the same proved uniform tame radius. -/
theorem smoothedLowerReadoutImmersion_isTame (hmargin : a/256 ≤ depth) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).IsTame (a/512) :=
  F.patchReadoutImmersion_isTame (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin
end ActualReadouts

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``patchReadout_hole_subset_bufferedBall,
      ``patchReadout_depth_lt_radius,
      ``patchReadout_level_depth,
      ``patchReadout_normalTube_injOn,
      ``patchReadout_normal_fderiv_bound,
      ``patchReadoutImmersion_isTame,
      ``smoothedUpperReadoutImmersion_isTame,
      ``smoothedLowerReadoutImmersion_isTame] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
