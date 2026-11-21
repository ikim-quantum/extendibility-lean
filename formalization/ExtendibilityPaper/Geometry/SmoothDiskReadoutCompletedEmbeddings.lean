import ExtendibilityPaper.Geometry.SmoothDiskReadoutCompletion
import ExtendibilityPaper.Geometry.SmoothDiskReadoutCommonCollar

/-!
# Whole completed readouts in an enlarged native topological double

The target has outer radius L+b and the original quarter-scale smoothed
holes. Each full width-b readout completion embeds into its native piece,
without clipping at the old outer ball. The two original closed outer
collars have exactly the same source occurrence. No identification with
a smooth working completion of the doubled source is asserted here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The concrete enlarged host is a native topological double. -/
abbrev ReadoutCompletionHost (i : Fin d) (a : ℝ) (ha : 0<a) (L b : ℝ) :=
  F.SmoothedDoubleSource i (closedBall F.outerBallCenter (L+b)) a ha

/-- The whole closed buffer fits into the enlarged outer ball and misses
the quarter-scale hole, including both metric boundaries. -/
theorem patchReadout_buffer_subset_enlarged {S : Set (Ambient d)} (hne : S.Nonempty)
    {a L b : ℝ} (ha : 0<a) (hL : 0≤L) (hb : 0≤b) (hba : 8*b≤a) :
    cthickening b (closedBall F.outerBallCenter L \
      interior (QuarterNeighborhood.region S (2*a) (by positivity))) ⊆
    closedBall F.outerBallCenter (L+b) \ interior (QuarterNeighborhood.region S a ha) := by
  have hd := QuarterNeighborhood.half_exterior_buffer_disjoint hne ha
    ((isCompact_closedBall F.outerBallCenter L).diff isOpen_interior)
    (fun _ hx => hx.2) (r := b/2) (by positivity) (by linarith)
  rw [show 2*(b/2)=b by ring] at hd
  intro x hx
  refine ⟨?_,fun hi => disjoint_left.mp hd hx (interior_subset hi)⟩
  have hh := cthickening_subset_of_subset b
    (show closedBall F.outerBallCenter L \ interior (QuarterNeighborhood.region S (2*a) (by positivity)) ⊆
      closedBall F.outerBallCenter L from fun _ h => h.1) hx
  simpa only [cthickening_closedBall hb hL,add_comm b L] using hh

section ActualReadouts
variable (i : Fin d) {R a L depth b : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b) (hbr : b<a/512)

def completedUpperReadoutIntoDouble :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b → F.ReadoutCompletionHost i a ha L b := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  intro z
  exact DoubledCompactSource.left _ _ _ ⟨(F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z,by
    apply F.patchReadout_buffer_subset_enlarged (F.upperPatch_nonempty i) ha hL.le hb (by linarith)
    change _ ∈ cthickening b (F.smoothedUpperComplement i (closedBall F.outerBallCenter L) (2*a) (by positivity))
    rw [← F.smoothedUpperReadoutPoint_completedMap_range i htame hΓ ha haR hL hdepth hcover hmargin hb hbr]
    exact ⟨z,rfl⟩⟩

@[simp] theorem completedUpperReadoutIntoDouble_physical :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀ z, F.smoothedDoublePhysical i (closedBall F.outerBallCenter (L+b)) a ha
      (F.completedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr z) =
      (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z := by
  intros
  rfl

theorem completedUpperReadoutIntoDouble_isClosedEmbedding :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding (F.completedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.compactSpace_smoothedUpperReadoutSource i htame hΓ ha haR hL hdepth hcover
  have hc := F.smoothedUpperReadoutPoint_completedMap_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
  have hcont : Continuous (F.completedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) :=
    (DoubledCompactSource.continuous_left _ _ _).comp (hc.continuous.subtype_mk _)
  apply hcont.isClosedEmbedding
  intro x y he
  apply hc.injective
  exact congrArg (F.smoothedDoublePhysical i (closedBall F.outerBallCenter (L+b)) a ha) he

def completedLowerReadoutIntoDouble :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b → F.ReadoutCompletionHost i a ha L b := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  intro z
  exact DoubledCompactSource.right _ _ _ ⟨(F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z,by
    apply F.patchReadout_buffer_subset_enlarged (F.lowerPatch_nonempty i) ha hL.le hb (by linarith)
    change _ ∈ cthickening b (F.smoothedLowerComplement i (closedBall F.outerBallCenter L) (2*a) (by positivity))
    rw [← F.smoothedLowerReadoutPoint_completedMap_range i htame hΓ ha haR hL hdepth hcover hmargin hb hbr]
    exact ⟨z,rfl⟩⟩

@[simp] theorem completedLowerReadoutIntoDouble_physical :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀ z, F.smoothedDoublePhysical i (closedBall F.outerBallCenter (L+b)) a ha
      (F.completedLowerReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr z) =
      (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z := by
  intros
  rfl

theorem completedLowerReadoutIntoDouble_isClosedEmbedding :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding (F.completedLowerReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadout_source_isManifold i htame hΓ ha haR hL hdepth hcover
  let := F.compactSpace_smoothedLowerReadoutSource i htame hΓ ha haR hL hdepth hcover
  have hc := F.smoothedLowerReadoutPoint_completedMap_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
  have hcont : Continuous (F.completedLowerReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) :=
    (DoubledCompactSource.continuous_right _ _ _).comp (hc.continuous.subtype_mk _)
  apply hcont.isClosedEmbedding
  intro x y he
  apply hc.injective
  exact congrArg (F.smoothedDoublePhysical i (closedBall F.outerBallCenter (L+b)) a ha) he

include hb in
/-- Shared native points stay shared when only the outer ball is enlarged. -/
theorem smoothedSharedRegion_subset_enlarged_ball :
    F.smoothedSharedRegion i (closedBall F.outerBallCenter L) a ha ⊆
      F.smoothedSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha := by
  intro x hx
  exact ⟨⟨⟨(closedBall_subset_closedBall (le_add_of_nonneg_right hb)) hx.1.1.1,hx.1.1.2⟩,
    ⟨(closedBall_subset_closedBall (le_add_of_nonneg_right hb)) hx.1.2.1,hx.1.2.2⟩⟩,hx.2⟩

include hcover hmargin hb in
theorem closedOuterCollar_mem_enlarged_shared (p : ClosedOuterCollar (d := d) a) :
    F.closedOuterCollarPhysical a L p ∈
      F.smoothedSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha :=
  F.smoothedSharedRegion_subset_enlarged_ball i ha hb
    (F.closedOuterCollar_mem_shared ha hcover hmargin i p)

/-- Equality in the enlarged shared region identifies the actual source occurrences. -/
theorem completedReadouts_eq_of_shared :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀ (u : WorkingCollar.Completion
        (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b)
      (v : WorkingCollar.Completion
        (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b),
      (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b u = (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b v →
      (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b u ∈
        F.smoothedSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha →
      F.completedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr u =
        F.completedLowerReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr v := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  intro u v he hG
  apply Subtype.ext
  change ((F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b u,
      infDist ((F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b u)
        (F.smoothedSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha)) =
    ((F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b v,
      -infDist ((F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b v)
        (F.smoothedSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha))
  rw [← he,infDist_zero_of_mem hG,neg_zero]

/-- The entire common closed outer collar agrees in the enlarged host,
including its full inward endpoint and its seam. -/
theorem completedReadoutClosedCollar_eq (p : ClosedOuterCollar (d := d) a) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    F.completedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
      (WorkingCollar.original
        (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b
        (F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p)) =
    F.completedLowerReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
      (WorkingCollar.original
        (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b
        (F.lowerReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p)) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  apply F.completedReadouts_eq_of_shared i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
  · simp only [TameParameterSpace.Point.completedMap_original,
      smoothedUpperReadoutPoint_map,smoothedLowerReadoutPoint_map,
      upperReadoutClosedCollar_val,lowerReadoutClosedCollar_val]
  · simpa only [TameParameterSpace.Point.completedMap_original,
      smoothedUpperReadoutPoint_map,upperReadoutClosedCollar_val,closedOuterCollarPhysical] using
      F.closedOuterCollar_mem_enlarged_shared i ha hcover hmargin hb p

/-- A common occurrence of the whole original fixed closed collar. -/
def completedCommonReadoutClosedCollar (p : ClosedOuterCollar (d := d) a) :
    F.ReadoutCompletionHost i a ha L b := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.completedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
    (WorkingCollar.original
        (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b
        (F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p))

@[simp] theorem completedCommonReadoutClosedCollar_physical (p : ClosedOuterCollar (d := d) a) :
    F.smoothedDoublePhysical i (closedBall F.outerBallCenter (L+b)) a ha
      (F.completedCommonReadoutClosedCollar i htame hΓ ha haR hL hdepth hcover hmargin hb hbr p) =
      F.closedOuterCollarPhysical a L p := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  change F.smoothedDoublePhysical i (closedBall F.outerBallCenter (L+b)) a ha
    (F.completedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr _) = _
  rw [F.completedUpperReadoutIntoDouble_physical,
    TameParameterSpace.Point.completedMap_original,smoothedUpperReadoutPoint_map]
  rfl

theorem completedCommonReadoutClosedCollar_range_subset :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    range (F.completedCommonReadoutClosedCollar i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) ⊆
      range (F.completedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) ∩
      range (F.completedLowerReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  rintro z ⟨p,rfl⟩
  exact ⟨⟨_,rfl⟩,⟨_,(F.completedReadoutClosedCollar_eq i htame hΓ ha haR hL hdepth hcover hmargin hb hbr p).symm⟩⟩

end ActualReadouts

open Lean Elab Command in
run_cmd do
  for decl in #[``patchReadout_buffer_subset_enlarged, ``completedUpperReadoutIntoDouble, ``completedUpperReadoutIntoDouble_physical, ``completedUpperReadoutIntoDouble_isClosedEmbedding, ``completedLowerReadoutIntoDouble, ``completedLowerReadoutIntoDouble_physical, ``completedLowerReadoutIntoDouble_isClosedEmbedding,
      ``smoothedSharedRegion_subset_enlarged_ball,
      ``closedOuterCollar_mem_enlarged_shared,
      ``completedReadouts_eq_of_shared,
      ``completedReadoutClosedCollar_eq,
      ``completedCommonReadoutClosedCollar,
      ``completedCommonReadoutClosedCollar_physical,
      ``completedCommonReadoutClosedCollar_range_subset] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
