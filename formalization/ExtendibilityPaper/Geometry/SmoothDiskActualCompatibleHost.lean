import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHoles
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHostEmbeddings

/-!
# The actual compatible host and its complete readout embeddings

Both holes are the concrete common-maximum constructions. Their proved
metric sandwiches discharge every hole-containment premise in the generic
host bridge. The construction retains the original two source labels,
including distinct copies of `C`, and the whole common closed outer collar.
No smooth-manifold or annulus assertion is made about the host here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The concrete host uses the two actual compatible holes. -/
abbrev ActualCompatibleHost (X : Set (Ambient d)) (a : ℝ) (ha : 0<a) :=
  F.CompatibleHostSource X (F.compatibleUpperHole i a ha) (F.compatibleLowerHole i a ha)

def actualCompatibleHostPhysical (X : Set (Ambient d)) (a : ℝ) (ha : 0<a) :
    F.ActualCompatibleHost i X a ha → Ambient d := F.compatibleHostPhysical X _ _

abbrev actualCompatibleSharedRegion (X : Set (Ambient d)) (a : ℝ) (ha : 0<a) :=
  F.compatibleHostSharedRegion X (F.compatibleUpperHole i a ha) (F.compatibleLowerHole i a ha)

/-- The full closed inner neighborhood lies in the actual hole interior. -/
theorem eighth_neighborhood_subset_interior_compatibleUpperHole {a : ℝ} (ha : 0<a) :
    cthickening (a/8) (F.upperPatch i)⊆interior (F.compatibleUpperHole i a ha) :=
  (F.eighth_neighborhood_subset_compatibleUpper_strict i a ha).trans
    (interior_maximal (fun _ hz => (show F.compatibleUpperFunction i a ha _<a/4 from hz).le)
      (isOpen_lt (F.contDiff_compatibleUpperFunction i a ha).continuous continuous_const))

theorem eighth_neighborhood_subset_interior_compatibleLowerHole {a : ℝ} (ha : 0<a) :
    cthickening (a/8) (F.lowerPatch i)⊆interior (F.compatibleLowerHole i a ha) :=
  (F.eighth_neighborhood_subset_compatibleLower_strict i a ha).trans
    (interior_maximal (fun _ hz => (show F.compatibleLowerFunction i a ha _<a/4 from hz).le)
      (isOpen_lt (F.contDiff_compatibleLowerFunction i a ha).continuous continuous_const))

theorem compactSpace_actualCompatibleHost {X : Set (Ambient d)}
    (hX : IsCompact X) {a : ℝ} (ha : 0<a) :
    CompactSpace (F.ActualCompatibleHost i X a ha) :=
  DoubledCompactSource.compactSpace_source (hX.diff isOpen_interior) (hX.diff isOpen_interior)

/-- The original `GBC` region is included with all strict-buffer endpoints respected. -/
theorem lower_readout_subset_actualCompatiblePiece {X : Set (Ambient d)} {a : ℝ}
    (ha : 0<a) (hX : (F.configuration i a).support⊆X) :
    (X\(F.configuration i a).support)∪(F.configuration i a).B∪(F.configuration i a).C ⊆
      compatibleHostPiece X (F.compatibleUpperHole i a ha) :=
  F.lower_readout_subset_compatibleHostPiece i ha
    (F.compatibleUpperHole_subset_three_eighths i a ha) hX

theorem upper_readout_subset_actualCompatiblePiece {X : Set (Ambient d)} {a : ℝ}
    (ha : 0<a) (hX : (F.configuration i a).support⊆X) :
    (X\(F.configuration i a).support)∪(F.configuration i a).D∪(F.configuration i a).C ⊆
      compatibleHostPiece X (F.compatibleLowerHole i a ha) :=
  F.upper_readout_subset_compatibleHostPiece i ha
    (F.compatibleLowerHole_subset_three_eighths i a ha) hX

theorem surrounding_subset_actualCompatibleSharedRegion {X : Set (Ambient d)} {a : ℝ}
    (ha : 0<a) :
    X\(F.configuration i a).support⊆F.actualCompatibleSharedRegion i X a ha :=
  F.surrounding_subset_compatibleHostSharedRegion i ha
    (F.compatibleUpperHole_subset_three_eighths i a ha)
    (F.compatibleLowerHole_subset_three_eighths i a ha)

section OuterRegion
variable {a L depth b : ℝ} (ha : 0<a)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

include ha hcover hmargin hb in
theorem closedOuterCollar_mem_actualCompatibleSharedRegion
    (p : ClosedOuterCollar (d := d) a) :
    F.closedOuterCollarPhysical a L p∈
      F.actualCompatibleSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha :=
  F.closedOuterCollar_mem_compatibleHostSharedRegion i ha
    (F.compatibleUpperHole_subset_three_eighths i a ha)
    (F.compatibleLowerHole_subset_three_eighths i a ha) hcover hmargin hb p

include ha hcover hmargin hb in
theorem actualCompatibleSharedRegion_nonempty :
    (F.actualCompatibleSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha).Nonempty :=
  F.compatibleHostSharedRegion_nonempty i ha
    (F.compatibleUpperHole_subset_three_eighths i a ha)
    (F.compatibleLowerHole_subset_three_eighths i a ha) hcover hmargin hb

include ha hcover hmargin hb in
/-- Local physical injectivity is proved for the actual constructed host;
its global physical map still retains distinct source occurrences. -/
theorem actualCompatibleHostPhysical_isLocallyInjective :
    IsLocallyInjective (F.actualCompatibleHostPhysical i
      (closedBall F.outerBallCenter (L+b)) a ha) :=
  F.compatibleHostPhysical_isLocallyInjective_of_inner_trapping i ha isClosed_closedBall
    (F.actualCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
    (fun z hz => (show F.compatibleUpperFunction i a ha z<a/4 from
      F.eighth_neighborhood_subset_compatibleUpper_strict i a ha hz).le)
    (fun z hz => (show F.compatibleLowerFunction i a ha z<a/4 from
      F.eighth_neighborhood_subset_compatibleLower_strict i a ha hz).le)

include ha hcover hmargin hb in
theorem configuration_support_subset_actualCompatibleOuterBall :
    (F.configuration i a).support⊆closedBall F.outerBallCenter (L+b) := by
  rw [F.configuration_support_eq_thickening i ha]
  exact (thickening_mono (by linarith : a≤2*a) _).trans
    (hcover.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall))

include ha hcover hmargin hb in
/-- Every original `C` point has two distinct actual host occurrences,
with no supplied nonemptiness or host-containment premise. -/
theorem exists_distinct_actualCompatible_copies_of_mem_C
    {x : Ambient d} (hx : x∈(F.configuration i a).C) :
    ∃u v : F.ActualCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha,
      F.actualCompatibleHostPhysical i _ a ha u=x ∧
      F.actualCompatibleHostPhysical i _ a ha v=x ∧ u≠v :=
  F.exists_distinct_compatible_copies_of_mem_C i ha
    (F.compatibleUpperHole_subset_three_eighths i a ha)
    (F.compatibleLowerHole_subset_three_eighths i a ha) isClosed_closedBall
    (F.actualCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
    (F.configuration_support_subset_actualCompatibleOuterBall i ha hcover hmargin hb) hx

end OuterRegion

section Readouts
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b) (hbr : b<a/512)

/-- The entire existing upper readout completion, in its actual native copy. -/
def completedUpperReadoutIntoActualCompatibleHost :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b →
        F.ActualCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha :=
  F.completedUpperReadoutIntoCompatibleHost i ha
    (F.compatibleUpperHole_subset_three_eighths i a ha) htame hΓ haR hL hdepth hcover hmargin hb hbr

@[simp] theorem completedUpperReadoutIntoActualCompatibleHost_physical :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀z, F.actualCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
      (F.completedUpperReadoutIntoActualCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr z) =
        (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z := by
  intros
  rfl

theorem completedUpperReadoutIntoActualCompatibleHost_isClosedEmbedding :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding (F.completedUpperReadoutIntoActualCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) :=
  F.completedUpperReadoutIntoCompatibleHost_isClosedEmbedding i ha
    (F.compatibleUpperHole_subset_three_eighths i a ha) htame hΓ haR hL hdepth hcover hmargin hb hbr

/-- The entire existing lower readout completion, in its actual native copy. -/
def completedLowerReadoutIntoActualCompatibleHost :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b →
        F.ActualCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha :=
  F.completedLowerReadoutIntoCompatibleHost i ha
    (F.compatibleLowerHole_subset_three_eighths i a ha) htame hΓ haR hL hdepth hcover hmargin hb hbr

@[simp] theorem completedLowerReadoutIntoActualCompatibleHost_physical :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀z, F.actualCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
      (F.completedLowerReadoutIntoActualCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr z) =
        (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z := by
  intros
  rfl

theorem completedLowerReadoutIntoActualCompatibleHost_isClosedEmbedding :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding (F.completedLowerReadoutIntoActualCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) :=
  F.completedLowerReadoutIntoCompatibleHost_isClosedEmbedding i ha
    (F.compatibleLowerHole_subset_three_eighths i a ha) htame hΓ haR hL hdepth hcover hmargin hb hbr

/-- Both actual completed readouts identify their full original fixed
closed outer collar as the same host source points. -/
theorem completedActualCompatibleReadoutClosedCollar_eq (p : ClosedOuterCollar (d := d) a) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    F.completedUpperReadoutIntoActualCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
      (WorkingCollar.original
        (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b
        (F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p)) =
    F.completedLowerReadoutIntoActualCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
      (WorkingCollar.original
        (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b
        (F.lowerReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p)) :=
  F.completedCompatibleReadoutClosedCollar_eq i ha
    (F.compatibleUpperHole_subset_three_eighths i a ha)
    (F.compatibleLowerHole_subset_three_eighths i a ha)
    htame hΓ haR hL hdepth hcover hmargin hb hbr p

end Readouts
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ActualCompatibleHost,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.actualCompatibleHostPhysical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.actualCompatibleSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.eighth_neighborhood_subset_interior_compatibleUpperHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.eighth_neighborhood_subset_interior_compatibleLowerHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compactSpace_actualCompatibleHost,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lower_readout_subset_actualCompatiblePiece,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upper_readout_subset_actualCompatiblePiece,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.surrounding_subset_actualCompatibleSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.closedOuterCollar_mem_actualCompatibleSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.actualCompatibleSharedRegion_nonempty,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.actualCompatibleHostPhysical_isLocallyInjective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_support_subset_actualCompatibleOuterBall,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_distinct_actualCompatible_copies_of_mem_C,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoActualCompatibleHost,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoActualCompatibleHost_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoActualCompatibleHost_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoActualCompatibleHost,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoActualCompatibleHost_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoActualCompatibleHost_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedActualCompatibleReadoutClosedCollar_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
