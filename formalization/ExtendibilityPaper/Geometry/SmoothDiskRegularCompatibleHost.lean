import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHoles
import ExtendibilityPaper.Geometry.DoubledSourceCopyCharts
import ExtendibilityPaper.Geometry.DoubledSourcePhysicalWindow
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHostEmbeddings

/-!
# The actual compatible host and its complete readout embeddings

Both holes use the final universally chosen regular smoothing radius at level `a/4`. Their proved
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

/-- The final universal smoothing radius satisfies the original host margin. -/
theorem regularCompatibleQuarterUpperHole_subset_three_eighths {a : ℝ} (ha : 0<a) :
    F.regularCompatibleUpperHole i (a/4) (by positivity) ⊆ thickening (3*a/8) (F.upperPatch i) := by
  convert F.compatibleUpperHoleAtRadius_subset_three_halves i _ _
    (CompatibleSmoothingScale.budgets (by positivity : 0<a/4)).1 using 1 <;> try rfl
  congr 1
  ring

theorem regularCompatibleQuarterLowerHole_subset_three_eighths {a : ℝ} (ha : 0<a) :
    F.regularCompatibleLowerHole i (a/4) (by positivity) ⊆ thickening (3*a/8) (F.lowerPatch i) := by
  convert F.compatibleLowerHoleAtRadius_subset_three_halves i _ _
    (CompatibleSmoothingScale.budgets (by positivity : 0<a/4)).1 using 1 <;> try rfl
  congr 1
  ring

theorem eighth_neighborhood_subset_regularCompatibleUpper_strict {a : ℝ} (ha : 0<a) :
    cthickening (a/8) (F.upperPatch i) ⊆
      {z | F.regularCompatibleUpperFunction i (a/4) (by positivity) z<a/4} := by
  convert F.half_neighborhood_subset_compatibleUpper_strict i _ _
    (by positivity : 0<a/4) (CompatibleSmoothingScale.budgets (by positivity : 0<a/4)).1 using 1 <;> try rfl
  congr 1
  ring

theorem eighth_neighborhood_subset_regularCompatibleLower_strict {a : ℝ} (ha : 0<a) :
    cthickening (a/8) (F.lowerPatch i) ⊆
      {z | F.regularCompatibleLowerFunction i (a/4) (by positivity) z<a/4} := by
  convert F.half_neighborhood_subset_compatibleLower_strict i _ _
    (by positivity : 0<a/4) (CompatibleSmoothingScale.budgets (by positivity : 0<a/4)).1 using 1 <;> try rfl
  congr 1
  ring

/-- The concrete host uses the two actual compatible holes. -/
abbrev RegularCompatibleHost (X : Set (Ambient d)) (a : ℝ) (ha : 0<a) :=
  F.CompatibleHostSource X (F.regularCompatibleUpperHole i (a/4) (by positivity)) (F.regularCompatibleLowerHole i (a/4) (by positivity))

def regularCompatibleHostPhysical (X : Set (Ambient d)) (a : ℝ) (ha : 0<a) :
    F.RegularCompatibleHost i X a ha → Ambient d := F.compatibleHostPhysical X _ _

abbrev regularCompatibleSharedRegion (X : Set (Ambient d)) (a : ℝ) (ha : 0<a) :=
  F.compatibleHostSharedRegion X (F.regularCompatibleUpperHole i (a/4) (by positivity)) (F.regularCompatibleLowerHole i (a/4) (by positivity))

/-- The full closed inner neighborhood lies in the actual hole interior. -/
theorem eighth_neighborhood_subset_interior_regularCompatibleUpperHole {a : ℝ} (ha : 0<a) :
    cthickening (a/8) (F.upperPatch i)⊆interior (F.regularCompatibleUpperHole i (a/4) (by positivity)) :=
  (F.eighth_neighborhood_subset_regularCompatibleUpper_strict i ha).trans
    (interior_maximal (fun _ hz => (show F.regularCompatibleUpperFunction i (a/4) (by positivity) _<a/4 from hz).le)
      (isOpen_lt (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)).continuous continuous_const))

theorem eighth_neighborhood_subset_interior_regularCompatibleLowerHole {a : ℝ} (ha : 0<a) :
    cthickening (a/8) (F.lowerPatch i)⊆interior (F.regularCompatibleLowerHole i (a/4) (by positivity)) :=
  (F.eighth_neighborhood_subset_regularCompatibleLower_strict i ha).trans
    (interior_maximal (fun _ hz => (show F.regularCompatibleLowerFunction i (a/4) (by positivity) _<a/4 from hz).le)
      (isOpen_lt (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)).continuous continuous_const))

theorem compactSpace_regularCompatibleHost {X : Set (Ambient d)}
    (hX : IsCompact X) {a : ℝ} (ha : 0<a) :
    CompactSpace (F.RegularCompatibleHost i X a ha) :=
  DoubledCompactSource.compactSpace_source (hX.diff isOpen_interior) (hX.diff isOpen_interior)

/-- The original `GBC` region is included with all strict-buffer endpoints respected. -/
theorem lower_readout_subset_regularCompatiblePiece {X : Set (Ambient d)} {a : ℝ}
    (ha : 0<a) (hX : (F.configuration i a).support⊆X) :
    (X\(F.configuration i a).support)∪(F.configuration i a).B∪(F.configuration i a).C ⊆
      compatibleHostPiece X (F.regularCompatibleUpperHole i (a/4) (by positivity)) :=
  F.lower_readout_subset_compatibleHostPiece i ha
    (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha) hX

theorem upper_readout_subset_regularCompatiblePiece {X : Set (Ambient d)} {a : ℝ}
    (ha : 0<a) (hX : (F.configuration i a).support⊆X) :
    (X\(F.configuration i a).support)∪(F.configuration i a).D∪(F.configuration i a).C ⊆
      compatibleHostPiece X (F.regularCompatibleLowerHole i (a/4) (by positivity)) :=
  F.upper_readout_subset_compatibleHostPiece i ha
    (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha) hX

theorem surrounding_subset_regularCompatibleSharedRegion {X : Set (Ambient d)} {a : ℝ}
    (ha : 0<a) :
    X\(F.configuration i a).support⊆F.regularCompatibleSharedRegion i X a ha :=
  F.surrounding_subset_compatibleHostSharedRegion i ha
    (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha)
    (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha)

/-- Patch coverage removes the original boundary from the overlap; since
sharing also excludes the disk interior, every shared point is exterior. -/
theorem regularCompatibleSharedRegion_subset_exterior {X : Set (Ambient d)}
    {a : ℝ} (ha : 0<a) : F.regularCompatibleSharedRegion i X a ha ⊆ F.imageᶜ := by
  have hp : F.upperPatch i ⊆ interior (F.regularCompatibleUpperHole i (a/4) (by positivity)) :=
    (self_subset_cthickening _).trans
      (F.eighth_neighborhood_subset_interior_regularCompatibleUpperHole i ha)
  have hm : F.lowerPatch i ⊆ interior (F.regularCompatibleLowerHole i (a/4) (by positivity)) :=
    (self_subset_cthickening _).trans
      (F.eighth_neighborhood_subset_interior_regularCompatibleLowerHole i ha)
  have hdis := F.compatible_overlap_disjoint_frontier i hp hm (X := X)
  intro z hz hK
  exact disjoint_left.mp hdis hz.1
    ⟨F.isClosed_image.closure_eq.symm ▸ hK,hz.2⟩

/-- The regular upper-hole complement is the left native source piece. -/
abbrev regularCompatibleLeftPiece (X : Set (Ambient d)) (a : ℝ) (ha : 0<a) :=
  compatibleHostPiece X (F.regularCompatibleUpperHole i (a/4) (by positivity))

abbrev regularCompatibleRightPiece (X : Set (Ambient d)) (a : ℝ) (ha : 0<a) :=
  compatibleHostPiece X (F.regularCompatibleLowerHole i (a/4) (by positivity))

/-- The positive-height chart retains the original left occurrence. -/
def regularCompatiblePositiveChart {X : Set (Ambient d)} {a : ℝ} (ha : 0<a)
    (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty) :
    OpenPartialHomeomorph (F.RegularCompatibleHost i X a ha)
      (F.regularCompatibleLeftPiece i X a ha) :=
  DoubledCompactSource.positiveCopyChartOfShared hne (fun _ h => h.1.1)

/-- The negative-height chart retains the original right occurrence. -/
def regularCompatibleNegativeChart {X : Set (Ambient d)} {a : ℝ} (ha : 0<a)
    (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty) :
    OpenPartialHomeomorph (F.RegularCompatibleHost i X a ha)
      (F.regularCompatibleRightPiece i X a ha) :=
  DoubledCompactSource.negativeCopyChartOfShared hne (fun _ h => h.1.2)

/-- All overlap in the exterior window is genuinely shared. The global
source and its original gluing-distance coordinate are unchanged. -/
def regularCompatibleExteriorChart {X : Set (Ambient d)} (hX : IsClosed X)
    {a : ℝ} (ha : 0<a) :
    OpenPartialHomeomorph (F.RegularCompatibleHost i X a ha)
      ↥(F.regularCompatibleLeftPiece i X a ha ∪ F.regularCompatibleRightPiece i X a ha) :=
  DoubledCompactSource.physicalWindowChart (hX.sdiff isOpen_interior)
    (hX.sdiff isOpen_interior) F.isClosed_image.isOpen_compl
    (fun _ h => ⟨h.1,fun hi => h.2 (interior_subset hi)⟩)

@[simp] theorem regularCompatiblePositiveChart_source {X : Set (Ambient d)}
    {a : ℝ} (ha : 0<a) (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty) :
    (F.regularCompatiblePositiveChart i ha hne).source={z | 0<z.val.2} := rfl

@[simp] theorem regularCompatibleNegativeChart_source {X : Set (Ambient d)}
    {a : ℝ} (ha : 0<a) (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty) :
    (F.regularCompatibleNegativeChart i ha hne).source={z | z.val.2<0} := rfl

@[simp] theorem regularCompatibleExteriorChart_source {X : Set (Ambient d)}
    (hX : IsClosed X) {a : ℝ} (ha : 0<a) :
    (F.regularCompatibleExteriorChart i hX ha).source=
      F.regularCompatibleHostPhysical i X a ha ⁻¹' F.imageᶜ := rfl

@[simp] theorem regularCompatibleExteriorChart_apply {X : Set (Ambient d)}
    (hX : IsClosed X) {a : ℝ} (ha : 0<a) (z : F.RegularCompatibleHost i X a ha) :
    (F.regularCompatibleExteriorChart i hX ha z).val=
      F.regularCompatibleHostPhysical i X a ha z := rfl

/-- Three actual open partial homeomorphisms cover the whole source.
No global injectivity or global source atlas is assumed. -/
theorem regularCompatible_threeChart_cover {X : Set (Ambient d)} (hX : IsClosed X)
    {a : ℝ} (ha : 0<a) (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty) :
    (F.regularCompatibleExteriorChart i hX ha).source ∪
      (F.regularCompatiblePositiveChart i ha hne).source ∪
      (F.regularCompatibleNegativeChart i ha hne).source=univ :=
  DoubledCompactSource.copyChart_cover (F.isClosed_compatibleHostSharedRegion hX) hne
    (fun _ h => h.1.1) (fun _ h => h.1.2)
    (F.regularCompatibleSharedRegion_subset_exterior i ha)

section OuterRegion
variable {a L depth b : ℝ} (ha : 0<a)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

include ha hcover hmargin hb in
theorem closedOuterCollar_mem_regularCompatibleSharedRegion
    (p : ClosedOuterCollar (d := d) a) :
    F.closedOuterCollarPhysical a L p∈
      F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha :=
  F.closedOuterCollar_mem_compatibleHostSharedRegion i ha
    (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha)
    (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha) hcover hmargin hb p

include ha hcover hmargin hb in
theorem regularCompatibleSharedRegion_nonempty :
    (F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha).Nonempty :=
  F.compatibleHostSharedRegion_nonempty i ha
    (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha)
    (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha) hcover hmargin hb

include ha hcover hmargin hb in
/-- Local physical injectivity is proved for the actual constructed host;
its global physical map still retains distinct source occurrences. -/
theorem regularCompatibleHostPhysical_isLocallyInjective :
    IsLocallyInjective (F.regularCompatibleHostPhysical i
      (closedBall F.outerBallCenter (L+b)) a ha) :=
  F.compatibleHostPhysical_isLocallyInjective_of_inner_trapping i ha isClosed_closedBall
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
    (fun z hz => (show F.regularCompatibleUpperFunction i (a/4) (by positivity) z<a/4 from
      F.eighth_neighborhood_subset_regularCompatibleUpper_strict i ha hz).le)
    (fun z hz => (show F.regularCompatibleLowerFunction i (a/4) (by positivity) z<a/4 from
      F.eighth_neighborhood_subset_regularCompatibleLower_strict i ha hz).le)

include ha hcover hmargin hb in
theorem configuration_support_subset_regularCompatibleOuterBall :
    (F.configuration i a).support⊆closedBall F.outerBallCenter (L+b) := by
  rw [F.configuration_support_eq_thickening i ha]
  exact (thickening_mono (by linarith : a≤2*a) _).trans
    (hcover.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall))

include ha hcover hmargin hb in
/-- Every original `C` point has two distinct actual host occurrences,
with no supplied nonemptiness or host-containment premise. -/
theorem exists_distinct_regularCompatible_copies_of_mem_C
    {x : Ambient d} (hx : x∈(F.configuration i a).C) :
    ∃u v : F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha,
      F.regularCompatibleHostPhysical i _ a ha u=x ∧
      F.regularCompatibleHostPhysical i _ a ha v=x ∧ u≠v :=
  F.exists_distinct_compatible_copies_of_mem_C i ha
    (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha)
    (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha) isClosed_closedBall
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
    (F.configuration_support_subset_regularCompatibleOuterBall i ha hcover hmargin hb) hx

include ha hcover hmargin hb in
/-- For the actual enlarged outer ball the shared-set witness is derived
from the common closed outer collar, not supplied as an extra premise. -/
theorem regularCompatible_outerBall_threeChart_cover :
    (F.regularCompatibleExteriorChart i isClosed_closedBall ha
      (X := closedBall F.outerBallCenter (L+b))).source ∪
      (F.regularCompatiblePositiveChart i ha
        (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)).source ∪
      (F.regularCompatibleNegativeChart i ha
        (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)).source=univ :=
  F.regularCompatible_threeChart_cover i isClosed_closedBall ha
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)

end OuterRegion

section Readouts
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b) (hbr : b<a/512)

/-- The entire existing upper readout completion, in its actual native copy. -/
def completedUpperReadoutIntoRegularCompatibleHost :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b →
        F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha :=
  F.completedUpperReadoutIntoCompatibleHost i ha
    (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha) htame hΓ haR hL hdepth hcover hmargin hb hbr

@[simp] theorem completedUpperReadoutIntoRegularCompatibleHost_physical :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀z, F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
      (F.completedUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr z) =
        (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z := by
  intros
  rfl

theorem completedUpperReadoutIntoRegularCompatibleHost_isClosedEmbedding :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding (F.completedUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) :=
  F.completedUpperReadoutIntoCompatibleHost_isClosedEmbedding i ha
    (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha) htame hΓ haR hL hdepth hcover hmargin hb hbr

/-- The entire existing lower readout completion, in its actual native copy. -/
def completedLowerReadoutIntoRegularCompatibleHost :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b →
        F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha :=
  F.completedLowerReadoutIntoCompatibleHost i ha
    (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha) htame hΓ haR hL hdepth hcover hmargin hb hbr

@[simp] theorem completedLowerReadoutIntoRegularCompatibleHost_physical :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ∀z, F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
      (F.completedLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr z) =
        (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z := by
  intros
  rfl

theorem completedLowerReadoutIntoRegularCompatibleHost_isClosedEmbedding :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding (F.completedLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) :=
  F.completedLowerReadoutIntoCompatibleHost_isClosedEmbedding i ha
    (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha) htame hΓ haR hL hdepth hcover hmargin hb hbr

/-- Both actual completed readouts identify their full original fixed
closed outer collar as the same host source points. -/
theorem completedRegularCompatibleReadoutClosedCollar_eq (p : ClosedOuterCollar (d := d) a) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    F.completedUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
      (WorkingCollar.original
        (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b
        (F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p)) =
    F.completedLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
      (WorkingCollar.original
        (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b
        (F.lowerReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p)) :=
  F.completedCompatibleReadoutClosedCollar_eq i ha
    (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha)
    (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha)
    htame hΓ haR hL hdepth hcover hmargin hb hbr p

end Readouts
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_subset_exterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLeftPiece,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleRightPiece,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatiblePositiveChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleNegativeChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleExteriorChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatiblePositiveChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleNegativeChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleExteriorChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleExteriorChart_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatible_threeChart_cover,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatible_outerBall_threeChart_cover,

      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleQuarterUpperHole_subset_three_eighths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleQuarterLowerHole_subset_three_eighths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.eighth_neighborhood_subset_regularCompatibleUpper_strict,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.eighth_neighborhood_subset_regularCompatibleLower_strict,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.RegularCompatibleHost,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPhysical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.eighth_neighborhood_subset_interior_regularCompatibleUpperHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.eighth_neighborhood_subset_interior_regularCompatibleLowerHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compactSpace_regularCompatibleHost,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lower_readout_subset_regularCompatiblePiece,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upper_readout_subset_regularCompatiblePiece,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.surrounding_subset_regularCompatibleSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.closedOuterCollar_mem_regularCompatibleSharedRegion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleSharedRegion_nonempty,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPhysical_isLocallyInjective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_support_subset_regularCompatibleOuterBall,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_distinct_regularCompatible_copies_of_mem_C,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoRegularCompatibleHost,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoRegularCompatibleHost_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoRegularCompatibleHost_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoRegularCompatibleHost,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoRegularCompatibleHost_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoRegularCompatibleHost_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedRegularCompatibleReadoutClosedCollar_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
