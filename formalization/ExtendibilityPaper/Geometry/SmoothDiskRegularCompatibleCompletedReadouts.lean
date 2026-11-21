import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostCompletion
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostTameness

/-! Entire completed readouts embed into the genuine working completion
of the original compatible host. The native occurrences remain separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/4) (hL : 0<L) (hdepth : 0≤depth)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b) (hbr : b<a/512)

include ha haR in
private theorem half_bound : a≤R/2 := by linarith
local notation "ha₂" => half_bound ha haR
local notation "hostImm" => F.regularCompatibleHostImmersion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
local notation "hostPt" => F.regularCompatibleHostPoint i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl

/-- Specialization of the actual host-completion embedding at original radius L. -/
def regularCompatibleEnlargedIntoOriginalCompletion :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha →
      WorkingCollar.Completion (hostImm).boundary b := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  intro x
  exact F.regularCompatibleHostIntoCompletion i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl hb
    ⟨x.val,by simpa only [add_zero] using x.property⟩

theorem regularCompatibleEnlargedIntoOriginalCompletion_physical
    (x : F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    (hostPt).completedMap b
      (F.regularCompatibleEnlargedIntoOriginalCompletion i htame hΓ ha haR hL hcover hmargin hb x)=
      F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha x := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  exact F.regularCompatibleHostIntoCompletion_physical i htame hΓ ha ha₂ hL hcover hmargin
    (b:=0) le_rfl hb ⟨x.val,by simpa only [add_zero] using x.property⟩

theorem regularCompatibleEnlargedIntoOriginalCompletion_isClosedEmbedding :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    IsClosedEmbedding
      (F.regularCompatibleEnlargedIntoOriginalCompletion i htame hΓ ha haR hL hcover hmargin hb) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  let e : F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha ≃ₜ
      F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0+b)) a ha :=
    Homeomorph.setCongr (by simp only [add_zero])
  exact (F.regularCompatibleHostIntoCompletion_isClosedEmbedding i htame hΓ ha ha₂ hL hcover hmargin
    (b:=0) le_rfl hb).comp e.isClosedEmbedding

section Upper

def completedUpperReadoutIntoHostCompletion :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b →
      WorkingCollar.Completion (hostImm).boundary b := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact
  F.regularCompatibleEnlargedIntoOriginalCompletion i htame hΓ ha haR hL hcover hmargin hb ∘
    F.completedUpperReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr

theorem completedUpperReadoutIntoHostCompletion_physical (z) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (hostPt).completedMap b
      (F.completedUpperReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hb hbr z)=
      (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  rw [completedUpperReadoutIntoHostCompletion,Function.comp_apply,
    regularCompatibleEnlargedIntoOriginalCompletion_physical,
    completedUpperReadoutIntoRegularCompatibleHost_physical]

theorem completedUpperReadoutIntoHostCompletion_isClosedEmbedding :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding
      (F.completedUpperReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact
  (F.regularCompatibleEnlargedIntoOriginalCompletion_isClosedEmbedding i htame hΓ ha haR hL hcover hmargin hb).comp
    (F.completedUpperReadoutIntoRegularCompatibleHost_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover hmargin hb hbr)
end Upper

section Lower

def completedLowerReadoutIntoHostCompletion :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    WorkingCollar.Completion
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b →
      WorkingCollar.Completion (hostImm).boundary b := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact
  F.regularCompatibleEnlargedIntoOriginalCompletion i htame hΓ ha haR hL hcover hmargin hb ∘
    F.completedLowerReadoutIntoRegularCompatibleHost i htame hΓ ha haR hL hdepth hcover hmargin hb hbr

theorem completedLowerReadoutIntoHostCompletion_physical (z) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (hostPt).completedMap b
      (F.completedLowerReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hb hbr z)=
      (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b z := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  rw [completedLowerReadoutIntoHostCompletion,Function.comp_apply,
    regularCompatibleEnlargedIntoOriginalCompletion_physical,
    completedLowerReadoutIntoRegularCompatibleHost_physical]

theorem completedLowerReadoutIntoHostCompletion_isClosedEmbedding :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    IsClosedEmbedding
      (F.completedLowerReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hb hbr) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact
  (F.regularCompatibleEnlargedIntoOriginalCompletion_isClosedEmbedding i htame hΓ ha haR hL hcover hmargin hb).comp
    (F.completedLowerReadoutIntoRegularCompatibleHost_isClosedEmbedding i htame hΓ ha haR hL hdepth hcover hmargin hb hbr)
end Lower

theorem completedHostReadoutClosedCollar_eq (p : ClosedOuterCollar (d := d) a) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    F.completedUpperReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
      (WorkingCollar.original
        (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b
        (F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p)) =
    F.completedLowerReadoutIntoHostCompletion i htame hΓ ha haR hL hdepth hcover hmargin hb hbr
      (WorkingCollar.original
        (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary b
        (F.lowerReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth p)) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha ha₂ hL hcover hmargin (b:=0) le_rfl
  letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact congrArg
    (F.regularCompatibleEnlargedIntoOriginalCompletion i htame hΓ ha haR hL hcover hmargin hb)
    (F.completedRegularCompatibleReadoutClosedCollar_eq i htame hΓ ha haR hL hdepth hcover hmargin hb hbr p)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleEnlargedIntoOriginalCompletion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleEnlargedIntoOriginalCompletion_physical,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleEnlargedIntoOriginalCompletion_isClosedEmbedding,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoHostCompletion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoHostCompletion_physical,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedUpperReadoutIntoHostCompletion_isClosedEmbedding,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoHostCompletion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoHostCompletion_physical,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedLowerReadoutIntoHostCompletion_isClosedEmbedding,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.completedHostReadoutClosedCollar_eq] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
