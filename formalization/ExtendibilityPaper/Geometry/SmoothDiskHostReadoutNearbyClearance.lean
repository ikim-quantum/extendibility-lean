import ExtendibilityPaper.Geometry.SmoothDiskHostReadoutNearbyBoundary
import ExtendibilityPaper.Geometry.SmoothDiskHostReadoutNearbyCollar
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOuterComponent

/-! # Uniform actual source clearance of the native readouts

The source occurrences are the literal positive/negative copies of the
half-scale readouts. Their only host boundary points are on the fixed outer
component. Consequently every compact family of tame immersions of this
same source has a uniform shallow moving collar disjoint from both readouts.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0<a) (L : ℝ)
local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+0)) a ha
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+0)) a ha

/-- The entire upper readout's original native source occurrences. -/
def regularCompatibleUpperReadoutOccurrences : Set H :=
  {x | 0≤x.val.2 ∧ P x∈F.smoothedUpperComplement i (closedBall F.outerBallCenter L)
    (2*a) (by positivity)}

/-- The entire lower readout's original native source occurrences. -/
def regularCompatibleLowerReadoutOccurrences : Set H :=
  {x | x.val.2≤0 ∧ P x∈F.smoothedLowerComplement i (closedBall F.outerBallCenter L)
    (2*a) (by positivity)}

theorem isClosed_regularCompatibleUpperReadoutOccurrences :
    IsClosed (F.regularCompatibleUpperReadoutOccurrences i ha L) :=
  (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)).inter
    ((isClosed_closedBall.inter isOpen_interior.isClosed_compl).preimage
      (F.continuous_regularCompatibleHostPhysical i _ a ha))

theorem isClosed_regularCompatibleLowerReadoutOccurrences :
    IsClosed (F.regularCompatibleLowerReadoutOccurrences i ha L) :=
  (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const).inter
    ((isClosed_closedBall.inter isOpen_interior.isClosed_compl).preimage
      (F.continuous_regularCompatibleHostPhysical i _ a ha))

theorem left_mem_regularCompatibleUpperReadoutOccurrences
    (x : ↥(closedBall F.outerBallCenter (L+0) \ interior
      (F.regularCompatibleUpperHole i (a/4) (div_pos ha (by norm_num)))))
    (hx : x.val∈F.smoothedUpperComplement i (closedBall F.outerBallCenter L)
      (2*a) (by positivity)) :
    DoubledCompactSource.left _ _ _ x∈F.regularCompatibleUpperReadoutOccurrences i ha L :=
  ⟨Metric.infDist_nonneg,hx⟩

theorem right_mem_regularCompatibleLowerReadoutOccurrences
    (x : ↥(closedBall F.outerBallCenter (L+0) \ interior
      (F.regularCompatibleLowerHole i (a/4) (div_pos ha (by norm_num)))))
    (hx : x.val∈F.smoothedLowerComplement i (closedBall F.outerBallCenter L)
      (2*a) (by positivity)) :
    DoubledCompactSource.right _ _ _ x∈F.regularCompatibleLowerReadoutOccurrences i ha L :=
  ⟨neg_nonpos.mpr Metric.infDist_nonneg,hx⟩

variable {R depth : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth)
local notation "K" => F.regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
local notation "f" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl

/-- Every compact genuine tame family on the fixed native source protects
both entire original readouts at one positive depth. The clearance and the
source occurrence matching are derived from the actual half/quarter holes. -/
theorem exists_uniform_nativeReadout_selectedDeep {ρ : ℝ} (hρ : 0<ρ) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
    letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
    ∀ (Q : Set (TameParameterSpace.Point (f).boundary ρ)), IsCompact Q→
      ∃δ:ℝ, 0<δ ∧ δ<ρ ∧ ∀q∈Q,
        F.regularCompatibleUpperReadoutOccurrences i ha L ∪
          F.regularCompatibleLowerReadoutOccurrences i ha L ⊆
            WorkingCollar.selectedDeepOriginal q.collar K δ := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHost_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI := F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
  letI : CompactSpace H := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  intro Q hQ
  apply TameParameterSpace.Point.exists_uniform_selectedDeepOriginal_contains hρ hQ K
    (F.isClopen_regularCompatibleHostOuterComponent i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl).isOpen
    _ ((F.isClosed_regularCompatibleUpperReadoutOccurrences i ha L).union
      (F.isClosed_regularCompatibleLowerReadoutOccurrences i ha L))
  intro n hn
  change dist (P n.val) F.outerBallCenter=L+0
  rcases hn with hn | hn
  · simpa only [add_zero,mem_sphere] using F.regularCompatibleHostBoundary_outer_of_upperReadout
      i htame hΓ ha haR hL hcover hmargin n hn.1 hn.2
  · simpa only [add_zero,mem_sphere] using F.regularCompatibleHostBoundary_outer_of_lowerReadout
      i htame hΓ ha haR hL hcover hmargin n hn.1 hn.2

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isClosed_regularCompatibleUpperReadoutOccurrences,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isClosed_regularCompatibleLowerReadoutOccurrences,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.left_mem_regularCompatibleUpperReadoutOccurrences,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.right_mem_regularCompatibleLowerReadoutOccurrences,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_uniform_nativeReadout_selectedDeep] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
