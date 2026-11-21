import ExtendibilityPaper.Geometry.SmoothDiskMovingReadoutClearance
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostBoundaryPieces

/-! # Native readouts meet only the fixed outer host boundary

These are source-occurrence statements: the nonnegative native half is used
for the upper readout and the nonpositive half for the lower readout. No
separation from the other physical sheet is required.
-/
noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth)
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+0)) a ha

theorem regularCompatibleHostBoundary_outer_of_upperReadout (x : N)
    (hx : 0≤x.val.val.2)
    (hread : P x.val∈F.smoothedUpperComplement i (closedBall F.outerBallCenter L)
      (2*a) (by positivity)) :
    P x.val∈sphere F.outerBallCenter L := by
  have hz := F.regularCompatibleHostBoundary_left_zero_of_nonneg
    i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl x hx
  change (F.regularCompatibleUpperFunction i (a/4) (by positivity) (P x.val)-a/4)*
    (‖P x.val-F.outerBallCenter‖^2-(L+0)^2)=0 at hz
  rcases mul_eq_zero.mp hz with hh | ho
  · have hmem : P x.val∈F.regularCompatibleUpperHole i (a/4) (by positivity) :=
      (sub_eq_zero.mp hh).le
    exact False.elim ((disjoint_left.mp (F.halfUpperReadout_disjoint_regularQuarterHole i ha)) hread hmem)
  · have hsq : ‖P x.val-F.outerBallCenter‖^2=L^2 := by simpa using sub_eq_zero.mp ho
    change dist (P x.val) F.outerBallCenter=L
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (P x.val-F.outerBallCenter)]

theorem regularCompatibleHostBoundary_outer_of_lowerReadout (x : N)
    (hx : x.val.val.2≤0)
    (hread : P x.val∈F.smoothedLowerComplement i (closedBall F.outerBallCenter L)
      (2*a) (by positivity)) :
    P x.val∈sphere F.outerBallCenter L := by
  have hz := F.regularCompatibleHostBoundary_right_zero_of_nonpos
    i htame hΓ ha haR hL hcover hmargin (b:=0) le_rfl x hx
  change (F.regularCompatibleLowerFunction i (a/4) (by positivity) (P x.val)-a/4)*
    (‖P x.val-F.outerBallCenter‖^2-(L+0)^2)=0 at hz
  rcases mul_eq_zero.mp hz with hh | ho
  · have hmem : P x.val∈F.regularCompatibleLowerHole i (a/4) (by positivity) :=
      (sub_eq_zero.mp hh).le
    exact False.elim ((disjoint_left.mp (F.halfLowerReadout_disjoint_regularQuarterHole i ha)) hread hmem)
  · have hsq : ‖P x.val-F.outerBallCenter‖^2=L^2 := by simpa using sub_eq_zero.mp ho
    change dist (P x.val) F.outerBallCenter=L
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (P x.val-F.outerBallCenter)]

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_outer_of_upperReadout,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_outer_of_lowerReadout] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
