import ExtendibilityPaper.Geometry.SmoothHoledBallEnclosureDiffeomorph
import ExtendibilityPaper.Geometry.ConfinedOuterEnlargement

/-! The explicit outer enlargement induces the genuine native holed-ball
source and boundary equivalence. All ball images and fixed-hole conditions
are derived from its formula and the one core-containment hypothesis. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement
variable {d : ℕ} [NeZero d]
variable {g : Ambient d → ℝ} {w A L s : ℝ} {c : Ambient d}
variable (hA : 0<A) (hs : 1≤s) (hAL : 2*A≤L)
  (hcore : {x | g x≤w} ⊆ closedBall c A)

include hA hAL in
omit [NeZero d] in
theorem baseRadius_pos : 0<L := by linarith

include hA hs hAL in
omit [NeZero d] in
theorem enlargedRadius_pos : 0<s*L :=
  mul_pos (zero_lt_one.trans_le hs) (baseRadius_pos hA hAL)

include hA hAL hcore in
omit [NeZero d] in
theorem hole_subset_ball : {x | g x≤w} ⊆ ball c L := by
  intro x hx
  exact (hcore hx).trans_lt (by linarith : A<L)

include hA hs hAL hcore in
omit [NeZero d] in
theorem hole_subset_enlarged_ball : {x | g x≤w} ⊆ ball c (s*L) := by
  apply (hole_subset_ball hA hAL hcore).trans
  apply ball_subset_ball
  nlinarith [baseRadius_pos hA hAL]

variable (hg : ContDiff ℝ ∞ g)
  (hreg : ∀ x : {z : Ambient d | g z=w}, 0<‖fderiv ℝ g x.val‖)

local notation "e" => ConfinedOuterEnlargement.enlargement c hA hs
local notation "hL" => baseRadius_pos hA hAL
local notation "hT" => enlargedRadius_pos hA hs hAL
local notation "hHL" => hole_subset_ball hA hAL hcore
local notation "hHT" => hole_subset_enlarged_ball hA hs hAL hcore

/-- Exact smooth native equivalence for the constructed enclosure change;
neither source-equivalence nor boundary-equivalence is an input. -/
def boundaryReparametrization :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hHL hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hHL hreg
    letI := SmoothHoledBall.sourceChartedSpace hg hT hHT hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hT hHT hreg
    SmoothBoundaryReparametrization
      (SmoothHoledBall.immersedRegion hg hL hHL hreg).boundary
      (SmoothHoledBall.immersedRegion hg hT hHT hreg).boundary :=
  SmoothHoledBallEnclosureDiffeomorph.boundaryReparametrization e hL hT hHL hHT
    (ConfinedOuterEnlargement.enlargement_image_closedBall c hA hs hAL)
    (ConfinedOuterEnlargement.enlargement_image_sphere c hA hs hAL)
    (fun _ hx => ConfinedOuterEnlargement.enlargement_core c hA hs (hcore hx)) hg hreg

@[simp] theorem source_apply_val (x : SmoothHoledBall.Source g w c L) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hHL hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hHL hreg
    letI := SmoothHoledBall.sourceChartedSpace hg hT hHT hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hT hHT hreg
    ((boundaryReparametrization hA hs hAL hcore hg hreg).source x).val=e x.val := rfl

@[simp] theorem boundary_apply_val (x : SmoothHoledBall.Boundary g w c L) :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hHL hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hHL hreg
    letI := SmoothHoledBall.sourceChartedSpace hg hT hHT hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hT hHT hreg
    ((boundaryReparametrization hA hs hAL hcore hg hreg).boundary x).val=e x.val := rfl

theorem reparametrized_immersion :
    letI := SmoothHoledBall.sourceChartedSpace hg hL hHL hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hHL hreg
    letI := SmoothHoledBall.sourceChartedSpace hg hT hHT hreg
    letI := SmoothHoledBall.boundaryChartedSpace hg hT hHT hreg
    (boundaryReparametrization hA hs hAL hcore hg hreg).immersedRegion
      (SmoothHoledBall.immersedRegion hg hT hHT hreg) =
      (SmoothHoledBall.immersedRegion hg hL hHL hreg).postcompose e := rfl

end ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.baseRadius_pos,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.enlargedRadius_pos,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.hole_subset_ball,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.hole_subset_enlarged_ball,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.boundaryReparametrization,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.source_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.boundary_apply_val,
      ``ExtendibilityPaper.Geometry.SmoothHoledBallOuterEnlargement.reparametrized_immersion] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
