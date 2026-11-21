import ExtendibilityPaper.SectionNine.BridgeCalibratedFarReference

/-! Explicit rim data of the reference at the far face.

The label `backChart m` of the far face is the stereographic chart of
factor two, an open partial homeomorphism `backHomeomorph m` of the whole
parameter space into the sphere. Taking it for both sheets, with the rim
annulus of half width `1/2` and depth `1/4`, gives rim data `farRimData m`
of the reference diagram at the far face. Its middle chart stays away from
the near face: over the ball of radius `3/2` the label has height less than
`5/13` over the axis, and the near face lies at height at least `8/17`.

For these data the far-cut chart identity holds with no hypothesis. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half place physicalChart)

namespace CalibratedFar
variable {m : ℕ}

/-- The label of the far face as an open partial homeomorphism. -/
def backHomeomorph (m : ℕ) : OpenPartialHomeomorph (Ambient m) (RoundBall.Boundary (m+1)) :=
  (Homeomorph.smulOfNeZero (2:ℝ) two_ne_zero).toOpenPartialHomeomorph.trans
    (chartAt (Ambient m) (-refPole m)).symm

theorem backHomeomorph_apply (x : Ambient m) : backHomeomorph m x = backChart m x := by
  change (chartAt (Ambient m) (-refPole m)).symm ((2:ℝ) • x) =
    (chartAt (Ambient m) (-refPole m)).symm (capRadius 0 • x)
  rw [capRadius_zero]

theorem backHomeomorph_source : (backHomeomorph m).source = univ := by
  rw [backHomeomorph,OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source,OpenPartialHomeomorph.symm_source,chart_target,
    preimage_univ,inter_univ]

/-- The near face of the middle disk lies at height at least `8/17`. -/
theorem refMiddle_false_height (y : RoundBall.Source m) :
    8/17 ≤ ⟪(refPole m : Ambient (m+1)),(refMiddle m false y : Ambient (m+1))⟫_ℝ := by
  have mem : (refMiddle m false y : Ambient (m+1)) ∈
      (fold (refPole m : Ambient (m+1)) ∘ sigma (refPole m : Ambient (m+1))) ''
        backHemisphere (refPole m : Ambient (m+1)) :=
    ⟨_,backChart_mem y.property,(refMiddle_false_val y).symm⟩
  rw [transition_image norm_refPole] at mem
  exact mem.2

/-- Rim data of the reference diagram at the far face, with the label of
the far face as the chart of both sheets. -/
def farRimData (m : ℕ) : LocalRim.RimData (refMiddle m) (refEnd m) true where
  F := backHomeomorph m
  H := backHomeomorph m
  ε := 1/2
  δ := 1/4
  ε_pos := by norm_num
  ε_lt := by norm_num
  δ_pos := by norm_num
  δ_lt := by norm_num
  sourceF := by
    rw [backHomeomorph_source]
    exact subset_univ _
  sourceH := by
    rw [backHomeomorph_source]
    exact subset_univ _
  faceF := fun x => backHomeomorph_apply x.val
  faceH := fun x => backHomeomorph_apply x.val
  apart := by
    rw [disjoint_left]
    rintro n ⟨x,hx,rfl⟩ ⟨y,eq⟩
    have low := refMiddle_false_height (m:=m) y
    have same : (refMiddle m false y : Ambient (m+1)) = (backChart m x : Ambient (m+1)) := by
      rw [← backHomeomorph_apply]
      exact congrArg Subtype.val eq
    rw [same,inner_backChart] at low
    have nx : ‖x‖ < 3/2 := by
      have := mem_ball_zero_iff.mp hx
      linarith
    have pos : 0 < ‖x‖^2+1 := by positivity
    rw [le_div_iff₀ pos] at low
    nlinarith [norm_nonneg x]

theorem farRimData_F (x : Ambient m) : (farRimData m).F x = refMiddleChart m true x :=
  backHomeomorph_apply x

theorem farRimData_H (x : Ambient m) : (farRimData m).H x = refEndChart m true x :=
  backHomeomorph_apply x

variable [NeZero m]

/-- The far-cut chart identity for the explicit rim data of the far face,
with no hypothesis: on the whole source of the calibrated rim chart, on
both sheets, the placed chart value is the physical chart of the uncut
ball at `sigma (fold v)`. -/
theorem calibrated_far_reference :
    ∀ q ∈ (farRimData m).calibratedChart.source,
      place (refPole m : Ambient (m+1)) (dirEmbed m ((farRimData m).calibratedChart q).1.val)
          ((farRimData m).calibratedChart q).2 =
        physicalChart norm_refPole (sigma (refPole m : Ambient (m+1))
          (fold (refPole m : Ambient (m+1)) (refHomeomorph m q).val)) :=
  calibrated_far_chart (farRimData m) (fun x _ => farRimData_F x) (fun x _ => farRimData_H x)

/-- The same with the smooth chart `sigma ∘ fold` of the uncut ball around
the far cutting disk made explicit. -/
theorem calibrated_far_reference_smooth :
    ∃ e : OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1)),
      face1 (refPole m : Ambient (m+1)) ⊆ e.source ∧
      (∀ x, e x = sigma (refPole m : Ambient (m+1)) (fold (refPole m : Ambient (m+1)) x)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      rim1 (refPole m : Ambient (m+1)) ⊆ (e.trans (physicalChart norm_refPole)).source ∧
      IsOpen ((farRimData m).calibratedChart.source ∩ (fun q => (refHomeomorph m q).val) ⁻¹'
        (e.trans (physicalChart norm_refPole)).source) ∧
      ∀ q ∈ (farRimData m).calibratedChart.source,
        place (refPole m : Ambient (m+1)) (dirEmbed m ((farRimData m).calibratedChart q).1.val)
            ((farRimData m).calibratedChart q).2 =
          (e.trans (physicalChart norm_refPole)) (refHomeomorph m q).val :=
  calibrated_far_chart_smooth (farRimData m) (fun x _ => farRimData_F x)
    (fun x _ => farRimData_H x)

/-- Every point of the closed far face within `1/2` of the rim, the rim
included, lies in the source of the calibrated chart. -/
theorem far_face_mem_source (x : RoundBall.Source m) (hx : 1/2 < ‖x.val‖) :
    Attachment.middle (refMiddle m) (refEnd m) (refMiddle m true x).val ∈
      (farRimData m).calibratedChart.source := by
  rw [LocalRim.RimData.calibratedChart_source]
  exact (farRimData m).face_mem_source x (by
    change 1 - 1/2 < ‖x.val‖
    linarith)

end CalibratedFar
end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.farRimData,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.calibrated_far_reference,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.calibrated_far_reference_smooth,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.far_face_mem_source] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
