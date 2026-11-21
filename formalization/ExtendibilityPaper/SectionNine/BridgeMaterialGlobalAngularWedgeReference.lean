import ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge
import ExtendibilityPaper.SectionNine.BridgeCalibratedFarReferenceData
import ExtendibilityPaper.SectionNine.BridgeCalibratedNearReference

/-! The global angular readout on the calibrated reference.

The frame of the reference identifies the ambient space with `ℝ × E`: the
first coordinate is the coordinate along the axis and the second is the
part orthogonal to the axis, read in the parameter space `E`. In these
coordinates the calibrated rim chart of the reference, with rim direction
`θ` and square-root coordinates `z`, is the point `rimPlace θ z`.

So `referenceRead κ = angularRead κ ∘ frameCoord` is one map on an open
neighborhood of the whole rim in the ordinary rim coordinates of the
reference, with inverse `frameL ∘ angularWrite κ`, smooth with smooth
inverse when `κ` is. At every point of a calibrated rim chart, on both
sheets and at the rim, it is

  `(κ⁻¹ (-z.2 - z.1) • θ, -z.2)`:

the same angular coordinate, depth `z.2`, and radius determined by the cut
level `-z.2 - z.1`. The sheet of the middle disk is read by `tubeRead` into
the tube and the sheet of the end by `endRead` into the end. This is stated
for the far face with its explicit rim data, with no hypothesis, and for
the near face with the rim data of a near correction. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half Glue plus minus foldPoint place physicalChart)
open ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim
open ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar
open ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut

variable {m : ℕ}

/-! ### The frame coordinates -/

/-- The coordinates of the ambient space in the frame of the reference:
the coordinate along the axis and the part orthogonal to it. -/
def frameCoord (m : ℕ) : Ambient (m+1) →L[ℝ] ℝ × Ambient m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient m)).toContinuousLinearMap.comp
    (refFrame m).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem frameCoord_frameL (z : ℝ × Ambient m) : frameCoord m (frameL m z) = z := by
  change WithLp.ofLp ((refFrame m).symm (refFrame m (WithLp.toLp 2 z))) = z
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem frameL_frameCoord (c : Ambient (m+1)) : frameL m (frameCoord m c) = c := by
  change refFrame m (WithLp.toLp 2 (WithLp.ofLp ((refFrame m).symm c))) = c
  rw [WithLp.toLp_ofLp,LinearIsometryEquiv.apply_symm_apply]

/-- A point of the reference in rim coordinates is `rimPlace` in the frame. -/
theorem place_eq_frameL (θ : Ambient m) (z : Half) :
    place (refPole m : Ambient (m+1)) (dirEmbed m θ) z = frameL m (rimPlace θ z) := by
  change z.1 • (refPole m : Ambient (m+1)) + (1 + z.2.val) • dirEmbed m θ =
    frameL m (z.1,(1 + z.2.val) • θ)
  rw [frameL_decomp,map_smul]

theorem frameCoord_place (θ : Ambient m) (z : Half) :
    frameCoord m (place (refPole m : Ambient (m+1)) (dirEmbed m θ) z) = rimPlace θ z := by
  rw [place_eq_frameL,frameCoord_frameL]

/-! ### The readout on the reference -/

/-- The global readout in the ordinary rim coordinates of the reference. -/
def referenceRead (κ : OpenPartialHomeomorph ℝ ℝ) (c : Ambient (m+1)) : Ambient m × ℝ :=
  angularRead κ (frameCoord m c)

/-- The inverse of the global readout. -/
def referenceWrite (κ : OpenPartialHomeomorph ℝ ℝ) (y : Ambient m × ℝ) : Ambient (m+1) :=
  frameL m (angularWrite κ y)

variable {κ : OpenPartialHomeomorph ℝ ℝ}

theorem referenceWrite_referenceRead (pos : κ.source ⊆ Ioi 0) {c : Ambient (m+1)}
    (hc : frameCoord m c ∈ readDomain κ) : referenceWrite κ (referenceRead κ c) = c := by
  rw [referenceWrite,referenceRead,angularWrite_angularRead pos hc,frameL_frameCoord]

theorem referenceRead_referenceWrite (pos : κ.source ⊆ Ioi 0) {y : Ambient m × ℝ}
    (hy : y ∈ writeDomain κ) : referenceRead κ (referenceWrite κ y) = y := by
  rw [referenceRead,referenceWrite,frameCoord_frameL,angularRead_angularWrite pos hy]

theorem contDiffAt_referenceRead (sκ : ContDiffOn ℝ ∞ κ.symm κ.target) {c : Ambient (m+1)}
    (hc : frameCoord m c ∈ readDomain κ) : ContDiffAt ℝ ∞ (referenceRead (m:=m) κ) c :=
  ContDiffAt.comp c (contDiffAt_angularRead sκ hc) (frameCoord m).contDiff.contDiffAt

theorem contDiffAt_referenceWrite (pos : κ.source ⊆ Ioi 0) (sκ : ContDiffOn ℝ ∞ κ κ.source)
    {y : Ambient m × ℝ} (hy : y ∈ writeDomain κ) :
    ContDiffAt ℝ ∞ (referenceWrite (m:=m) κ) y :=
  ContDiffAt.comp y (frameL m).contDiff.contDiffAt (contDiffAt_angularWrite pos sκ hy)

/-- The readout at a point of the reference given in rim coordinates: the
same angular coordinate, the inward distance as depth, and the radius of
the cut level. It lies in the tube, in the end or on the cut according to
the sign of the coordinate across the face. -/
theorem referenceRead_place (pos : κ.source ⊆ Ioi 0) {θ : Ambient m} (unit : ‖θ‖ = 1)
    {z : Half} (level : -z.2.val - z.1 ∈ κ.target) :
    frameCoord m (place (refPole m : Ambient (m+1)) (dirEmbed m θ) z) ∈ readDomain κ ∧
    referenceRead κ (place (refPole m : Ambient (m+1)) (dirEmbed m θ) z) =
      (κ.symm (-z.2.val - z.1) • θ,-z.2.val) ∧
    referenceRead κ (place (refPole m : Ambient (m+1)) (dirEmbed m θ) z) ∈
      (material : Set (Ambient m × ℝ)) ∧
    (referenceRead κ (place (refPole m : Ambient (m+1)) (dirEmbed m θ) z) ∈
      recutTube (radialCut κ) ↔ 0 ≤ z.1) ∧
    (referenceRead κ (place (refPole m : Ambient (m+1)) (dirEmbed m θ) z) ∈
      recutEnd (radialCut κ) ↔ z.1 ≤ 0) ∧
    (referenceRead κ (place (refPole m : Ambient (m+1)) (dirEmbed m θ) z) ∈
      recutFace (radialCut κ) ↔ z.1 = 0) := by
  have mem : rimPlace θ z ∈ readDomain κ := (rimPlace_mem_iff unit z).mpr level
  rw [referenceRead,frameCoord_place]
  exact ⟨mem,angularRead_rimPlace unit z,angularRead_rimPlace_mem_iff pos unit mem⟩

/-- The two sheets over a rim direction: the sheet of the middle disk is
read by `tubeRead` and the sheet of the end by `endRead`. -/
theorem referenceRead_sheets (θ : Ambient m) (q : Half) :
    referenceRead κ (place (refPole m : Ambient (m+1)) (dirEmbed m θ)
        (BridgeSlitRim.chart (Quot.mk Glue (Sum.inl q)))) = tubeRead κ θ q ∧
      referenceRead κ (place (refPole m : Ambient (m+1)) (dirEmbed m θ)
        (BridgeSlitRim.chart (Quot.mk Glue (Sum.inr q)))) = endRead κ θ q := by
  constructor
  · rw [referenceRead,frameCoord_place]
    rfl
  · rw [referenceRead,frameCoord_place]
    rfl

/-! ### The calibrated charts -/

variable [NeZero m]

/-- The far face. At every point of the calibrated rim chart, on both
sheets and at the rim, the frame coordinates of the ordinary chart of the
uncut ball are the rim coordinates of the calibrated chart. -/
theorem far_frameCoord :
    ∀ q ∈ (farRimData m).calibratedChart.source,
      frameCoord m (physicalChart norm_refPole (sigma (refPole m : Ambient (m+1))
        (fold (refPole m : Ambient (m+1)) (refHomeomorph m q).val))) =
        rimPlace ((farRimData m).calibratedChart q).1.val ((farRimData m).calibratedChart q).2 :=
  fun q hq => by rw [←calibrated_far_reference q hq,frameCoord_place]

/-- The far face: the one readout of both sheets along the whole rim. -/
theorem far_referenceRead (pos : κ.source ⊆ Ioi 0) :
    ∀ q ∈ (farRimData m).calibratedChart.source,
      -((farRimData m).calibratedChart q).2.2.val - ((farRimData m).calibratedChart q).2.1 ∈
        κ.target →
      referenceRead κ (physicalChart norm_refPole (sigma (refPole m : Ambient (m+1))
          (fold (refPole m : Ambient (m+1)) (refHomeomorph m q).val))) =
        (κ.symm (-((farRimData m).calibratedChart q).2.2.val -
            ((farRimData m).calibratedChart q).2.1) • ((farRimData m).calibratedChart q).1.val,
          -((farRimData m).calibratedChart q).2.2.val) ∧
      (referenceRead κ (physicalChart norm_refPole (sigma (refPole m : Ambient (m+1))
          (fold (refPole m : Ambient (m+1)) (refHomeomorph m q).val))) ∈
        recutTube (radialCut κ) ↔ 0 ≤ ((farRimData m).calibratedChart q).2.1) ∧
      (referenceRead κ (physicalChart norm_refPole (sigma (refPole m : Ambient (m+1))
          (fold (refPole m : Ambient (m+1)) (refHomeomorph m q).val))) ∈
        recutEnd (radialCut κ) ↔ ((farRimData m).calibratedChart q).2.1 ≤ 0) := by
  intro q hq level
  have unit : ‖((farRimData m).calibratedChart q).1.val‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((farRimData m).calibratedChart q).1.property
  obtain ⟨-,val,-,tube,en,-⟩ := referenceRead_place (m:=m) pos unit level
  rw [calibrated_far_reference q hq] at val tube en
  exact ⟨val,tube,en⟩

/-- The near face, for the rim data of a near correction: the frame
coordinates of the ordinary chart at the corrected point are the rim
coordinates of the calibrated chart. -/
theorem near_frameCoord (K : NearCorrection m) :
    ∃ D : LocalRim.RimData (refMiddle m) (refEnd m) false,
      (∀ x : RoundBall.Source m, 1 - D.ε < ‖x.val‖ →
        Attachment.middle (refMiddle m) (refEnd m) (refMiddle m false x).val ∈
          D.calibratedChart.source) ∧
      ∀ q ∈ D.calibratedChart.source,
        frameCoord m (physicalChart (norm_refPole (m:=m)) (K.point q)) =
          rimPlace (D.calibratedChart q).1.val (D.calibratedChart q).2 := by
  obtain ⟨D,-,-,-,face,chart⟩ := CalibratedNear.exists_calibrated_near_reference K
  exact ⟨D,face,fun q hq => by rw [←(chart q hq).2.2.2,frameCoord_place]⟩

end ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge.angularChart,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge.angularRead_mem_iff,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge.tubeRead_endRead,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge.exists_tubeRead,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge.exists_endRead,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge.angularRead_reparametrize,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge.referenceRead_place,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge.far_referenceRead,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialGlobalAngularWedge.near_frameCoord] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
