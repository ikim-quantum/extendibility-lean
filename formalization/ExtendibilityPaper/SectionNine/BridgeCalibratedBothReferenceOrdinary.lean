import ExtendibilityPaper.SectionNine.BridgeCalibratedBothReference
import ExtendibilityPaper.SectionNine.BridgeReferenceOrdinaryGerms

/-! The corrected placement away from the rims, the target of a calibrated
chart, and the inverse of the placement of chart values.

At a point of a disk whose placed point is on no rim, the corrected
placement of that disk agrees on a relative neighborhood in the closed
ball with an open partial homeomorphism of the ambient space, smooth at
the point with smooth inverse at the value. On an end it is the inverse of
the ordinary germ of the unfolding. On the middle disk it is the
correction followed by that inverse. Points of the outer sphere and points
in the interior of a cutting face are included. Each statement concerns
one disk: nothing is said here about the two sheets together across the
interior of a face.

The target of a calibrated rim chart is given by the inverse calibration
of the folded normal coordinates.

The placement of a rim direction and two normal coordinates is inverted by
`readAmbient`, which is smooth where the transverse part does not
vanish. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half Glue place physicalChart foldPoint)
open CalibratedFar CalibratedNear

namespace CalibratedBoth
variable {m : ℕ}

/-! ### The corrected placement at ordinary points -/

/-- The near end at a point whose placed point is not on the near rim. -/
theorem ordinary_end0 (K : NearCorrection m) {w : Ambient (m+1)}
    (hw : w ∈ closedBall (0:Ambient (m+1)) 1)
    (off : K.point (Attachment.tip (refMiddle m) (refEnd m) false w) ∉
      rim (refPole m : Ambient (m+1))) :
    ∃ g : OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1)), w ∈ g.source ∧
      ContDiffAt ℝ ∞ g w ∧ ContDiffAt ℝ ∞ g.symm (g w) ∧
      (fun w' => K.point (Attachment.tip (refMiddle m) (refEnd m) false w'))
        =ᶠ[𝓝[closedBall (0:Ambient (m+1)) 1] w] g := by
  have hp := norm_refPole (m:=m)
  rw [K.point_tip false hw] at off
  have hv := (packEnd0_bijOn hp).mapsTo hw
  have unf : unfoldEnd0 (refPole m : Ambient (m+1))
      (packEnd0 (refPole m : Ambient (m+1)) w) = w := (packEnd0_invOn hp).2 hw
  obtain ⟨e,src,tgt,eq,sm,smInv,germ⟩ := end0_ordinary_germ hp hv off
  rw [unf] at tgt smInv germ
  have back : e.symm w = packEnd0 (refPole m : Ambient (m+1)) w := by
    rw [← unf,← eq]
    exact (e.left_inv src).trans (by rw [eq,unf])
  refine ⟨e.symm,tgt,smInv,?_,?_⟩
  · rw [OpenPartialHomeomorph.symm_symm,back]
    exact sm
  · filter_upwards [germ,self_mem_nhdsWithin] with w' hg hw'
    rw [K.point_tip false hw']
    exact hg

/-- The far end at a point whose placed point is not on the far rim. -/
theorem ordinary_end1 (K : NearCorrection m) {w : Ambient (m+1)}
    (hw : w ∈ closedBall (0:Ambient (m+1)) 1)
    (off : K.point (Attachment.tip (refMiddle m) (refEnd m) true w) ∉
      rim1 (refPole m : Ambient (m+1))) :
    ∃ g : OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1)), w ∈ g.source ∧
      ContDiffAt ℝ ∞ g w ∧ ContDiffAt ℝ ∞ g.symm (g w) ∧
      (fun w' => K.point (Attachment.tip (refMiddle m) (refEnd m) true w'))
        =ᶠ[𝓝[closedBall (0:Ambient (m+1)) 1] w] g := by
  have hp := norm_refPole (m:=m)
  rw [K.point_tip true hw] at off
  have hv := (packEnd1_bijOn hp).mapsTo hw
  have unf : unfoldEnd1 (refPole m : Ambient (m+1))
      (packEnd1 (refPole m : Ambient (m+1)) w) = w := (packEnd1_invOn hp).2 hw
  obtain ⟨e,src,tgt,eq,sm,smInv,germ⟩ := end1_ordinary_germ hp hv off
  rw [unf] at tgt smInv germ
  have back : e.symm w = packEnd1 (refPole m : Ambient (m+1)) w := by
    rw [← unf,← eq]
    exact (e.left_inv src).trans (by rw [eq,unf])
  refine ⟨e.symm,tgt,smInv,?_,?_⟩
  · rw [OpenPartialHomeomorph.symm_symm,back]
    exact sm
  · filter_upwards [germ,self_mem_nhdsWithin] with w' hg hw'
    rw [K.point_tip true hw']
    exact hg

/-- The middle disk at a point whose placed point is on neither rim. -/
theorem ordinary_middle (K : NearCorrection m) {w : Ambient (m+1)}
    (hw : w ∈ closedBall (0:Ambient (m+1)) 1)
    (off₀ : K.point (Attachment.middle (refMiddle m) (refEnd m) w) ∉
      rim (refPole m : Ambient (m+1)))
    (off₁ : K.point (Attachment.middle (refMiddle m) (refEnd m) w) ∉
      rim1 (refPole m : Ambient (m+1))) :
    ∃ g : OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1)), w ∈ g.source ∧
      ContDiffAt ℝ ∞ g w ∧ ContDiffAt ℝ ∞ g.symm (g w) ∧
      (fun w' => K.point (Attachment.middle (refMiddle m) (refEnd m) w'))
        =ᶠ[𝓝[closedBall (0:Ambient (m+1)) 1] w] g := by
  have hp := norm_refPole (m:=m)
  rw [K.point_middle hw] at off₀ off₁
  have maps : MapsTo K.J (closedBall (0:Ambient (m+1)) 1) (closedBall (0:Ambient (m+1)) 1) :=
    fun y hy => K.ball ▸ mem_image_of_mem K.J hy
  have hJ := maps hw
  have hv := (packMid_bijOn hp).mapsTo hJ
  have unf : unfoldMid (refPole m : Ambient (m+1))
      (packMid (refPole m : Ambient (m+1)) (K.J w)) = K.J w := (packMid_invOn hp).2 hJ
  obtain ⟨e,src,tgt,eq,sm,smInv,germ⟩ := mid_ordinary_germ hp hv off₀ off₁
  rw [unf] at tgt smInv germ
  have back : e.symm (K.J w) = packMid (refPole m : Ambient (m+1)) (K.J w) := by
    rw [← unf,← eq]
    exact (e.left_inv src).trans (by rw [eq,unf])
  have tend : Tendsto K.J (𝓝[closedBall (0:Ambient (m+1)) 1] w)
      (𝓝[closedBall (0:Ambient (m+1)) 1] (K.J w)) :=
    K.J.continuous.continuousWithinAt.tendsto_nhdsWithin maps
  refine ⟨K.J.toHomeomorph.toOpenPartialHomeomorph.trans e.symm,⟨mem_univ _,tgt⟩,?_,?_,?_⟩
  · exact ContDiffAt.comp (g:=e.symm) (f:=K.J) w smInv K.J.contDiff.contDiffAt
  · change ContDiffAt ℝ ∞ (K.J.symm ∘ e) (e.symm (K.J w))
    rw [back]
    exact ContDiffAt.comp (g:=K.J.symm) (f:=e) _ K.J.symm.contDiff.contDiffAt sm
  · filter_upwards [tend.eventually germ,self_mem_nhdsWithin] with w' hg hw'
    rw [K.point_middle hw']
    exact hg

/-! ### The target of a calibrated chart -/

/-- The target of the calibrated rim chart: the folded normal coordinates
lie in the open unit half disk and their inverse calibration lies in the
window of the rim data. -/
theorem calibratedChart_target [NeZero m] {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
    {i : Bool} (D : LocalRim.RimData f h i) :
    D.calibratedChart.target = {y | foldPoint y.2 ∈ LocalRim.sheetDisk ∧
      LocalRim.calibHalfInv (foldPoint y.2) ∈ LocalRim.window D.ε D.δ} := by
  ext y
  constructor
  · rintro ⟨⟨-,h1⟩,h2⟩
    refine ⟨h1,?_⟩
    have h3 : foldPoint (LocalRim.rootOf LocalRim.calibHalfInv y.2) ∈
        LocalRim.window D.ε D.δ := h2
    rwa [LocalRim.foldPoint_rootOf] at h3
  · rintro ⟨h1,h2⟩
    refine ⟨⟨mem_univ _,h1⟩,?_⟩
    change foldPoint (LocalRim.rootOf LocalRim.calibHalfInv y.2) ∈ LocalRim.window D.ε D.δ
    rw [LocalRim.foldPoint_rootOf]
    exact h2

/-! ### The inverse of the placement of chart values -/

/-- The rim direction and the two normal coordinates read from an ambient
point: the direction of its transverse part, its axial coordinate, and the
length of its transverse part less one. -/
def readAmbient (m : ℕ) (P : Ambient (m+1)) : Ambient m × ℝ × ℝ :=
  (‖dirRead m P‖⁻¹ • dirRead m P,⟪(refPole m : Ambient (m+1)),P⟫_ℝ,‖dirRead m P‖ - 1)

/-- `readAmbient` inverts the placement of a rim direction and two normal
coordinates. -/
theorem readAmbient_place (θ : RoundBall.Boundary m) (z : Half) :
    readAmbient m (place (refPole m : Ambient (m+1)) (dirEmbed m θ.val) z) =
      (θ.val,z.1,z.2.val) := by
  obtain ⟨a,r⟩ := place_read θ z
  have z0 : 0 ≤ z.2.val := z.2.property
  have pos : 0 < 1+z.2.val := by linarith
  have n : ‖dirRead m (place (refPole m : Ambient (m+1)) (dirEmbed m θ.val) z)‖ = 1+z.2.val := by
    rw [r,norm_smul,Real.norm_of_nonneg pos.le,mem_sphere_zero_iff_norm.mp θ.property,mul_one]
  unfold readAmbient
  rw [a,n,r,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

/-- If the placed chart value is the ambient point `P`, the chart value is
read from `P`. -/
theorem chart_value_eq_readAmbient {θ : RoundBall.Boundary m} {z : Half} {P : Ambient (m+1)}
    (eq : place (refPole m : Ambient (m+1)) (dirEmbed m θ.val) z = P) :
    (θ.val,z.1,z.2.val) = readAmbient m P := by
  rw [← eq,readAmbient_place]

/-- `readAmbient` is smooth where the transverse part does not vanish. -/
theorem contDiffAt_readAmbient {P : Ambient (m+1)} (off : dirRead m P ≠ 0) :
    ContDiffAt ℝ ∞ (readAmbient m) P := by
  have d : ContDiffAt ℝ ∞ (dirRead m) P := (dirRead m).contDiff.contDiffAt
  have nd : ContDiffAt ℝ ∞ (fun Q : Ambient (m+1) => ‖dirRead m Q‖) P := d.norm ℝ off
  have inner : ContDiffAt ℝ ∞ (fun Q : Ambient (m+1) => ⟪(refPole m : Ambient (m+1)),Q⟫_ℝ) P :=
    contDiffAt_const.inner ℝ contDiffAt_id
  exact ((nd.inv (norm_ne_zero_iff.mpr off)).smul d).prodMk
    (inner.prodMk (nd.sub contDiffAt_const))

end CalibratedBoth
end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedBoth.ordinary_end0,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedBoth.ordinary_end1,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedBoth.ordinary_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedBoth.calibratedChart_target,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedBoth.readAmbient_place,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedBoth.contDiffAt_readAmbient] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
