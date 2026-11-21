import ExtendibilityPaper.SectionNine.BridgeCalibratedFarReferenceData
import ExtendibilityPaper.SectionNine.BridgeCorrectedReferencePlacement
import ExtendibilityPaper.SectionNine.BridgeAttachmentLocalRimFaceChart

/-! The calibrated rim chart of the near cut of the reference is the
physical chart of the uncut ball, under the corrected placement.

Let `K` be a near correction and `K.point` the corrected placement of the
reference attachment onto the closed unit ball. At the near face the
middle disk is labelled by `nearChart m` and the end by `backChart m`.

Under the corrected placement both sheets are single folds of the physical
half balls in one raw collar point `w = (1 - t) • backChart x`: the middle
sheet point `(1 - t) • nearChart x` is placed at the point `v` of the
middle piece with `fold v = w`, for `(t,x)` in the open set `K.nearSheet`,
and the end sheet point `w` is placed at the point `v'` of the near end
with `fold (mirror v') = w`. The point `w` has the profile of the sheet
and the converted rim direction, by the frame of the far face, which is the
frame of `backChart m`.

The set `K.nearSheet` is an open neighborhood of the closed near face, of
no prescribed size. By compactness of the rim it contains a product
window: all `(t,x)` with `|t| < δ₁` and `1 - ε₁ < ‖x‖ < 1 + ε₁`. Rim data of
the reference diagram at the near face exist at every small width and
depth, with the two labels as their charts. Taking the width at most `ε₁`
and the depth at most `δ₁` puts the whole window of the rim data inside
`K.nearSheet`.

For such rim data `D`, at every point `q` of the source of the calibrated
chart, on the middle sheet and on the end sheet,

  `place axis (dirEmbed m θ) z = physicalChart (K.point q)`,

with `(θ,z)` the value of the calibrated chart at `q`. The point
`K.point q` lies in the source of the physical chart, which is smooth there
with smooth inverse. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half Glue place physicalChart)
open ExtendibilityPaper.SectionNine.BridgeSlitRim.CollarCalibration
open CalibratedFar

namespace CalibratedNear

/-! ### Readings in an inner product space -/

section General
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {p : X}

/-- The middle sheet of the near cut. If the fold of a point of the half
ball has the profile of the sheet point `q`, the slit chart of the
calibrated coordinates, placed along the transverse direction, is the
physical chart at the point. -/
theorem near_middle_reading (hp : ‖p‖ = 1) {v : X} (hv : v ∈ halfBall p) {q : Half}
    (hq : profile p (fold p v) = sheetProfile (q.1,q.2.val)) :
    place p (BridgeSlitRim.direction p (fold p v))
        (BridgeSlitRim.chart (Quot.mk Glue (.inl (LocalRim.calibHalf q)))) =
      physicalChart hp v := by
  obtain ⟨z,z1,z2,left,-⟩ := BridgeSlitRim.folded_reference_rim_coordinates hp hv
  rw [calibHalf_eq (w:=profile p (fold p v)) hq z1 z2]
  exact left

/-- The end sheet of the near cut. If the fold of the mirror image of a
point of the near end has the profile of the sheet point `q`, the slit
chart of the calibrated coordinates on the second sheet, placed along the
transverse direction, is the physical chart at the point. -/
theorem near_end_reading (hp : ‖p‖ = 1) {v : X} (hv : v ∈ end0 p) {q : Half}
    (hq : profile p (fold p (mirror p v)) = sheetProfile (q.1,q.2.val)) :
    place p (BridgeSlitRim.direction p (fold p (mirror p v)))
        (BridgeSlitRim.chart (Quot.mk Glue (.inr (LocalRim.calibHalf q)))) =
      physicalChart hp v := by
  have h₁ : mirror p v ∈ halfBall p := (mirror_bijOn hp).mapsTo hv
  obtain ⟨z,z1,z2,-,right⟩ := BridgeSlitRim.folded_reference_rim_coordinates hp h₁
  rw [BridgeSlitRim.physicalChart_mirror hp,mirror_mirror hp] at right
  rw [calibHalf_eq (w:=profile p (fold p (mirror p v))) hq z1 z2]
  exact right

/-- A point of the closed unit ball off the axis is in the source of the
physical chart. -/
theorem mem_physicalChart_source (hp : ‖p‖ = 1) {v : X} (hv : ‖v‖ ≤ 1) (off : perp p v ≠ 0) :
    v ∈ (physicalChart hp).source := by
  change BridgeSlitRim.splitAxis p v ∈ BridgeSlitRim.readDomain
  have inward : 0 ≤ (BridgeSlitRim.meridianData (BridgeSlitRim.splitAxis p v)).2 := by
    rw [← BridgeSlitRim.unitBall_iff_inward]
    change ⟪p,v⟫_ℝ^2 + ‖perp p v‖^2 ≤ 1
    rw [profile_sq hp]
    nlinarith [norm_nonneg v]
  exact ⟨norm_pos_iff.mpr off,by linarith⟩

/-- The fold of a point on the axis is on the axis. -/
theorem perp_ne_of_fold (hp : ‖p‖ = 1) {v : X} (h : perp p (fold p v) ≠ 0) : perp p v ≠ 0 := by
  intro zero
  apply h
  rw [perp_fold hp,zero,smul_zero]

end General

variable {m : ℕ}

/-! ### The raw collar point of the back label -/

/-- The raw collar point of the back label at the rim direction `θ` and the
normal coordinates `p`: its profile is the sheet profile and its
transverse direction is the converted rim direction. -/
theorem back_profile_direction (θ : RoundBall.Boundary m) {p : Half} (hs : -1 < p.1)
    (ht : p.2.val < 1) :
    profile (refPole m : Ambient (m+1))
        (outerCollar (backChart m) (p.2.val,(1+p.1) • θ.val)) = sheetProfile (p.1,p.2.val) ∧
      BridgeSlitRim.direction (refPole m : Ambient (m+1))
        (outerCollar (backChart m) (p.2.val,(1+p.1) • θ.val)) = dirEmbed m θ.val := by
  have e : LocalRim.sheetVec (backHomeomorph m) θ p =
      outerCollar (backChart m) (p.2.val,(1+p.1) • θ.val) := by
    change (1 - p.2.val) • (backHomeomorph m ((1+p.1) • θ.val)).val =
      (1 - p.2.val) • (backChart m ((1+p.1) • θ.val)).val
    rw [backHomeomorph_apply]
  rw [← e]
  exact sheetVec_profile_direction (backHomeomorph m) θ hs ht (backHomeomorph_apply _)

/-! ### A product window inside the near sheet -/

/-- An open set of collar parameters which contains the rim at level zero
contains a product window around it. -/
theorem exists_product_window {U : Set (ℝ × Ambient m)} (op : IsOpen U)
    (rim : ({0} : Set ℝ) ×ˢ sphere (0:Ambient m) 1 ⊆ U) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (t : ℝ) (x : Ambient m), |t| < δ → 1-ε < ‖x‖ → ‖x‖ < 1+ε → (t,x) ∈ U := by
  obtain ⟨A,B,openA,openB,zeroA,sphereB,incl⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0:Ambient m) 1) op rim
  obtain ⟨δ₀,hδ₀,ballA⟩ := Metric.isOpen_iff.mp openA 0 (zeroA (mem_singleton 0))
  obtain ⟨ρ,hρ,thick⟩ :=
    (isCompact_sphere (0:Ambient m) 1).exists_thickening_subset_open openB sphereB
  refine ⟨min ρ (1/2),min δ₀ (1/2),lt_min hρ (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),lt_min hδ₀ (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro t x ht lo hi
  have e1 := min_le_left ρ (1/2 : ℝ)
  have e2 := min_le_right ρ (1/2 : ℝ)
  have d1 := min_le_left δ₀ (1/2 : ℝ)
  have npos : 0 < ‖x‖ := by linarith
  apply incl
  refine ⟨ballA ?_,thick ?_⟩
  · rw [mem_ball,Real.dist_eq,sub_zero]
    linarith
  · have unit : ‖x‖⁻¹ • x ∈ sphere (0:Ambient m) 1 := by
      rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ npos.ne']
    have radial : dist x (‖x‖⁻¹ • x) = |‖x‖-1| := by
      have split : x-‖x‖⁻¹ • x = (1-‖x‖⁻¹) • x := by rw [sub_smul,one_smul]
      rw [dist_eq_norm,split,norm_smul,Real.norm_eq_abs]
      calc |1-‖x‖⁻¹| * ‖x‖ = |1-‖x‖⁻¹| * |‖x‖| := by rw [abs_of_pos npos]
        _ = |(1-‖x‖⁻¹)*‖x‖| := (abs_mul _ _).symm
        _ = |‖x‖-1| := by rw [sub_mul,one_mul,inv_mul_cancel₀ npos.ne']
    rw [mem_thickening_iff]
    refine ⟨_,unit,?_⟩
    rw [radial,abs_lt]
    constructor <;> linarith

/-- The near sheet of a correction contains a product window around the
rim. Its size depends on the correction. -/
theorem NearCorrection_window (K : NearCorrection m) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (t : ℝ) (x : Ambient m), |t| < δ → 1-ε < ‖x‖ → ‖x‖ < 1+ε → (t,x) ∈ K.nearSheet :=
  exists_product_window K.isOpen_nearSheet (fun _ hq =>
    K.face_subset_nearSheet ⟨hq.1,sphere_subset_closedBall hq.2⟩)

/-! ### The chart identity -/

variable [NeZero m]

/-- The middle sheet of the near rim. -/
theorem calibrated_near_middle (K : NearCorrection m)
    (D : LocalRim.RimData (refMiddle m) (refEnd m) false)
    (agreeF : ∀ x ∈ LocalRim.annulus m D.ε, D.F x = refMiddleChart m false x)
    (θ : RoundBall.Boundary m) {p : Half} (hp : p ∈ LocalRim.window D.ε D.δ)
    (inside : ((p.2.val,(1+p.1) • θ.val) : ℝ × Ambient m) ∈ K.nearSheet) :
    Attachment.middle (refMiddle m) (refEnd m) (LocalRim.sheetVec D.F θ p) ∈
        D.calibratedChart.source ∧
      (D.calibratedChart
        (Attachment.middle (refMiddle m) (refEnd m) (LocalRim.sheetVec D.F θ p))).1 = θ ∧
      K.point (Attachment.middle (refMiddle m) (refEnd m) (LocalRim.sheetVec D.F θ p)) ∈
        (physicalChart (norm_refPole (m:=m))).source ∧
      place (refPole m : Ambient (m+1)) (dirEmbed m θ.val)
          (D.calibratedChart
            (Attachment.middle (refMiddle m) (refEnd m) (LocalRim.sheetVec D.F θ p))).2 =
        physicalChart norm_refPole
          (K.point (Attachment.middle (refMiddle m) (refEnd m) (LocalRim.sheetVec D.F θ p))) := by
  obtain ⟨src,val⟩ := D.calibratedChart_middle θ hp
  have hs := abs_lt.mp hp.1
  have s1 : -1 < p.1 := by linarith [D.ε_lt]
  have t1 : p.2.val < 1 := by linarith [hp.2,D.δ_lt]
  have xa := (LocalRim.polar_mem_annulus (m:=m) D.ε_lt θ hp).2
  have he : D.F ((1+p.1) • θ.val) = nearChart m ((1+p.1) • θ.val) := agreeF _ xa
  have col : LocalRim.sheetVec D.F θ p =
      outerCollar (nearChart m) (p.2.val,(1+p.1) • θ.val) := by
    change (1 - p.2.val) • (D.F ((1+p.1) • θ.val)).val =
      (1 - p.2.val) • (nearChart m ((1+p.1) • θ.val)).val
    rw [he]
  obtain ⟨hmid,fd⟩ := K.fold_point_near inside p.2.property
  rw [← col] at hmid fd
  obtain ⟨prof,dir⟩ := back_profile_direction θ s1 t1
  have key := near_middle_reading (norm_refPole (m:=m)) hmid.1 (q:=p) (by rw [fd]; exact prof)
  rw [fd,dir] at key
  have im := sheetProfile_im_pos (p:=(p.1,p.2.val)) s1 t1
  have off : perp (refPole m : Ambient (m+1))
      (outerCollar (backChart m) (p.2.val,(1+p.1) • θ.val)) ≠ 0 := by
    intro zero
    have n := congrArg Complex.im prof
    change ‖perp (refPole m : Ambient (m+1))
      (outerCollar (backChart m) (p.2.val,(1+p.1) • θ.val))‖ = _ at n
    rw [zero,norm_zero] at n
    linarith
  have mem := mem_physicalChart_source (norm_refPole (m:=m)) hmid.1.1
    (perp_ne_of_fold norm_refPole (by rw [fd]; exact off))
  refine ⟨src,by rw [val],mem,?_⟩
  rw [val]
  exact key

/-- The end sheet of the near rim. -/
theorem calibrated_near_tip (K : NearCorrection m)
    (D : LocalRim.RimData (refMiddle m) (refEnd m) false)
    (agreeH : ∀ x ∈ LocalRim.annulus m D.ε, D.H x = refEndChart m false x)
    (θ : RoundBall.Boundary m) {p : Half} (hp : p ∈ LocalRim.window D.ε D.δ) :
    Attachment.tip (refMiddle m) (refEnd m) false (LocalRim.sheetVec D.H θ p) ∈
        D.calibratedChart.source ∧
      (D.calibratedChart
        (Attachment.tip (refMiddle m) (refEnd m) false (LocalRim.sheetVec D.H θ p))).1 = θ ∧
      K.point (Attachment.tip (refMiddle m) (refEnd m) false (LocalRim.sheetVec D.H θ p)) ∈
        (physicalChart (norm_refPole (m:=m))).source ∧
      place (refPole m : Ambient (m+1)) (dirEmbed m θ.val)
          (D.calibratedChart
            (Attachment.tip (refMiddle m) (refEnd m) false (LocalRim.sheetVec D.H θ p))).2 =
        physicalChart norm_refPole
          (K.point (Attachment.tip (refMiddle m) (refEnd m) false
            (LocalRim.sheetVec D.H θ p))) := by
  obtain ⟨src,val⟩ := D.calibratedChart_tip θ hp
  obtain ⟨hv,-,-⟩ := LocalRim.sheetVec_spec D.H D.ε_lt D.δ_lt D.subH θ hp
  have hs := abs_lt.mp hp.1
  have s1 : -1 < p.1 := by linarith [D.ε_lt]
  have t1 : p.2.val < 1 := by linarith [hp.2,D.δ_lt]
  have xa := (LocalRim.polar_mem_annulus (m:=m) D.ε_lt θ hp).2
  have he : D.H ((1+p.1) • θ.val) = backChart m ((1+p.1) • θ.val) := agreeH _ xa
  have col : LocalRim.sheetVec D.H θ p =
      outerCollar (backChart m) (p.2.val,(1+p.1) • θ.val) := by
    change (1 - p.2.val) • (D.H ((1+p.1) • θ.val)).val =
      (1 - p.2.val) • (backChart m ((1+p.1) • θ.val)).val
    rw [he]
  obtain ⟨hend,fd⟩ := K.unfold_point_tip_near hv
  obtain ⟨prof,dir⟩ := back_profile_direction θ s1 t1
  rw [← col] at prof dir
  have key := near_end_reading (norm_refPole (m:=m)) hend (q:=p) (by rw [fd]; exact prof)
  rw [fd,dir] at key
  have im := sheetProfile_im_pos (p:=(p.1,p.2.val)) s1 t1
  have off : perp (refPole m : Ambient (m+1)) (LocalRim.sheetVec D.H θ p) ≠ 0 := by
    intro zero
    have n := congrArg Complex.im prof
    change ‖perp (refPole m : Ambient (m+1)) (LocalRim.sheetVec D.H θ p)‖ = _ at n
    rw [zero,norm_zero] at n
    linarith
  have offMirror := perp_ne_of_fold (norm_refPole (m:=m)) (by rw [fd]; exact off)
  rw [ThreeDiskReference.CollarCalibration.perp_mirror norm_refPole] at offMirror
  have mem := mem_physicalChart_source (norm_refPole (m:=m)) hend.1 offMirror
  refine ⟨src,by rw [val],mem,?_⟩
  rw [val]
  exact key

/-- The near-cut chart identity for rim data whose window lies in the near
sheet. At every point of the source of the calibrated rim chart of the
near face, on both sheets, the corrected placement of the point lies in the
source of the physical chart, and the chart value placed in the ambient
space by the converted rim direction and the two normal coordinates is the
physical chart of the uncut ball at that point. -/
theorem calibrated_near_chart (K : NearCorrection m)
    (D : LocalRim.RimData (refMiddle m) (refEnd m) false)
    (agreeF : ∀ x ∈ LocalRim.annulus m D.ε, D.F x = refMiddleChart m false x)
    (agreeH : ∀ x ∈ LocalRim.annulus m D.ε, D.H x = refEndChart m false x)
    (inside : ∀ (θ : RoundBall.Boundary m) (p : Half), p ∈ LocalRim.window D.ε D.δ →
      ((p.2.val,(1+p.1) • θ.val) : ℝ × Ambient m) ∈ K.nearSheet) :
    ∀ q ∈ D.calibratedChart.source,
      K.point q ∈ (physicalChart (norm_refPole (m:=m))).source ∧
        place (refPole m : Ambient (m+1)) (dirEmbed m (D.calibratedChart q).1.val)
            (D.calibratedChart q).2 =
          physicalChart norm_refPole (K.point q) := by
  intro q hq
  rw [LocalRim.RimData.calibratedChart_source] at hq
  have win : BridgeSlitRim.foldPoint (D.rimChart q).2 ∈ LocalRim.window D.ε D.δ :=
    D.rimChart.map_source hq
  have back : D.invFun (D.rimChart q) = q := D.rimChart.left_inv hq
  by_cases s : 0 ≤ (D.rimChart q).2.1
  · rw [D.invFun_of_nonneg s] at back
    obtain ⟨-,first,mem,third⟩ :=
      calibrated_near_middle K D agreeF (D.rimChart q).1 win (inside _ _ win)
    rw [back] at first mem third
    rw [first]
    exact ⟨mem,third⟩
  · rw [D.invFun_of_neg s] at back
    obtain ⟨-,first,mem,third⟩ := calibrated_near_tip K D agreeH (D.rimChart q).1 win
    rw [back] at first mem third
    rw [first]
    exact ⟨mem,third⟩

omit [NeZero m] in
/-- Rim data of the reference diagram at the near face whose whole window
lies in the near sheet of the correction. The width and the depth are
chosen by compactness of the rim. The charts are the two labels of the
near face on the whole parameter space. -/
theorem exists_near_rimData (K : NearCorrection m) :
    ∃ D : LocalRim.RimData (refMiddle m) (refEnd m) false, D.δ ≤ 1/4 ∧
      (∀ x, D.F x = refMiddleChart m false x) ∧ (∀ x, D.H x = refEndChart m false x) ∧
      ∀ (θ : RoundBall.Boundary m) (p : Half), p ∈ LocalRim.window D.ε D.δ →
        ((p.2.val,(1+p.1) • θ.val) : ℝ × Ambient m) ∈ K.nearSheet := by
  obtain ⟨ε₁,δ₁,hε₁,ε₁lt,hδ₁,δ₁lt,window⟩ := NearCorrection_window K
  obtain ⟨ε₀,hε₀,data⟩ := LocalRim.exists_rimData (refMiddle m) (refEnd m) false
    (F:=nearChart m) (H:=backChart m) (F':=backChart m) nearChart_openFaceChart
    backChart_openFaceChart backChart_openFaceChart (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    refMiddle_disjoint
  obtain ⟨D,Dε,Dδ,DF,DH⟩ := data (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_left _ _)
    ((min_le_right _ _).trans_lt ε₁lt) (min δ₁ (1/4)) (lt_min hδ₁ (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨D,by rw [Dδ]; exact min_le_right _ _,DF,DH,?_⟩
  intro θ p hp
  rw [Dε,Dδ] at hp
  have hs := abs_lt.mp hp.1
  have e1 := min_le_right ε₀ ε₁
  have d1 := min_le_left δ₁ (1/4 : ℝ)
  have t0 : 0 ≤ p.2.val := p.2.property
  have t1 : p.2.val < min δ₁ (1/4) := hp.2
  have nx : ‖(1+p.1) • θ.val‖ = 1+p.1 := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith),mem_sphere_zero_iff_norm.mp θ.property,
      mul_one]
  apply window
  · rw [abs_of_nonneg t0]
    linarith
  · rw [nx]
    linarith
  · rw [nx]
    linarith

/-- The near-cut chart identity. There are rim data `D` of the reference
diagram at the near face, with the labels `nearChart m` and `backChart m`
as charts, such that at every point `q` of the source of the calibrated
chart, on both sheets:

* the corrected placement `K.point q` lies in the source of the physical
  chart of the uncut ball;
* the physical chart is smooth at that point and its inverse is smooth at
  the value;
* the calibrated chart value, placed by the converted rim direction and
  the two normal coordinates, is the physical chart at `K.point q`.

Every point of the closed near face within `D.ε` of the rim, the rim
included, is in the source of the calibrated chart. -/
theorem exists_calibrated_near_reference (K : NearCorrection m) :
    ∃ D : LocalRim.RimData (refMiddle m) (refEnd m) false, D.δ ≤ 1/4 ∧
      (∀ x, D.F x = refMiddleChart m false x) ∧ (∀ x, D.H x = refEndChart m false x) ∧
      (∀ x : RoundBall.Source m, 1 - D.ε < ‖x.val‖ →
        Attachment.middle (refMiddle m) (refEnd m) (refMiddle m false x).val ∈
          D.calibratedChart.source) ∧
      ∀ q ∈ D.calibratedChart.source,
        K.point q ∈ (physicalChart (norm_refPole (m:=m))).source ∧
        ContDiffAt ℝ ∞ (physicalChart (norm_refPole (m:=m))) (K.point q) ∧
        ContDiffAt ℝ ∞ (physicalChart (norm_refPole (m:=m))).symm
          (physicalChart norm_refPole (K.point q)) ∧
        place (refPole m : Ambient (m+1)) (dirEmbed m (D.calibratedChart q).1.val)
            (D.calibratedChart q).2 =
          physicalChart norm_refPole (K.point q) := by
  obtain ⟨D,quarter,DF,DH,inside⟩ := exists_near_rimData K
  refine ⟨D,quarter,DF,DH,?_,?_⟩
  · intro x hx
    rw [LocalRim.RimData.calibratedChart_source]
    exact D.face_mem_source x hx
  · intro q hq
    obtain ⟨mem,eq⟩ := calibrated_near_chart K D (fun x _ => DF x) (fun x _ => DH x) inside q hq
    exact ⟨mem,BridgeSlitRim.smooth_physicalChart norm_refPole mem,
      BridgeSlitRim.smooth_physicalChart_symm norm_refPole
        ((physicalChart norm_refPole).map_source mem),eq⟩

end CalibratedNear
end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedNear.near_middle_reading,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedNear.near_end_reading,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedNear.exists_product_window,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedNear.calibrated_near_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedNear.calibrated_near_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedNear.calibrated_near_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedNear.exists_near_rimData,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedNear.exists_calibrated_near_reference] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
