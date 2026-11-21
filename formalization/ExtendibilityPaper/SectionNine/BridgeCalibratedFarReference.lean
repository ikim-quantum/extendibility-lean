import ExtendibilityPaper.SectionNine.BridgeReferenceCollarCalibrationReference
import ExtendibilityPaper.SectionNine.BridgeReferenceQuotient
import ExtendibilityPaper.SectionNine.BridgeReferenceRimComparisons
import ExtendibilityPaper.SectionNine.BridgeCapRigidCoordinates

/-! The calibrated rim chart of the far cut of the reference is the
physical chart of the uncut ball.

The far face of the reference attachment is labelled on both sheets by
`backChart m`, the stereographic chart of factor two of the hemisphere away
from the axis `refPole m`. Let `D` be rim data of the reference diagram at
the far face whose two sphere charts agree with `backChart m` on the
annulus of the rim.

The frame of `reference_cap_frame` at the pole `-refPole m` is a linear
isometry of `ℝ × Ambient m` onto `Ambient (m+1)`. It sends the first axis
to `refPole m`, and its restriction `dirEmbed m` to the second factor is a
linear isometric embedding of the face parameter space onto the hyperplane
orthogonal to the axis, with the continuous linear left inverse
`dirRead m`. In this frame

  `backChart m x = ((‖x‖² - 1) / (1 + ‖x‖²)) • axis + (2 / (1 + ‖x‖²)) • dirEmbed m x`,

so a sheet point with rim direction `θ` and normal coordinates `p` is
`re • axis + im • dirEmbed m θ` with `re + i im = sheetProfile p`. Its
profile is `sheetProfile p` and its transverse direction is `dirEmbed m θ`.

Hence, at every point `q` of the source of the calibrated chart of `D`,
on the middle sheet and on the end sheet,

  `place axis (dirEmbed m θ) z = physicalChart (sigma (fold v))`,

where `(θ,z)` is the value of the calibrated chart at `q` and `v` is the
point of the uncut ball under `q`. The map `sigma ∘ fold` is a smooth
chart of the uncut ball around the far cutting disk, and its composition
with the physical chart contains the far rim in its source. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half Glue cayley meridian place physicalChart)
open ExtendibilityPaper.SectionNine.BridgeSlitRim.CollarCalibration

namespace CalibratedFar

/-! ### Readings in an inner product space -/

section General
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : V}

/-- The slit point of a profile which is a sheet profile is the calibrated
point. -/
theorem calibHalf_eq {q z : Half} {w : ℂ} (hw : w = sheetProfile (q.1,q.2.val))
    (h1 : z.1 = -(cayley w).im) (h2 : z.2.val = -(cayley w).re) : LocalRim.calibHalf q = z := by
  subst hw
  apply Prod.ext
  · change (meridian (sheetProfile (q.1,q.2.val))).1 = z.1
    exact h1.symm
  · apply Subtype.ext
    change max (meridian (sheetProfile (q.1,q.2.val))).2 0 = z.2.val
    have second : (meridian (sheetProfile (q.1,q.2.val))).2 = z.2.val := h2.symm
    rw [second,max_eq_left z.2.property]

theorem join_inner (hp : ‖p‖ = 1) {d : V} (hd : ⟪p,d⟫_ℝ = 0) (A B : ℝ) :
    ⟪p,A • p + B • d⟫_ℝ = A := by
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hd,
    real_inner_self_eq_norm_sq,hp]
  ring

theorem join_perp (hp : ‖p‖ = 1) {d : V} (hd : ⟪p,d⟫_ℝ = 0) (A B : ℝ) :
    perp p (A • p + B • d) = B • d := by
  unfold perp
  rw [join_inner hp hd]
  abel

/-- The profile of a point with axial coordinate `A` and transverse
coordinate `B ≥ 0` along a unit vector orthogonal to the axis. -/
theorem join_profile (hp : ‖p‖ = 1) {d : V} (hd : ⟪p,d⟫_ℝ = 0) (nd : ‖d‖ = 1) (A : ℝ) {B : ℝ}
    (hB : 0 ≤ B) : profile p (A • p + B • d) = ⟨A,B⟩ :=
  Complex.ext (join_inner hp hd A B) (by
    change ‖perp p (A • p + B • d)‖ = B
    rw [join_perp hp hd,norm_smul,nd,mul_one,Real.norm_of_nonneg hB])

/-- The transverse direction of such a point with `B > 0`. -/
theorem join_direction (hp : ‖p‖ = 1) {d : V} (hd : ⟪p,d⟫_ℝ = 0) (nd : ‖d‖ = 1) (A : ℝ) {B : ℝ}
    (hB : 0 < B) : BridgeSlitRim.direction p (A • p + B • d) = d := by
  unfold BridgeSlitRim.direction
  rw [join_perp hp hd,norm_smul,nd,mul_one,Real.norm_of_nonneg hB.le,smul_smul,
    inv_mul_cancel₀ hB.ne',one_smul]

/-- The middle sheet of the far cut. If the unfolded middle point has the
profile of the sheet point `q`, the slit chart of the calibrated
coordinates, placed along the transverse direction, is the physical chart
at `sigma (fold v)`. -/
theorem far_middle_reading (hp : ‖p‖ = 1) {v : V} (hv : v ∈ mid p) {q : Half}
    (hq : profile p (unfoldMid p v) = sheetProfile (q.1,q.2.val)) :
    place p (BridgeSlitRim.direction p (unfoldMid p v))
        (BridgeSlitRim.chart (Quot.mk Glue (.inl (LocalRim.calibHalf q)))) =
      physicalChart hp (sigma p (fold p v)) := by
  have h₁ : sigma p (fold p v) ∈ halfBall p := (sigma_fold_bijOn_mid hp).mapsTo hv
  obtain ⟨z,z1,z2,left,-⟩ := BridgeSlitRim.folded_reference_rim_coordinates hp h₁
  rw [calibHalf_eq (w:=profile p (unfoldMid p v)) hq z1 z2]
  exact left

/-- The end sheet of the far cut. If the unfolded end point has the
profile of the sheet point `q`, the slit chart of the calibrated
coordinates on the second sheet, placed along the transverse direction, is
the physical chart at `sigma (fold v)`. -/
theorem far_end_reading (hp : ‖p‖ = 1) {v : V} (hv : v ∈ end1 p) {q : Half}
    (hq : profile p (unfoldEnd1 p v) = sheetProfile (q.1,q.2.val)) :
    place p (BridgeSlitRim.direction p (unfoldEnd1 p v))
        (BridgeSlitRim.chart (Quot.mk Glue (.inr (LocalRim.calibHalf q)))) =
      physicalChart hp (sigma p (fold p v)) := by
  have h₀ : sigma p (fold p v) ∈ end0 p := (sigma_fold_bijOn_end1 hp).mapsTo hv
  have h₁ : mirror p (sigma p (fold p v)) ∈ halfBall p := (mirror_bijOn hp).mapsTo h₀
  obtain ⟨z,z1,z2,-,right⟩ := BridgeSlitRim.folded_reference_rim_coordinates hp h₁
  rw [BridgeSlitRim.physicalChart_mirror hp,mirror_mirror hp] at right
  rw [calibHalf_eq (w:=profile p (unfoldEnd1 p v)) hq z1 z2]
  exact right

end General

/-! ### The frame of the far face -/

variable {m : ℕ}

/-- The frame of the stereographic chart of the far face. -/
def refFrame (m : ℕ) : WithLp 2 (ℝ × Ambient m) ≃ₗᵢ[ℝ] Ambient (m+1) :=
  (reference_cap_frame (-refPole m)).choose

/-- The frame as a continuous linear map of the product. -/
def frameL (m : ℕ) : ℝ × Ambient m →L[ℝ] Ambient (m+1) :=
  (refFrame m).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient m)).symm.toContinuousLinearMap

theorem frameL_apply (z : ℝ × Ambient m) : frameL m z = refFrame m (WithLp.toLp 2 z) := rfl

theorem norm_frameL_sq (z : ℝ × Ambient m) : ‖frameL m z‖^2 = z.1^2 + ‖z.2‖^2 := by
  rw [frameL_apply,LinearIsometryEquiv.norm_map]
  have hn := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 z)
  change ‖WithLp.toLp 2 z‖^2 = ‖z.1‖^2 + ‖z.2‖^2 at hn
  rw [hn,Real.norm_eq_abs,sq_abs]

/-- The conversion of a face parameter into an ambient vector orthogonal
to the axis: a continuous linear isometric embedding. -/
def dirEmbed (m : ℕ) : Ambient m →L[ℝ] Ambient (m+1) :=
  (frameL m).comp (ContinuousLinearMap.inr ℝ ℝ (Ambient m))

/-- The continuous linear left inverse of the direction conversion. -/
def dirRead (m : ℕ) : Ambient (m+1) →L[ℝ] Ambient m :=
  (ContinuousLinearMap.snd ℝ ℝ (Ambient m)).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient m)).toContinuousLinearMap.comp
      (refFrame m).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem dirEmbed_apply (x : Ambient m) : dirEmbed m x = frameL m (0,x) := rfl

theorem dirRead_frameL (z : ℝ × Ambient m) : dirRead m (frameL m z) = z.2 := by
  change (WithLp.ofLp ((refFrame m).symm (refFrame m (WithLp.toLp 2 z)))).2 = z.2
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- The direction conversion is inverted by `dirRead`. -/
theorem dirRead_dirEmbed (x : Ambient m) : dirRead m (dirEmbed m x) = x :=
  dirRead_frameL (0,x)

/-- The direction conversion preserves the norm. -/
theorem norm_dirEmbed (x : Ambient m) : ‖dirEmbed m x‖ = ‖x‖ := by
  have sq := norm_frameL_sq (m:=m) (0,x)
  rw [← dirEmbed_apply] at sq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [sq]; simp)

/-- Both maps of the direction conversion are smooth. -/
theorem contDiff_dirEmbed : ContDiff ℝ ∞ (dirEmbed m) := (dirEmbed m).contDiff

theorem contDiff_dirRead : ContDiff ℝ ∞ (dirRead m) := (dirRead m).contDiff

theorem capRadius_zero : capRadius 0 = 2 := by
  unfold capRadius
  norm_num

/-- The label of the far face in the frame. -/
theorem backChart_val (x : Ambient m) :
    (backChart m x : Ambient (m+1)) =
      frameL m ((‖x‖^2-1)/(1+‖x‖^2),(2/(1+‖x‖^2)) • x) := by
  change ((chartAt (Ambient m) (-refPole m)).symm (capRadius 0 • x)).val = _
  rw [capRadius_zero]
  exact (reference_cap_frame (-refPole m)).choose_spec x

/-- The axial height of the label of the far face. -/
theorem inner_backChart (x : Ambient m) :
    ⟪(refPole m : Ambient (m+1)),(backChart m x : Ambient (m+1))⟫_ℝ = (‖x‖^2-1)/(‖x‖^2+1) := by
  have h := ThreeDiskReference.CollarCalibration.inner_stereographic_face (-refPole m) x
  have nn : -(-refPole m : RoundBall.Boundary (m+1)).val = (refPole m).val := neg_neg _
  rw [nn] at h
  change ⟪(refPole m).val,((chartAt (Ambient m) (-refPole m)).symm (capRadius 0 • x)).val⟫_ℝ = _
  rw [capRadius_zero]
  exact h

/-- The frame sends the first axis to the axis of the reference. -/
theorem frameL_axis : frameL m (1,0) = (refPole m : Ambient (m+1)) := by
  have spec := backChart_val (m:=m) 0
  have e : (((‖(0:Ambient m)‖^2-1)/(1+‖(0:Ambient m)‖^2),(2/(1+‖(0:Ambient m)‖^2)) • (0:Ambient m)) :
      ℝ × Ambient m) = (-1 : ℝ) • ((1:ℝ),(0:Ambient m)) := by
    apply Prod.ext <;> simp
  rw [e,map_smul,neg_one_smul] at spec
  have inner := inner_backChart (m:=m) 0
  rw [norm_zero] at inner
  norm_num at inner
  have opp := (inner_eq_neg_one_iff_of_norm_eq_one (norm_refPole (m:=m))
    (norm_backChart (m:=m) 0)).mp inner
  rw [spec,neg_neg] at opp
  exact opp.symm

theorem frameL_decomp (u : ℝ) (y : Ambient m) :
    frameL m (u,y) = u • (refPole m : Ambient (m+1)) + dirEmbed m y := by
  have e : ((u,y) : ℝ × Ambient m) = u • ((1:ℝ),(0:Ambient m)) + ((0:ℝ),y) := by
    apply Prod.ext <;> simp
  rw [e,map_add,map_smul,frameL_axis]
  rfl

/-- The image of the direction conversion is orthogonal to the axis. -/
theorem inner_dirEmbed (y : Ambient m) :
    ⟪(refPole m : Ambient (m+1)),dirEmbed m y⟫_ℝ = 0 := by
  have sq := norm_frameL_sq (m:=m) (1,y)
  rw [frameL_decomp,one_smul,norm_add_sq_real,norm_refPole,norm_dirEmbed] at sq
  change 1^2 + 2 * ⟪(refPole m : Ambient (m+1)),dirEmbed m y⟫_ℝ + ‖y‖^2 = 1^2 + ‖y‖^2 at sq
  linarith

/-- The label of the far face in axial and transverse coordinates. -/
theorem backChart_decomp (x : Ambient m) :
    (backChart m x : Ambient (m+1)) =
      ((‖x‖^2-1)/(1+‖x‖^2)) • (refPole m : Ambient (m+1)) + (2/(1+‖x‖^2)) • dirEmbed m x := by
  rw [backChart_val,frameL_decomp,map_smul]

/-! ### Sheet points over the far face -/

/-- A sheet point over a chart which is the label of the far face at the
face parameter of the point: its axial and transverse coordinates are the
real and imaginary parts of the sheet profile, and its transverse
direction is the converted rim direction. -/
theorem sheetVec_decomp (e : OpenPartialHomeomorph (Ambient m) (RoundBall.Boundary (m+1)))
    (θ : RoundBall.Boundary m) {p : Half} (hs : -1 ≤ p.1)
    (he : e ((1+p.1) • θ.val) = backChart m ((1+p.1) • θ.val)) :
    LocalRim.sheetVec e θ p =
      (sheetProfile (p.1,p.2.val)).re • (refPole m : Ambient (m+1)) +
        (sheetProfile (p.1,p.2.val)).im • dirEmbed m θ.val := by
  have nx : ‖(1+p.1) • θ.val‖ = 1+p.1 := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith),mem_sphere_zero_iff_norm.mp θ.property,
      mul_one]
  change (1 - p.2.val) • (e ((1+p.1) • θ.val)).val =
    ((1-p.2.val)*(((1+p.1)^2-1)/((1+p.1)^2+1))) • (refPole m : Ambient (m+1)) +
      ((1-p.2.val)*(2*(1+p.1)/((1+p.1)^2+1))) • dirEmbed m θ.val
  rw [he,backChart_decomp,nx,map_smul,smul_add,smul_smul,smul_smul,smul_smul]
  have c1 : (1-p.2.val)*(((1+p.1)^2-1)/(1+(1+p.1)^2)) =
      (1-p.2.val)*(((1+p.1)^2-1)/((1+p.1)^2+1)) := by ring
  have c2 : (1-p.2.val)*(2/(1+(1+p.1)^2))*(1+p.1) =
      (1-p.2.val)*(2*(1+p.1)/((1+p.1)^2+1)) := by ring
  rw [c1,c2]

/-- The profile and the transverse direction of a sheet point over the far
face. -/
theorem sheetVec_profile_direction
    (e : OpenPartialHomeomorph (Ambient m) (RoundBall.Boundary (m+1)))
    (θ : RoundBall.Boundary m) {p : Half} (hs : -1 < p.1) (ht : p.2.val < 1)
    (he : e ((1+p.1) • θ.val) = backChart m ((1+p.1) • θ.val)) :
    profile (refPole m : Ambient (m+1)) (LocalRim.sheetVec e θ p) = sheetProfile (p.1,p.2.val) ∧
      BridgeSlitRim.direction (refPole m : Ambient (m+1)) (LocalRim.sheetVec e θ p) =
        dirEmbed m θ.val := by
  have dec := sheetVec_decomp e θ hs.le he
  have B := sheetProfile_im_pos (p:=(p.1,p.2.val)) hs ht
  have nd : ‖dirEmbed m θ.val‖ = 1 := by
    rw [norm_dirEmbed]
    exact mem_sphere_zero_iff_norm.mp θ.property
  rw [dec]
  exact ⟨join_profile norm_refPole (inner_dirEmbed _) nd _ B.le,
    join_direction norm_refPole (inner_dirEmbed _) nd _ B⟩

/-! ### The chart identity -/

variable [NeZero m]

/-- The middle sheet of the far rim. -/
theorem calibrated_far_middle (D : LocalRim.RimData (refMiddle m) (refEnd m) true)
    (agreeF : ∀ x ∈ LocalRim.annulus m D.ε, D.F x = refMiddleChart m true x)
    (θ : RoundBall.Boundary m) {p : Half} (hp : p ∈ LocalRim.window D.ε D.δ) :
    Attachment.middle (refMiddle m) (refEnd m) (LocalRim.sheetVec D.F θ p) ∈
        D.calibratedChart.source ∧
      (D.calibratedChart
        (Attachment.middle (refMiddle m) (refEnd m) (LocalRim.sheetVec D.F θ p))).1 = θ ∧
      place (refPole m : Ambient (m+1)) (dirEmbed m θ.val)
          (D.calibratedChart
            (Attachment.middle (refMiddle m) (refEnd m) (LocalRim.sheetVec D.F θ p))).2 =
        physicalChart norm_refPole (sigma (refPole m : Ambient (m+1))
          (fold (refPole m : Ambient (m+1)) (refHomeomorph m
            (Attachment.middle (refMiddle m) (refEnd m) (LocalRim.sheetVec D.F θ p))).val)) := by
  obtain ⟨src,val⟩ := D.calibratedChart_middle θ hp
  obtain ⟨hv,-,-⟩ := LocalRim.sheetVec_spec D.F D.ε_lt D.δ_lt D.subF θ hp
  have hs := abs_lt.mp hp.1
  have s1 : -1 < p.1 := by linarith [D.ε_lt]
  have t1 : p.2.val < 1 := by linarith [hp.2,D.δ_lt]
  have xa := (LocalRim.polar_mem_annulus (m:=m) D.ε_lt θ hp).2
  have he : D.F ((1+p.1) • θ.val) = backChart m ((1+p.1) • θ.val) := agreeF _ xa
  obtain ⟨prof,dir⟩ := sheetVec_profile_direction D.F θ s1 t1 he
  have pk := refHomeomorph_middle (m:=m) hv
  have vmid := (packMid_bijOn (norm_refPole (m:=m))).mapsTo hv
  have unf := (packMid_invOn (norm_refPole (m:=m))).2 hv
  have key := far_middle_reading (norm_refPole (m:=m)) vmid (q:=p) (by rw [unf]; exact prof)
  rw [unf,dir] at key
  refine ⟨src,by rw [val],?_⟩
  rw [val,pk]
  exact key

/-- The end sheet of the far rim. -/
theorem calibrated_far_tip (D : LocalRim.RimData (refMiddle m) (refEnd m) true)
    (agreeH : ∀ x ∈ LocalRim.annulus m D.ε, D.H x = refEndChart m true x)
    (θ : RoundBall.Boundary m) {p : Half} (hp : p ∈ LocalRim.window D.ε D.δ) :
    Attachment.tip (refMiddle m) (refEnd m) true (LocalRim.sheetVec D.H θ p) ∈
        D.calibratedChart.source ∧
      (D.calibratedChart
        (Attachment.tip (refMiddle m) (refEnd m) true (LocalRim.sheetVec D.H θ p))).1 = θ ∧
      place (refPole m : Ambient (m+1)) (dirEmbed m θ.val)
          (D.calibratedChart
            (Attachment.tip (refMiddle m) (refEnd m) true (LocalRim.sheetVec D.H θ p))).2 =
        physicalChart norm_refPole (sigma (refPole m : Ambient (m+1))
          (fold (refPole m : Ambient (m+1)) (refHomeomorph m
            (Attachment.tip (refMiddle m) (refEnd m) true (LocalRim.sheetVec D.H θ p))).val)) := by
  obtain ⟨src,val⟩ := D.calibratedChart_tip θ hp
  obtain ⟨hv,-,-⟩ := LocalRim.sheetVec_spec D.H D.ε_lt D.δ_lt D.subH θ hp
  have hs := abs_lt.mp hp.1
  have s1 : -1 < p.1 := by linarith [D.ε_lt]
  have t1 : p.2.val < 1 := by linarith [hp.2,D.δ_lt]
  have xa := (LocalRim.polar_mem_annulus (m:=m) D.ε_lt θ hp).2
  have he : D.H ((1+p.1) • θ.val) = backChart m ((1+p.1) • θ.val) := agreeH _ xa
  obtain ⟨prof,dir⟩ := sheetVec_profile_direction D.H θ s1 t1 he
  have pk : (refHomeomorph m (Attachment.tip (refMiddle m) (refEnd m) true
      (LocalRim.sheetVec D.H θ p))).val =
      packEnd1 (refPole m : Ambient (m+1)) (LocalRim.sheetVec D.H θ p) :=
    refHomeomorph_tip (m:=m) true hv
  have vend := (packEnd1_bijOn (norm_refPole (m:=m))).mapsTo hv
  have unf := (packEnd1_invOn (norm_refPole (m:=m))).2 hv
  have key := far_end_reading (norm_refPole (m:=m)) vend (q:=p) (by rw [unf]; exact prof)
  rw [unf,dir] at key
  refine ⟨src,by rw [val],?_⟩
  rw [val,pk]
  exact key

/-- The far-cut chart identity. At every point of the source of the
calibrated rim chart of the far face, on both sheets, the chart value
placed in the ambient space by the converted rim direction and the two
normal coordinates is the physical chart of the uncut ball at
`sigma (fold v)`, where `v` is the point of the ball under the point of the
attachment. -/
theorem calibrated_far_chart (D : LocalRim.RimData (refMiddle m) (refEnd m) true)
    (agreeF : ∀ x ∈ LocalRim.annulus m D.ε, D.F x = refMiddleChart m true x)
    (agreeH : ∀ x ∈ LocalRim.annulus m D.ε, D.H x = refEndChart m true x) :
    ∀ q ∈ D.calibratedChart.source,
      place (refPole m : Ambient (m+1)) (dirEmbed m (D.calibratedChart q).1.val)
          (D.calibratedChart q).2 =
        physicalChart norm_refPole (sigma (refPole m : Ambient (m+1))
          (fold (refPole m : Ambient (m+1)) (refHomeomorph m q).val)) := by
  intro q hq
  rw [LocalRim.RimData.calibratedChart_source] at hq
  have win : BridgeSlitRim.foldPoint (D.rimChart q).2 ∈ LocalRim.window D.ε D.δ :=
    D.rimChart.map_source hq
  have back : D.invFun (D.rimChart q) = q := D.rimChart.left_inv hq
  by_cases s : 0 ≤ (D.rimChart q).2.1
  · rw [D.invFun_of_nonneg s] at back
    obtain ⟨-,first,third⟩ := calibrated_far_middle D agreeF (D.rimChart q).1 win
    rw [back] at first third
    rw [first]
    exact third
  · rw [D.invFun_of_neg s] at back
    obtain ⟨-,first,third⟩ := calibrated_far_tip D agreeH (D.rimChart q).1 win
    rw [back] at first third
    rw [first]
    exact third

/-- The same identity with the smooth chart of the uncut ball made
explicit. There is a chart `e` of the ambient space around the far cutting
disk, smooth with smooth inverse and equal to `sigma ∘ fold`, such that
`e` followed by the physical chart contains the far rim in its source and
is the placed calibrated chart at every point of the chart source. The
points of the attachment over the source of that composition form an open
set. -/
theorem calibrated_far_chart_smooth (D : LocalRim.RimData (refMiddle m) (refEnd m) true)
    (agreeF : ∀ x ∈ LocalRim.annulus m D.ε, D.F x = refMiddleChart m true x)
    (agreeH : ∀ x ∈ LocalRim.annulus m D.ε, D.H x = refEndChart m true x) :
    ∃ e : OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1)),
      face1 (refPole m : Ambient (m+1)) ⊆ e.source ∧
      (∀ x, e x = sigma (refPole m : Ambient (m+1)) (fold (refPole m : Ambient (m+1)) x)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      rim1 (refPole m : Ambient (m+1)) ⊆ (e.trans (physicalChart norm_refPole)).source ∧
      IsOpen (D.calibratedChart.source ∩ (fun q => (refHomeomorph m q).val) ⁻¹'
        (e.trans (physicalChart norm_refPole)).source) ∧
      ∀ q ∈ D.calibratedChart.source,
        place (refPole m : Ambient (m+1)) (dirEmbed m (D.calibratedChart q).1.val)
            (D.calibratedChart q).2 =
          (e.trans (physicalChart norm_refPole)) (refHomeomorph m q).val := by
  obtain ⟨e,inside,eq,-,sm,si⟩ := far_face_chart (norm_refPole (m:=m))
  refine ⟨e,inside,eq,sm,si,?_,?_,?_⟩
  · intro v hv
    refine ⟨inside ⟨hv.1,hv.2.2⟩,?_⟩
    change e v ∈ (physicalChart norm_refPole).source
    rw [eq]
    exact (BridgeSlitRim.physicalChart_rim norm_refPole hv.2).1
  · exact D.calibratedChart.open_source.inter
      ((e.trans (physicalChart norm_refPole)).open_source.preimage
        (continuous_subtype_val.comp (refHomeomorph m).continuous))
  · intro q hq
    change _ = physicalChart norm_refPole (e (refHomeomorph m q).val)
    rw [eq]
    exact calibrated_far_chart D agreeF agreeH q hq

/-! ### The placement and its inverse -/

omit [NeZero m] in
/-- The placement is inverted by the axial coordinate and `dirRead`. -/
theorem place_read (θ : RoundBall.Boundary m) (z : Half) :
    ⟪(refPole m : Ambient (m+1)),place (refPole m : Ambient (m+1)) (dirEmbed m θ.val) z⟫_ℝ = z.1 ∧
      dirRead m (place (refPole m : Ambient (m+1)) (dirEmbed m θ.val) z) =
        (1+z.2.val) • θ.val := by
  constructor
  · exact join_inner norm_refPole (inner_dirEmbed _) _ _
  · change dirRead m (z.1 • (refPole m : Ambient (m+1)) + (1+z.2.val) • dirEmbed m θ.val) = _
    have axis : dirRead m (refPole m : Ambient (m+1)) = 0 := by
      rw [← frameL_axis]
      exact dirRead_frameL _
    rw [map_add,map_smul,map_smul,axis,dirRead_dirEmbed,smul_zero,zero_add]

omit [NeZero m] in
/-- The placement of the rim direction and the two normal coordinates is
injective. -/
theorem place_injective : Injective fun y : RoundBall.Boundary m × Half =>
    place (refPole m : Ambient (m+1)) (dirEmbed m y.1.val) y.2 := by
  rintro ⟨θ,z⟩ ⟨θ',z'⟩ eq
  change place _ (dirEmbed m θ.val) z = place _ (dirEmbed m θ'.val) z' at eq
  obtain ⟨a,r⟩ := place_read θ z
  obtain ⟨a',r'⟩ := place_read θ' z'
  rw [eq] at a r
  have first : z.1 = z'.1 := a.symm.trans a'
  have z0 : 0 ≤ z.2.val := z.2.property
  have z0' : 0 ≤ z'.2.val := z'.2.property
  have vec : (1+z.2.val) • θ.val = (1+z'.2.val) • θ'.val := r.symm.trans r'
  have n : 1+z.2.val = 1+z'.2.val := by
    have h := congrArg norm vec
    rwa [norm_smul,norm_smul,mem_sphere_zero_iff_norm.mp θ.property,
      mem_sphere_zero_iff_norm.mp θ'.property,mul_one,mul_one,
      Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg (by linarith)] at h
  have second : z.2 = z'.2 := Subtype.ext (by linarith)
  have pos : (1+z.2.val) ≠ 0 := by linarith
  have dir : θ = θ' := by
    apply Subtype.ext
    rw [← n] at vec
    exact smul_right_injective _ pos vec
  exact Prod.ext dir (Prod.ext first second)

omit [NeZero m] in
/-- The placement is the restriction of a smooth map of the face
parameter and the two normal coordinates. -/
theorem contDiff_place :
    ContDiff ℝ ∞ fun w : Ambient m × ℝ × ℝ =>
      w.2.1 • (refPole m : Ambient (m+1)) + (1+w.2.2) • dirEmbed m w.1 :=
  ((contDiff_fst.comp contDiff_snd).smul contDiff_const).add
    ((contDiff_const.add (contDiff_snd.comp contDiff_snd)).smul
      ((dirEmbed m).contDiff.comp contDiff_fst))

end CalibratedFar
end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.far_middle_reading,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.far_end_reading,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.dirRead_dirEmbed,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.backChart_decomp,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.sheetVec_profile_direction,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.calibrated_far_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.calibrated_far_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.calibrated_far_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.calibrated_far_chart_smooth,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.place_injective,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedFar.contDiff_place] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
