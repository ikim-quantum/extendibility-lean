import ExtendibilityPaper.SectionNine.BridgeCalibratedBothReference
import ExtendibilityPaper.SectionNine.BridgeAttachmentOrdinarySmooth

/-! Calibrated two-sided seam coordinates of the reference attachment in
the interior of both cutting faces, for the corrected placement.

The fold of a half ball is a rational map of the whole ambient space. It
maps the flat face into the unit sphere, and it turns the reflection in
the flat face into the inversion in the unit sphere:

  `fold (mirror v) = ‖fold v‖⁻² • fold v`.

So the fold reads the two sheets of the near cut in one radial coordinate.
Let `n = backChart x` be the common label of a face point and let `t ≥ 0`
be the depth of a sheet point below the sphere of its own disk. For the
corrected placement `K.point`:

* middle sheet, the point `(1 - t) • nearChart x`:
  `fold (K.point ·) = (1 - t) • n`;
* end sheet, the point `(1 - t) • n`:
  `fold (K.point ·) = (1 - t)⁻¹ • n`.

At the far cut the same holds with the ambient map `unfoldMid` in place of
the fold and `backChart` as the label of the middle sheet. Both formulas
are stated in the original parameters of the two disks and do not involve
any chart of the quotient.

The radial factor is `1 - t` on the middle sheet and `(1 - t)⁻¹` on the end
sheet. In the affine seam level, `t` on one side and `-t` on the other, the
factor is `1 - t` and `(1 + t)⁻¹`, which have the same first derivative at
the face and different second derivatives. The calibrated level is `c = t`
on the middle sheet and `c = -t / (1 - t)` on the end sheet, for which the
factor is `1 - c` on both sides. `calSeam` is the point of the attachment
with calibrated seam coordinates `(c,x)`.

In the calibrated seam coordinates the ambient reading is the radial
collar `(c,x) ↦ (1 - c) • backChart x`, a smooth open chart of the ambient
space. The fold and `unfoldMid` are smooth with injective derivative at
the points of the faces off the rims, so each is an ambient chart there.
Hence at every interior point of either face the corrected placement, read
in calibrated seam coordinates, agrees near the point with an open partial
homeomorphism which is smooth with smooth inverse. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference

namespace CalibratedInterior

/-! ### The fold and the reflection -/

section General
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {p : X}

theorem foldDen_mirror (hp : ‖p‖ = 1) (v : X) :
    foldDen p (mirror p v) = foldDen p v - 8 * ⟪p,v⟫_ℝ * (1-‖v‖^2) := by
  unfold foldDen den
  rw [inner_mirror hp,norm_mirror hp]
  ring

/-- The fold turns the reflection in the flat face into the inversion in
the unit sphere. -/
theorem fold_mirror (hp : ‖p‖ = 1) {v : X} (hD : foldDen p v ≠ 0) (ne : fold p v ≠ 0) :
    fold p (mirror p v) = (‖fold p v‖^2)⁻¹ • fold p v := by
  have nsq := norm_fold_sq hp hD
  have dm := foldDen_mirror hp v
  have npos : ‖fold p v‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ne)
  have ratio : foldDen p (mirror p v) = ‖fold p v‖^2 * foldDen p v := by
    rw [nsq,dm]
    field_simp
  have hD' : foldDen p (mirror p v) ≠ 0 := by
    rw [ratio]
    exact mul_ne_zero npos hD
  have key : ∀ x y : X, perp p x = perp p y → ⟪p,x⟫_ℝ = ⟪p,y⟫_ℝ → x = y := by
    intro x y h1 h2
    rw [← perp_add (p:=p) x,← perp_add (p:=p) y,h1,h2]
  apply key
  · rw [perp_fold hp,ThreeDiskReference.CollarCalibration.perp_mirror hp,norm_mirror hp,
      ThreeDiskReference.CollarCalibration.perp_smul,perp_fold hp,smul_smul,ratio]
    congr 1
    field_simp
  · rw [inner_fold hp hD',inner_mirror hp,norm_mirror hp,real_inner_smul_right,
      inner_fold hp hD,ratio,neg_sq]
    field_simp

/-- A point of the near end whose mirror image has fold `W` has fold the
inversion of `W`. -/
theorem fold_eq_inversion (hp : ‖p‖ = 1) {u W : X} (hu : u ∈ end0 p)
    (h : fold p (mirror p u) = W) (ne : W ≠ 0) : fold p u = (‖W‖^2)⁻¹ • W := by
  have hm : mirror p u ∈ halfBall p := (mirror_bijOn hp).mapsTo hu
  have hD : foldDen p (mirror p u) ≠ 0 := (zero_lt_one.trans_le (one_le_foldDen hp hm)).ne'
  have key := fold_mirror hp hD (by rw [h]; exact ne)
  rwa [mirror_mirror hp,h] at key

/-- A map which is smooth with injective derivative at a point is an open
partial homeomorphism around it, smooth with smooth inverse at the point. -/
theorem exists_chart_of_regular [FiniteDimensional ℝ X] {f : X → X} {v : X}
    (sm : ContDiffAt ℝ ∞ f v) (reg : RegularAt f v) :
    ∃ e : OpenPartialHomeomorph X X, v ∈ e.source ∧ (∀ y, e y = f y) ∧ ContDiffAt ℝ ∞ e v ∧
      ContDiffAt ℝ ∞ e.symm (f v) := by
  let L := ((fderiv ℝ f v).toLinearMap.linearEquivOfInjective reg.injective_fderiv
    rfl).toContinuousLinearEquiv
  have der : HasFDerivAt f L.toContinuousLinearMap v := reg.differentiableAt.hasFDerivAt
  exact ⟨sm.toOpenPartialHomeomorph f der (by simp),
    sm.mem_toOpenPartialHomeomorph_source der (by simp),fun _ => rfl,sm,
    sm.to_localInverse der (by simp)⟩

end General

variable {m : ℕ}

/-! ### The two sheets in the original disk parameters -/

/-- The radial factor of a rescaled inversion. -/
theorem inversion_collar (n : Ambient (m+1)) (hn : ‖n‖ = 1) {t : ℝ} (ht : t < 1) :
    (‖(1-t) • n‖^2)⁻¹ • ((1-t) • n) = (1-t)⁻¹ • n := by
  have pos : 0 < 1-t := by linarith
  rw [norm_smul,Real.norm_of_nonneg pos.le,hn,mul_one,smul_smul]
  congr 1
  field_simp

/-- Near cut, middle sheet: the fold of the placed point is the radial
point of the common label at the factor `1 - t`. -/
theorem near_middle_formula (K : NearCorrection m) {q : ℝ × Ambient m} (hq : q ∈ K.nearSheet)
    (h0 : 0 ≤ q.1) :
    fold (refPole m : Ambient (m+1)) (K.point (Attachment.middle (refMiddle m) (refEnd m)
      (outerCollar (nearChart m) q))) = (1-q.1) • (backChart m q.2 : Ambient (m+1)) :=
  (K.fold_point_near hq h0).2

/-- Near cut, end sheet: the fold of the placed point is the radial point
of the common label at the factor `(1 - t)⁻¹`. -/
theorem near_end_formula (K : NearCorrection m) {q : ℝ × Ambient m} (h0 : 0 ≤ q.1)
    (h1 : q.1 < 1) :
    fold (refPole m : Ambient (m+1)) (K.point (Attachment.tip (refMiddle m) (refEnd m) false
      (outerCollar (backChart m) q))) = (1-q.1)⁻¹ • (backChart m q.2 : Ambient (m+1)) := by
  have hw := outerCollar_mem_closedBall (backChart m) h0 h1.le
  obtain ⟨hend,fd⟩ := K.unfold_point_tip_near hw
  have nW : ‖outerCollar (backChart m) q‖ = 1-q.1 := norm_outerCollar (backChart m) h1.le
  have ne : outerCollar (backChart m) q ≠ 0 := by
    intro z
    rw [z,norm_zero] at nW
    linarith
  rw [fold_eq_inversion norm_refPole hend fd ne]
  exact inversion_collar _ (norm_backChart q.2) h1

/-- Far cut, middle sheet: `unfoldMid` of the placed point is the radial
point of the common label at the factor `1 - t`. -/
theorem far_middle_formula (K : NearCorrection m) {q : ℝ × Ambient m} (hq : q ∈ K.farSheet)
    (h0 : 0 ≤ q.1) (h1 : q.1 ≤ 1) :
    unfoldMid (refPole m : Ambient (m+1)) (K.point (Attachment.middle (refMiddle m) (refEnd m)
      (outerCollar (backChart m) q))) = (1-q.1) • (backChart m q.2 : Ambient (m+1)) := by
  rw [K.point_far hq h0 h1]
  exact (packMid_invOn norm_refPole).2 (outerCollar_mem_closedBall _ h0 h1)

/-- Far cut, end sheet: `unfoldMid` of the placed point is the radial
point of the common label at the factor `(1 - t)⁻¹`. -/
theorem far_end_formula (K : NearCorrection m) {q : ℝ × Ambient m} (h0 : 0 ≤ q.1)
    (h1 : q.1 < 1) :
    unfoldMid (refPole m : Ambient (m+1)) (K.point (Attachment.tip (refMiddle m) (refEnd m) true
      (outerCollar (backChart m) q))) = (1-q.1)⁻¹ • (backChart m q.2 : Ambient (m+1)) := by
  have hp := norm_refPole (m:=m)
  have hw := outerCollar_mem_closedBall (backChart m) h0 h1.le
  have nW : ‖outerCollar (backChart m) q‖ = 1-q.1 := norm_outerCollar (backChart m) h1.le
  have ne : outerCollar (backChart m) q ≠ 0 := by
    intro z
    rw [z,norm_zero] at nW
    linarith
  have hv := (packEnd1_bijOn hp).mapsTo hw
  have unf : fold (refPole m : Ambient (m+1)) (mirror (refPole m : Ambient (m+1))
      (sigma (refPole m : Ambient (m+1)) (fold (refPole m : Ambient (m+1))
        (packEnd1 (refPole m : Ambient (m+1)) (outerCollar (backChart m) q))))) =
      outerCollar (backChart m) q := (packEnd1_invOn hp).2 hw
  have h₀ : sigma (refPole m : Ambient (m+1)) (fold (refPole m : Ambient (m+1))
      (packEnd1 (refPole m : Ambient (m+1)) (outerCollar (backChart m) q))) ∈
      end0 (refPole m : Ambient (m+1)) := (sigma_fold_bijOn_end1 hp).mapsTo hv
  rw [K.point_tip true hw]
  change fold (refPole m : Ambient (m+1)) (sigma (refPole m : Ambient (m+1))
    (fold (refPole m : Ambient (m+1))
      (packEnd1 (refPole m : Ambient (m+1)) (outerCollar (backChart m) q)))) = _
  rw [fold_eq_inversion hp h₀ unf ne]
  exact inversion_collar _ (norm_backChart q.2) h1

/-! ### Calibrated seam coordinates -/

/-- The point of the reference attachment with calibrated seam coordinates
`(c,x)` at the face `i`: the middle sheet at depth `c` for `0 ≤ c`, and the
end sheet at depth `c / (c - 1)` for `c < 0`. -/
def calSeam (m : ℕ) (i : Bool) (c : ℝ × Ambient m) : Attachment (refMiddle m) (refEnd m) :=
  if 0 ≤ c.1 then
    Attachment.middle (refMiddle m) (refEnd m) (outerCollar (refMiddleChart m i) c)
  else Attachment.tip (refMiddle m) (refEnd m) i (outerCollar (backChart m) (c.1/(c.1-1),c.2))

/-- The middle sheet at depth `t` has the calibrated level `t`. -/
theorem calSeam_middle (i : Bool) {t : ℝ} (ht : 0 ≤ t) (x : Ambient m) :
    calSeam m i (t,x) =
      Attachment.middle (refMiddle m) (refEnd m) (outerCollar (refMiddleChart m i) (t,x)) := by
  simp only [calSeam,ht,↓reduceIte]

/-- The end sheet at depth `t` has the calibrated level `-t / (1 - t)`. -/
theorem calSeam_end (i : Bool) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (x : Ambient m) :
    calSeam m i (-t/(1-t),x) =
      Attachment.tip (refMiddle m) (refEnd m) i (outerCollar (backChart m) (t,x)) := by
  have d : 0 < 1-t := by linarith
  have neg : ¬ 0 ≤ -t/(1-t) := not_le.mpr (div_neg_of_neg_of_pos (by linarith) d)
  have level : -t/(1-t)/(-t/(1-t)-1) = t := by
    field_simp
    ring
  simp only [calSeam,neg,↓reduceIte,level]

/-- The ambient reading in calibrated seam coordinates, from the readings
of the two sheets. -/
theorem seam_reading (K : NearCorrection m) (i : Bool)
    {A : Ambient (m+1) → Ambient (m+1)} {Sh : Set (ℝ × Ambient m)}
    (midId : ∀ q ∈ Sh, 0 ≤ q.1 → q.1 < 1 →
      A (K.point (Attachment.middle (refMiddle m) (refEnd m)
        (outerCollar (refMiddleChart m i) q))) = outerCollar (backChart m) q)
    (endId : ∀ q : ℝ × Ambient m, 0 ≤ q.1 → q.1 < 1 →
      A (K.point (Attachment.tip (refMiddle m) (refEnd m) i (outerCollar (backChart m) q))) =
        (1-q.1)⁻¹ • (backChart m q.2 : Ambient (m+1)))
    {c : ℝ × Ambient m} (hc : c ∈ Sh) (habs : |c.1| < 1) :
    A (K.point (calSeam m i c)) = outerCollar (backChart m) c := by
  obtain ⟨lo,hi⟩ := abs_lt.mp habs
  by_cases s : 0 ≤ c.1
  · have e1 : calSeam m i c = Attachment.middle (refMiddle m) (refEnd m)
        (outerCollar (refMiddleChart m i) c) := by simp only [calSeam,s,↓reduceIte]
    rw [e1]
    exact midId c hc s hi
  · have neg : c.1 < 0 := not_le.mp s
    have e1 : calSeam m i c = Attachment.tip (refMiddle m) (refEnd m) i
        (outerCollar (backChart m) (c.1/(c.1-1),c.2)) := by simp only [calSeam,s,↓reduceIte]
    have d : c.1-1 < 0 := by linarith
    have t0 : 0 ≤ c.1/(c.1-1) := div_nonneg_of_nonpos neg.le d.le
    have t1 : c.1/(c.1-1) < 1 := by
      rw [div_lt_one_of_neg d]
      linarith
    have factor : (1 - c.1/(c.1-1))⁻¹ = 1-c.1 := by
      have ne : c.1-1 ≠ 0 := d.ne
      field_simp
      ring
    rw [e1,endId _ t0 t1]
    change (1 - c.1/(c.1-1))⁻¹ • (backChart m c.2 : Ambient (m+1)) = _
    rw [factor]
    rfl

/-- Calibrated seam coordinates at an interior point of a face, from the
readings of the two sheets and an ambient chart at the placed point. -/
theorem seam_coordinates (K : NearCorrection m) (i : Bool)
    {A : Ambient (m+1) → Ambient (m+1)} {Sh : Set (ℝ × Ambient m)} {U : Set (Ambient m)}
    (openSh : IsOpen Sh) (cF : OpenFaceChartOn (refMiddleChart m i) U)
    (midId : ∀ q ∈ Sh, 0 ≤ q.1 → q.1 < 1 →
      A (K.point (Attachment.middle (refMiddle m) (refEnd m)
        (outerCollar (refMiddleChart m i) q))) = outerCollar (backChart m) q)
    (endId : ∀ q : ℝ × Ambient m, 0 ≤ q.1 → q.1 < 1 →
      A (K.point (Attachment.tip (refMiddle m) (refEnd m) i (outerCollar (backChart m) q))) =
        (1-q.1)⁻¹ • (backChart m q.2 : Ambient (m+1)))
    {x₀ : Ambient m} (hx : ‖x₀‖ < 1) (h0 : ((0,x₀) : ℝ × Ambient m) ∈ Sh)
    (chartA : ∃ e : OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1)),
      K.point (Attachment.middle (refMiddle m) (refEnd m) (refMiddleChart m i x₀).val) ∈
        e.source ∧ (∀ y, e y = A y) ∧
      ContDiffAt ℝ ∞ e
        (K.point (Attachment.middle (refMiddle m) (refEnd m) (refMiddleChart m i x₀).val)) ∧
      ContDiffAt ℝ ∞ e.symm (A
        (K.point (Attachment.middle (refMiddle m) (refEnd m) (refMiddleChart m i x₀).val)))) :
    ∃ g : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)),
      ((0,x₀) : ℝ × Ambient m) ∈ g.source ∧ ContDiffAt ℝ ∞ g (0,x₀) ∧
      ContDiffAt ℝ ∞ g.symm (g (0,x₀)) ∧
      (fun c => K.point (calSeam m i c)) =ᶠ[𝓝 ((0,x₀) : ℝ × Ambient m)] g ∧
      ∀ᶠ c in 𝓝 ((0,x₀) : ℝ × Ambient m),
        A (K.point (calSeam m i c)) = outerCollar (backChart m) c := by
  obtain ⟨e,src,eq,sm,smInv⟩ := chartA
  obtain ⟨b,bsrc,bapp,bsm,bsmInv⟩ := (backChart_openFaceChart (m:=m)).exists_outerCollar_chart
  have c₀b : ((0,x₀) : ℝ × Ambient m) ∈ b.source := by
    rw [bsrc]
    exact ⟨by simp,mem_univ _⟩
  have z0 : outerCollar (refMiddleChart m i) (0,x₀) = (refMiddleChart m i x₀).val :=
    outerCollar_zero _ _
  have Av₀ : A (K.point (Attachment.middle (refMiddle m) (refEnd m)
      (refMiddleChart m i x₀).val)) = b (0,x₀) := by
    have h := midId (0,x₀) h0 le_rfl (by norm_num)
    rw [z0] at h
    rw [bapp]
    exact h
  -- continuity of the seam point
  have contSeam : ContinuousAt (calSeam m i) (0,x₀) := by
    let s : Set (ℝ × Ambient m) := {c | |c.1| < 1/2 ∧ c.2 ∈ U ∩ ball (0:Ambient m) 1}
    have openS : IsOpen s := (isOpen_lt continuous_fst.abs continuous_const).inter
      ((cF.isOpen.inter isOpen_ball).preimage continuous_snd)
    have mem : ((0,x₀) : ℝ × Ambient m) ∈ s :=
      ⟨by change |(0:ℝ)| < 1/2; rw [abs_zero]; norm_num,
        cF.disk (mem_closedBall_zero_iff.mpr hx.le),mem_ball_zero_iff.mpr hx⟩
    have contOn : ContinuousOn (calSeam m i) s := by
      change ContinuousOn (fun c : ℝ × Ambient m => if 0 ≤ c.1 then
        Attachment.middle (refMiddle m) (refEnd m) (outerCollar (refMiddleChart m i) c)
        else Attachment.tip (refMiddle m) (refEnd m) i
          (outerCollar (backChart m) (c.1/(c.1-1),c.2))) s
      apply ContinuousOn.if
      · rintro ⟨t,x⟩ ⟨hc,fr⟩
        have z : (0:ℝ) = t := frontier_le_subset_eq continuous_const continuous_fst fr
        subst z
        have hx1 : x ∈ closedBall (0:Ambient m) 1 := ball_subset_closedBall hc.2.2
        have glue := Attachment.middle_face (refMiddle m) (refEnd m) i ⟨x,hx1⟩
        change Attachment.middle (refMiddle m) (refEnd m)
            (outerCollar (refMiddleChart m i) (0,x)) =
          Attachment.tip (refMiddle m) (refEnd m) i (outerCollar (backChart m) (0/(0-1),x))
        rw [outerCollar_zero,zero_div,outerCollar_zero]
        exact glue
      · rw [(isClosed_le continuous_const continuous_fst).closure_eq]
        have co : ContinuousOn (outerCollar (refMiddleChart m i))
            (s ∩ {c : ℝ × Ambient m | 0 ≤ c.1}) :=
          (Ordinary.contDiffOn_outerCollar cF).continuousOn.mono (fun c hc => hc.1.2.1)
        exact (LocalRim.continuousOn_middle (refMiddle m) (refEnd m)).comp co
          (fun c hc => outerCollar_mem_closedBall _ hc.2 (by linarith [(abs_lt.mp hc.1.1).2]))
      · have sub : s ∩ closure {c : ℝ × Ambient m | ¬ 0 ≤ c.1} ⊆
            s ∩ {c : ℝ × Ambient m | c.1 ≤ 0} :=
          inter_subset_inter_right _ (closure_minimal (fun c h => (not_le.mp h).le)
            (isClosed_le continuous_fst continuous_const))
        have inner : ContinuousOn (fun c : ℝ × Ambient m => ((c.1/(c.1-1),c.2) : ℝ × Ambient m))
            (s ∩ {c : ℝ × Ambient m | c.1 ≤ 0}) :=
          (continuous_fst.continuousOn.div (continuous_fst.sub continuous_const).continuousOn
            (fun c hc => by
              have le : c.1 ≤ 0 := hc.2
              have lt : c.1-1 < 0 := by linarith
              exact lt.ne)).prodMk continuous_snd.continuousOn
        have co : ContinuousOn (fun c : ℝ × Ambient m =>
            outerCollar (backChart m) (c.1/(c.1-1),c.2)) (s ∩ {c : ℝ × Ambient m | c.1 ≤ 0}) :=
          continuous_outerCollar_backChart.comp_continuousOn inner
        refine ((LocalRim.continuousOn_tip (refMiddle m) (refEnd m) i).comp co
          (fun c hc => ?_)).mono sub
        have le : c.1 ≤ 0 := hc.2
        have d : c.1-1 < 0 := by linarith
        exact outerCollar_mem_closedBall _ (div_nonneg_of_nonpos le d.le)
          ((div_le_one_of_neg d).mpr (by linarith))
    exact contOn.continuousAt (openS.mem_nhds mem)
  have contP : ContinuousAt (fun c => K.point (calSeam m i c)) (0,x₀) :=
    ContinuousAt.comp (g:=fun q => K.point q) (f:=calSeam m i)
      (continuous_subtype_val.comp K.ballHomeomorph.continuous).continuousAt contSeam
  have P₀ : K.point (calSeam m i (0,x₀)) =
      K.point (Attachment.middle (refMiddle m) (refEnd m) (refMiddleChart m i x₀).val) := by
    rw [calSeam_middle i le_rfl,z0]
  have evSrc : ∀ᶠ c in 𝓝 ((0,x₀) : ℝ × Ambient m), K.point (calSeam m i c) ∈ e.source :=
    contP.preimage_mem_nhds (e.open_source.mem_nhds (by rw [P₀]; exact src))
  have evSh : ∀ᶠ c in 𝓝 ((0,x₀) : ℝ × Ambient m), c ∈ Sh ∧ |c.1| < 1 :=
    (openSh.inter (isOpen_lt continuous_fst.abs continuous_const)).mem_nhds
      ⟨h0,by change |(0:ℝ)| < 1; rw [abs_zero]; norm_num⟩
  have back : e.symm (b (0,x₀)) =
      K.point (Attachment.middle (refMiddle m) (refEnd m) (refMiddleChart m i x₀).val) := by
    rw [← Av₀,← eq]
    exact e.left_inv src
  refine ⟨b.trans e.symm,⟨c₀b,?_⟩,?_,?_,?_,?_⟩
  · change b (0,x₀) ∈ e.target
    rw [← Av₀,← eq]
    exact e.map_source src
  · exact ContDiffAt.comp (g:=e.symm) (f:=b) (0,x₀) (by rw [← Av₀]; exact smInv)
      (bsm.contDiffAt (b.open_source.mem_nhds c₀b))
  · change ContDiffAt ℝ ∞ (b.symm ∘ e) (e.symm (b (0,x₀)))
    rw [back]
    refine ContDiffAt.comp (g:=b.symm) (f:=e) _ (bsmInv.contDiffAt (b.open_target.mem_nhds ?_)) sm
    rw [eq,Av₀]
    exact b.map_source c₀b
  · filter_upwards [evSrc,evSh] with c hsrc hsh
    have f := seam_reading K i midId endId hsh.1 hsh.2
    change K.point (calSeam m i c) = e.symm (b c)
    rw [bapp,← f,← eq]
    exact (e.left_inv hsrc).symm
  · filter_upwards [evSh] with c hsh
    exact seam_reading K i midId endId hsh.1 hsh.2

/-! ### Both faces -/

/-- The label of an interior face parameter is not on the rim. -/
theorem backChart_not_mem_rim {x : Ambient m} (hx : ‖x‖ < 1) :
    (backChart m x : Ambient (m+1)) ∉ rim (refPole m : Ambient (m+1)) := by
  intro h
  have z := h.2
  rw [CalibratedFar.inner_backChart,div_eq_zero_iff] at z
  rcases z with z|z
  · nlinarith [norm_nonneg x]
  · nlinarith [norm_nonneg x]

/-- The label of a face parameter of the closed unit disk is not above
the axis. -/
theorem inner_backChart_nonpos {x : Ambient m} (hx : ‖x‖ ≤ 1) :
    ⟪(refPole m : Ambient (m+1)),(backChart m x : Ambient (m+1))⟫_ℝ ≤ 0 := by
  rw [CalibratedFar.inner_backChart]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) (by positivity)

/-- Calibrated seam coordinates at an interior point of the near face. The
corrected placement, read in calibrated seam coordinates, agrees near
`(0,x₀)` with an open partial homeomorphism which is smooth with smooth
inverse, and its fold is the radial collar of the common label. -/
theorem near_seam_coordinates (K : NearCorrection m) {x₀ : Ambient m} (hx : ‖x₀‖ < 1) :
    ∃ g : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)),
      ((0,x₀) : ℝ × Ambient m) ∈ g.source ∧ ContDiffAt ℝ ∞ g (0,x₀) ∧
      ContDiffAt ℝ ∞ g.symm (g (0,x₀)) ∧
      (fun c => K.point (calSeam m false c)) =ᶠ[𝓝 ((0,x₀) : ℝ × Ambient m)] g ∧
      ∀ᶠ c in 𝓝 ((0,x₀) : ℝ × Ambient m),
        fold (refPole m : Ambient (m+1)) (K.point (calSeam m false c)) =
          outerCollar (backChart m) c := by
  have hp := norm_refPole (m:=m)
  have mem0 : ((0,x₀) : ℝ × Ambient m) ∈ K.nearSheet :=
    K.face_subset_nearSheet ⟨rfl,mem_closedBall_zero_iff.mpr hx.le⟩
  refine seam_coordinates K false (A:=fold (refPole m : Ambient (m+1))) K.isOpen_nearSheet
    (show OpenFaceChartOn (refMiddleChart m false) (nearDomain m) from nearChart_openFaceChart)
    (fun q hq h0 _ => near_middle_formula K hq h0) (fun q h0 h1 => near_end_formula K h0 h1)
    hx mem0 ?_
  obtain ⟨hmid,fd⟩ := K.fold_point_near mem0 le_rfl
  simp only [outerCollar_zero] at hmid fd
  have notRim : K.point (Attachment.middle (refMiddle m) (refEnd m) (nearChart m x₀).val) ∉
      rim (refPole m : Ambient (m+1)) := by
    intro h
    have onRim := (fold_mem_rim_iff hp hmid.1).mpr h
    rw [fd] at onRim
    exact backChart_not_mem_rim hx onRim
  exact exists_chart_of_regular (contDiffAt_fold_of_mem hp hmid.1)
    (fold_regularAt hp hmid.1 notRim)

/-- Calibrated seam coordinates at an interior point of the far face. The
corrected placement, read in calibrated seam coordinates, agrees near
`(0,x₀)` with an open partial homeomorphism which is smooth with smooth
inverse, and its image under `unfoldMid` is the radial collar of the common
label. -/
theorem far_seam_coordinates (K : NearCorrection m) {x₀ : Ambient m} (hx : ‖x₀‖ < 1) :
    ∃ g : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)),
      ((0,x₀) : ℝ × Ambient m) ∈ g.source ∧ ContDiffAt ℝ ∞ g (0,x₀) ∧
      ContDiffAt ℝ ∞ g.symm (g (0,x₀)) ∧
      (fun c => K.point (calSeam m true c)) =ᶠ[𝓝 ((0,x₀) : ℝ × Ambient m)] g ∧
      ∀ᶠ c in 𝓝 ((0,x₀) : ℝ × Ambient m),
        unfoldMid (refPole m : Ambient (m+1)) (K.point (calSeam m true c)) =
          outerCollar (backChart m) c := by
  have hp := norm_refPole (m:=m)
  have mem0 : ((0,x₀) : ℝ × Ambient m) ∈ K.farSheet :=
    K.face_subset_farSheet ⟨rfl,mem_closedBall_zero_iff.mpr hx.le⟩
  refine seam_coordinates K true (A:=unfoldMid (refPole m : Ambient (m+1))) K.isOpen_farSheet
    (show OpenFaceChartOn (refMiddleChart m true) univ from backChart_openFaceChart)
    (fun q hq h0 h1 => far_middle_formula K hq h0 h1.le)
    (fun q h0 h1 => far_end_formula K h0 h1) hx mem0 ?_
  have pf := K.point_far mem0 le_rfl zero_le_one
  simp only [outerCollar_zero] at pf
  have hW : (backChart m x₀ : Ambient (m+1)) ∈ closedBall (0:Ambient (m+1)) 1 :=
    mem_closedBall_zero_iff.mpr (norm_backChart x₀).le
  have hv := (packMid_bijOn hp).mapsTo hW
  have unf : unfoldMid (refPole m : Ambient (m+1))
      (packMid (refPole m : Ambient (m+1)) (backChart m x₀ : Ambient (m+1))) =
      (backChart m x₀ : Ambient (m+1)) := (packMid_invOn hp).2 hW
  have notRim1 : packMid (refPole m : Ambient (m+1)) (backChart m x₀ : Ambient (m+1)) ∉
      rim1 (refPole m : Ambient (m+1)) := by
    intro h
    have h₁ : sigma (refPole m : Ambient (m+1)) (fold (refPole m : Ambient (m+1))
        (packMid (refPole m : Ambient (m+1)) (backChart m x₀ : Ambient (m+1)))) ∈
        halfBall (refPole m : Ambient (m+1)) := (sigma_fold_bijOn_mid hp).mapsTo hv
    have onRim := (fold_mem_rim_iff hp h₁).mpr h.2
    change unfoldMid (refPole m : Ambient (m+1))
      (packMid (refPole m : Ambient (m+1)) (backChart m x₀ : Ambient (m+1))) ∈
        rim (refPole m : Ambient (m+1)) at onRim
    rw [unf] at onRim
    exact backChart_not_mem_rim hx onRim
  have notRim : packMid (refPole m : Ambient (m+1)) (backChart m x₀ : Ambient (m+1)) ∉
      rim (refPole m : Ambient (m+1)) := by
    intro h
    have img : unfoldMid (refPole m : Ambient (m+1))
        (packMid (refPole m : Ambient (m+1)) (backChart m x₀ : Ambient (m+1))) ∈
        unfoldMid (refPole m : Ambient (m+1)) '' face0 (refPole m : Ambient (m+1)) :=
      mem_image_of_mem _ ⟨h.1.le,h.2⟩
    rw [unfoldMid_image_face0 hp,transition_image hp,unf] at img
    linarith [img.2,inner_backChart_nonpos (m:=m) hx.le]
  change ∃ e : OpenPartialHomeomorph (Ambient (m+1)) (Ambient (m+1)),
    K.point (Attachment.middle (refMiddle m) (refEnd m) (backChart m x₀).val) ∈ e.source ∧
      (∀ y, e y = unfoldMid (refPole m : Ambient (m+1)) y) ∧
      ContDiffAt ℝ ∞ e
        (K.point (Attachment.middle (refMiddle m) (refEnd m) (backChart m x₀).val)) ∧
      ContDiffAt ℝ ∞ e.symm (unfoldMid (refPole m : Ambient (m+1))
        (K.point (Attachment.middle (refMiddle m) (refEnd m) (backChart m x₀).val)))
  rw [pf]
  exact exists_chart_of_regular (contDiffAt_unfoldMid hp hv)
    (unfoldMid_regularAt hp hv notRim notRim1)

/-- The ambient coordinate which reads both sheets of the face `i`: the
fold at the near face and `unfoldMid` at the far face. -/
def seamAmbient (m : ℕ) (i : Bool) : Ambient (m+1) → Ambient (m+1) :=
  bif i then unfoldMid (refPole m : Ambient (m+1)) else fold (refPole m : Ambient (m+1))

/-- Calibrated two-sided seam coordinates in the interior of both faces,
for one corrected placement. At every face `i` and every face parameter
`x₀` of norm less than one, the placement read in calibrated seam
coordinates agrees near `(0,x₀)` with an open partial homeomorphism which is
smooth with smooth inverse, and the ambient coordinate of the face reads it
as the radial collar `(c,x) ↦ (1 - c) • backChart x`. -/
theorem exists_calibrated_seam_coordinates (K : NearCorrection m) (i : Bool) {x₀ : Ambient m}
    (hx : ‖x₀‖ < 1) :
    ∃ g : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)),
      ((0,x₀) : ℝ × Ambient m) ∈ g.source ∧ ContDiffAt ℝ ∞ g (0,x₀) ∧
      ContDiffAt ℝ ∞ g.symm (g (0,x₀)) ∧
      (fun c => K.point (calSeam m i c)) =ᶠ[𝓝 ((0,x₀) : ℝ × Ambient m)] g ∧
      ∀ᶠ c in 𝓝 ((0,x₀) : ℝ × Ambient m),
        seamAmbient m i (K.point (calSeam m i c)) = (1-c.1) • (backChart m c.2 : Ambient (m+1)) := by
  cases i
  · exact near_seam_coordinates K hx
  · exact far_seam_coordinates K hx

/-- The readings of the two sheets of the face `i` in the original
parameters of the two disks, for the corrected placement: the radial factor
is `1 - t` on the middle sheet, on the sheet neighborhood of the face, and
`(1 - t)⁻¹` on the end sheet. -/
theorem seam_formulas (K : NearCorrection m) (i : Bool) :
    (∀ q ∈ (bif i then K.farSheet else K.nearSheet), 0 ≤ q.1 → q.1 < 1 →
      seamAmbient m i (K.point (Attachment.middle (refMiddle m) (refEnd m)
        (outerCollar (refMiddleChart m i) q))) = (1-q.1) • (backChart m q.2 : Ambient (m+1))) ∧
    ∀ q : ℝ × Ambient m, 0 ≤ q.1 → q.1 < 1 →
      seamAmbient m i (K.point (Attachment.tip (refMiddle m) (refEnd m) i
        (outerCollar (backChart m) q))) = (1-q.1)⁻¹ • (backChart m q.2 : Ambient (m+1)) := by
  cases i
  · exact ⟨fun q hq h0 _ => near_middle_formula K hq h0,fun q h0 h1 => near_end_formula K h0 h1⟩
  · exact ⟨fun q hq h0 h1 => far_middle_formula K hq h0 h1.le,
      fun q h0 h1 => far_end_formula K h0 h1⟩

end CalibratedInterior
end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedInterior.fold_mirror,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedInterior.fold_eq_inversion,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedInterior.near_end_formula,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedInterior.far_end_formula,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedInterior.calSeam_end,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedInterior.seam_coordinates,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedInterior.near_seam_coordinates,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedInterior.far_seam_coordinates,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedInterior.exists_calibrated_seam_coordinates,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CalibratedInterior.seam_formulas] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
