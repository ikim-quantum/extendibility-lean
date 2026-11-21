import ExtendibilityPaper.SectionNine.BridgeReferenceCollarCalibrationRim
import ExtendibilityPaper.SectionNine.BridgeThreeDiskReferencePieces
import ExtendibilityPaper.SectionNine.BridgeCapHemisphereChart

/-! The calibrated chart on the reference: it is the smooth meridian
coordinate of the uncut ball.

A radial point `(1 - t) • n` of a ball, with `n` on the unit sphere at the
axial height `(r² - 1) / (r² + 1)`, has the profile
`sheetProfile (r - 1, t)`. The stereographic chart of factor two at the
pole `-a`, the face chart of `reference_cap_frame`, has exactly this axial
height at the label `x` with `r = ‖x‖`. So a sheet point `sheetVec e θ p`
over that chart has the profile `sheetProfile p`, and the closed back
hemisphere is the closed unit disk of labels.

For a point `v` of the half ball whose fold has the profile
`sheetProfile p`, the slit chart of the calibrated coordinates
`calibHalf p` is the meridian coordinate of `v` on the first sheet and its
mirror image on the second. The slit coordinates of
`reference_halfBall_chart` are the calibrated ones.

The pieces of the reference are unfolded by `unfoldEnd0 = fold ∘ mirror`,
`unfoldMid = fold ∘ sigma ∘ fold` and `unfoldEnd1 = fold ∘ mirror ∘ sigma ∘
fold`. Three of the four sheets at the two faces are a single fold of a
half ball and are covered:

* at the face `face0`, the end `end0`, with the coordinate of the point;
* at the face `face1`, the middle piece and the end `end1`, both with the
  coordinate of the smooth image `sigma (fold v)` of the point.

The fourth sheet, the middle piece at `face0`, is a single fold only in
the ball `fold v`, where `reference_mid_face0` applies. The middle disk of
the pieces is `unfoldMid v = fold (sigma (fold v))`, in which `face0` is
the cap `8/17 ≤ ⟪a, w⟫` and not a hemisphere. Its radial normal coordinates
there are not those of the ball `fold v`, and no statement is made about
them. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff InnerProductSpace Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half Glue meridian)
open ExtendibilityPaper.SectionNine.BridgeSlitRim.CollarCalibration
open ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim (calibHalf sheetVec)

namespace CollarCalibration
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a : V}

/-! ### The profile of a radial point -/

theorem perp_smul (a : V) (c : ℝ) (n : V) : perp a (c • n) = c • perp a n := by
  unfold perp
  rw [real_inner_smul_right,smul_sub,smul_smul]

/-- A radial point over a point of the unit sphere at the axial height of
the stereographic label radius `r` has the profile of the sheet. -/
theorem profile_radial (ha : ‖a‖ = 1) {n : V} (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (axial : ⟪a,n⟫_ℝ = (r^2-1)/(r^2+1)) {t : ℝ} (ht : t ≤ 1) :
    profile a ((1-t) • n) = sheetProfile (r-1,t) := by
  have d : r^2+1 ≠ 0 := by positivity
  have pn : ‖perp a n‖ = 2*r/(r^2+1) := by
    have sq := norm_perp_sq ha n
    rw [hn,axial] at sq
    have target : (2*r/(r^2+1))^2 = 1^2 - ((r^2-1)/(r^2+1))^2 := by
      field_simp
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (by linarith) (by positivity))).mp
      (sq.trans target.symm)
  have back : 1+(r-1) = r := by ring
  apply Complex.ext
  · change ⟪a,(1-t) • n⟫_ℝ = (1-t)*(((1+(r-1))^2-1)/((1+(r-1))^2+1))
    rw [real_inner_smul_right,axial,back]
  · change ‖perp a ((1-t) • n)‖ = (1-t)*(2*(1+(r-1))/((1+(r-1))^2+1))
    rw [perp_smul,norm_smul,Real.norm_of_nonneg (by linarith),pn,back]

/-! ### The calibrated slit chart of a folded half ball -/

/-- The slit chart of the calibrated coordinates on a folded half ball. If
the fold of `v` has the profile of the sheet point `p`, the calibrated
slit chart is the meridian coordinate of `v` on the first sheet, and its
mirror image on the second sheet. -/
theorem reference_sheet (ha : ‖a‖ = 1) {v : V} (hv : v ∈ halfBall a) {p : Half}
    (hp : profile a (fold a v) = sheetProfile (p.1,p.2.val)) :
    ((BridgeSlitRim.chart (Quot.mk Glue (.inl (calibHalf p)))).1,
        (BridgeSlitRim.chart (Quot.mk Glue (.inl (calibHalf p)))).2.val) =
      meridian (profile a v) ∧
    ((BridgeSlitRim.chart (Quot.mk Glue (.inr (calibHalf p)))).1,
        (BridgeSlitRim.chart (Quot.mk Glue (.inr (calibHalf p)))).2.val) =
      (-(meridian (profile a v)).1,(meridian (profile a v)).2) := by
  obtain ⟨p',h1,h2,inl,inr⟩ := BridgeSlitRim.reference_halfBall_chart ha hv
  have e : calibHalf p = p' := by
    apply Prod.ext
    · change (meridian (sheetProfile (p.1,p.2.val))).1 = p'.1
      rw [← hp,h1]
      rfl
    · apply Subtype.ext
      change max (meridian (sheetProfile (p.1,p.2.val))).2 0 = p'.2.val
      have second : (meridian (profile a (fold a v))).2 = p'.2.val := h2.symm
      rw [← hp,second,max_eq_left p'.2.property]
  rw [e]
  exact ⟨inl,inr⟩

/-! ### The sheets of the reference pieces -/

theorem perp_mirror (ha : ‖a‖ = 1) (v : V) : perp a (mirror a v) = perp a v := by
  unfold perp
  rw [inner_mirror ha]
  unfold mirror
  rw [neg_smul,sub_neg_eq_add,two_mul,add_smul]
  abel

theorem profile_mirror (ha : ‖a‖ = 1) (v : V) :
    profile a (mirror a v) = ⟨-⟪a,v⟫_ℝ,‖perp a v‖⟩ :=
  Complex.ext (inner_mirror ha v) (by
    change ‖perp a (mirror a v)‖ = ‖perp a v‖
    rw [perp_mirror ha])

theorem meridian_reflect (u ρ : ℝ) :
    meridian ⟨-u,ρ⟩ = (-(meridian ⟨u,ρ⟩).1,(meridian ⟨u,ρ⟩).2) := by
  apply Prod.ext
  · rw [meridian_fst,meridian_fst,normSq_add_I,normSq_add_I]
    simp only [neg_sq]
    ring
  · rw [meridian_snd,meridian_snd,normSq_add_I,normSq_add_I]
    simp only [neg_sq]

/-- The face `face0`, middle side, in the ball `fold v`: the calibrated
chart of the first sheet is the meridian coordinate of the point. -/
theorem reference_mid_face0 (ha : ‖a‖ = 1) {v : V} (hv : v ∈ halfBall a) {p : Half}
    (hp : profile a (fold a v) = sheetProfile (p.1,p.2.val)) :
    ((BridgeSlitRim.chart (Quot.mk Glue (.inl (calibHalf p)))).1,
        (BridgeSlitRim.chart (Quot.mk Glue (.inl (calibHalf p)))).2.val) =
      meridian (profile a v) :=
  (reference_sheet ha hv hp).1

/-- The face `face0`, end side: in the unfolded end `unfoldEnd0` the
calibrated chart of the second sheet is the meridian coordinate of the
point. It is the same coordinate as on the middle side. -/
theorem reference_end0 (ha : ‖a‖ = 1) {v : V} (hv : v ∈ end0 a) {p : Half}
    (hp : profile a (unfoldEnd0 a v) = sheetProfile (p.1,p.2.val)) :
    ((BridgeSlitRim.chart (Quot.mk Glue (.inr (calibHalf p)))).1,
        (BridgeSlitRim.chart (Quot.mk Glue (.inr (calibHalf p)))).2.val) =
      meridian (profile a v) := by
  have hm : mirror a v ∈ halfBall a := (mirror_bijOn ha).mapsTo hv
  have r := (reference_sheet ha hm hp).2
  rw [profile_mirror ha,meridian_reflect] at r
  rw [r]
  exact Prod.ext (neg_neg _) rfl

/-- The face `face1`, middle side: in the unfolded middle piece the
calibrated chart of the first sheet is the meridian coordinate of the
smooth image `sigma (fold v)` of the point. -/
theorem reference_mid_face1 (ha : ‖a‖ = 1) {v : V} (hv : v ∈ mid a) {p : Half}
    (hp : profile a (unfoldMid a v) = sheetProfile (p.1,p.2.val)) :
    ((BridgeSlitRim.chart (Quot.mk Glue (.inl (calibHalf p)))).1,
        (BridgeSlitRim.chart (Quot.mk Glue (.inl (calibHalf p)))).2.val) =
      meridian (profile a (sigma a (fold a v))) :=
  (reference_sheet ha ((sigma_fold_bijOn_mid ha).mapsTo hv) hp).1

/-- The face `face1`, end side: in the unfolded end `unfoldEnd1` the
calibrated chart of the second sheet is the meridian coordinate of the
same smooth image `sigma (fold v)` of the point. -/
theorem reference_end1 (ha : ‖a‖ = 1) {v : V} (hv : v ∈ end1 a) {p : Half}
    (hp : profile a (unfoldEnd1 a v) = sheetProfile (p.1,p.2.val)) :
    ((BridgeSlitRim.chart (Quot.mk Glue (.inr (calibHalf p)))).1,
        (BridgeSlitRim.chart (Quot.mk Glue (.inr (calibHalf p)))).2.val) =
      meridian (profile a (sigma a (fold a v))) :=
  reference_end0 ha ((sigma_fold_bijOn_end1 ha).mapsTo hv) hp

/-! ### The stereographic face chart -/

section Stereographic
variable {m : ℕ}

/-- The axial height of the stereographic chart of factor two: the label
`x` goes to the height `(‖x‖² - 1) / (‖x‖² + 1)` on the axis `-pole`. The
closed unit disk of labels is the closed hemisphere away from `-pole`. -/
theorem inner_stereographic_face (pole : RoundBall.Boundary (m+1)) (x : Ambient m) :
    ⟪-pole.val,((chartAt (Ambient m) pole).symm ((2:ℝ) • x)).val⟫_ℝ =
      (‖x‖^2-1)/(‖x‖^2+1) := by
  let : Fact (Module.finrank ℝ (Ambient (m+1)) = m+1) := ⟨by simp [Ambient]⟩
  let c := stereographic' m (-pole)
  change ⟪(-pole).val,(c.symm ((2:ℝ) • x)).val⟫_ℝ = _
  have hn := mem_sphere_zero_iff_norm.mp (-pole).property
  let U : (ℝ ∙ (-pole).val)ᗮ ≃ₗᵢ[ℝ] Ambient m :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton m (ne_zero_of_mem_unit_sphere (-pole))).repr
  have ortho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (U.symm ((2:ℝ) • x)).property
  have size : ‖(U.symm ((2:ℝ) • x)).val‖ = ‖(2:ℝ) • x‖ := U.symm.norm_map _
  rw [show (c.symm ((2:ℝ) • x)).val = _ from stereographic'_symm_apply (-pole) ((2:ℝ) • x)]
  change ⟪(-pole).val,(‖(U.symm ((2:ℝ) • x)).val‖^2+4)⁻¹ • (4:ℝ) • (U.symm ((2:ℝ) • x)).val +
    (‖(U.symm ((2:ℝ) • x)).val‖^2+4)⁻¹ • (‖(U.symm ((2:ℝ) • x)).val‖^2-4) • (-pole).val⟫_ℝ = _
  simp only [inner_add_right,real_inner_smul_right,ortho,mul_zero,zero_add,
    real_inner_self_eq_norm_sq,hn,one_pow,mul_one,size]
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have d : ‖x‖^2+1 ≠ 0 := by positivity
  have d4 : (2*‖x‖)^2+4 ≠ 0 := by positivity
  field_simp
  ring

/-- A sheet point over a face chart which at its label is the
stereographic chart of factor two has the profile of the sheet on the axis
`-pole`. -/
theorem profile_sheetVec_of_stereographic (pole : RoundBall.Boundary (m+1))
    (e : OpenPartialHomeomorph (Ambient m) (RoundBall.Boundary (m+1)))
    (θ : RoundBall.Boundary m) {p : Half} (hs : -1 ≤ p.1) (ht : p.2.val ≤ 1)
    (he : e ((1+p.1) • θ.val) = (chartAt (Ambient m) pole).symm ((2:ℝ) • ((1+p.1) • θ.val))) :
    profile (-pole.val) (sheetVec e θ p) = sheetProfile (p.1,p.2.val) := by
  have unit : ‖-pole.val‖ = 1 := by
    rw [norm_neg]
    exact mem_sphere_zero_iff_norm.mp pole.property
  have nx : ‖(1+p.1) • θ.val‖ = 1+p.1 := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith),mem_sphere_zero_iff_norm.mp θ.property,
      mul_one]
  have axial := inner_stereographic_face pole ((1+p.1) • θ.val)
  rw [← he,nx] at axial
  have key := profile_radial unit
    (mem_sphere_zero_iff_norm.mp (e ((1+p.1) • θ.val)).property) (by linarith : 0 ≤ 1+p.1)
    axial ht
  rw [show 1+p.1-1 = p.1 by ring] at key
  exact key

end Stereographic

end CollarCalibration
end ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.CollarCalibration.profile_radial,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.CollarCalibration.reference_sheet,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.CollarCalibration.reference_mid_face0,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.CollarCalibration.reference_end0,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.CollarCalibration.reference_mid_face1,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.CollarCalibration.reference_end1,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.CollarCalibration.inner_stereographic_face,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.CollarCalibration.profile_sheetVec_of_stereographic] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
