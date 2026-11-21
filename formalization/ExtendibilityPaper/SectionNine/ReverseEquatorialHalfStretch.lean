import ExtendibilityPaper.SectionNine.ReverseEquatorialSmoothPhysical
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiffeomorph

/-! # A vertical stretch of the rounded lens with a prescribed middle graph

The existing global parametrization of the rounded lens sends the flat
middle slice of the standard rounded cylinder to the midpoint graph. Here
the fibres are stretched so that the flat slice goes to the graph of any
height that stays within a fixed distance of both sheets. The transition is
a smooth monotone step with Lipschitz constant one, obtained from the
smooth maximum, so the stretch is strictly increasing on every fibre with
an explicit lower slope. The result is a global smooth diffeomorphism that
carries the standard rounded cylinder onto the rounded lens. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff NNReal Manifold
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialHalf
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth

section Step

/-- A smooth positive part. -/
def posPart (x : ℝ) : ℝ := smoothMaximum (1/4) x 0

theorem posPart_of_ge {x : ℝ} (hx : 1/4 ≤ x) : posPart x = x :=
  smoothMaximum_eq_left (by norm_num) (by linarith)

theorem posPart_of_le {x : ℝ} (hx : x ≤ -(1/4)) : posPart x = 0 :=
  smoothMaximum_eq_right (by norm_num) (by linarith)

theorem posPart_monotone : Monotone posPart := smoothMaximum_monotone_left (by norm_num) 0

theorem posPart_sub_le {x y : ℝ} (hxy : x ≤ y) : posPart y - posPart x ≤ y - x := by
  have h := (smoothAbs_lipschitz (η := 1/4) (by norm_num)).dist_le_mul (y - 0) (x - 0)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, sub_zero] at h
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  have he := (abs_le.mp h).2
  unfold posPart smoothMaximum
  simp only [sub_zero, add_zero]
  linarith

theorem contDiff_posPart : ContDiff ℝ ∞ posPart :=
  (smoothMaximum_contDiff (1/4)).comp (contDiff_id.prodMk contDiff_const)

/-- A smooth monotone step from zero to one with slope at most one. -/
def unitStep (s : ℝ) : ℝ := 1 - posPart (1 - posPart s)

theorem unitStep_of_le {s : ℝ} (hs : s ≤ -(1/4)) : unitStep s = 0 := by
  unfold unitStep
  rw [posPart_of_le hs, sub_zero, posPart_of_ge (by norm_num)]
  ring

theorem unitStep_of_ge {s : ℝ} (hs : 5/4 ≤ s) : unitStep s = 1 := by
  unfold unitStep
  rw [posPart_of_ge (x := s) (by linarith), posPart_of_le (by linarith)]
  ring

theorem unitStep_monotone : Monotone unitStep := by
  intro s t hst
  have h := posPart_monotone (show 1 - posPart t ≤ 1 - posPart s by linarith [posPart_monotone hst])
  unfold unitStep
  linarith

theorem unitStep_sub_le {s t : ℝ} (hst : s ≤ t) : unitStep t - unitStep s ≤ t - s := by
  have h1 := posPart_monotone hst
  have h2 := posPart_sub_le (show 1 - posPart t ≤ 1 - posPart s by linarith)
  have h3 := posPart_sub_le hst
  unfold unitStep
  linarith

theorem contDiff_unitStep : ContDiff ℝ ∞ unitStep :=
  contDiff_const.sub (contDiff_posPart.comp (contDiff_const.sub contDiff_posPart))

/-- The step rescaled to rise between zero and a given length. -/
def stepUp (c s : ℝ) : ℝ := unitStep (3*s/(2*c) - 1/4)

variable {c : ℝ}

theorem stepUp_of_nonpos (hc : 0 < c) {s : ℝ} (hs : s ≤ 0) : stepUp c s = 0 := by
  apply unitStep_of_le
  have : 3*s/(2*c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

theorem stepUp_of_ge (hc : 0 < c) {s : ℝ} (hs : c ≤ s) : stepUp c s = 1 := by
  apply unitStep_of_ge
  have : 3/2 ≤ 3*s/(2*c) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  linarith

theorem stepUp_monotone (hc : 0 < c) : Monotone (stepUp c) := by
  intro s t hst
  apply unitStep_monotone
  have : 3*s/(2*c) ≤ 3*t/(2*c) := div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith

theorem stepUp_sub_le (hc : 0 < c) {s t : ℝ} (hst : s ≤ t) :
    stepUp c t - stepUp c s ≤ 3/(2*c) * (t - s) := by
  have h1 : 3*s/(2*c) - 1/4 ≤ 3*t/(2*c) - 1/4 := by
    have : 3*s/(2*c) ≤ 3*t/(2*c) := div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h := unitStep_sub_le h1
  have he : 3*t/(2*c) - 1/4 - (3*s/(2*c) - 1/4) = 3/(2*c) * (t - s) := by
    field_simp
    ring
  unfold stepUp
  linarith

theorem contDiff_stepUp (c : ℝ) : ContDiff ℝ ∞ (stepUp c) :=
  contDiff_unitStep.comp (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)

end Step

section Stretch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c w : ℝ} {lower upper m : E → ℝ}

/-- The fibre height of the stretch. -/
def stretchHeight (c : ℝ) (lower upper m : E → ℝ) (z : E) (s : ℝ) : ℝ :=
  s + m z + (upper z - m z) * stepUp c s - (m z - lower z) * stepUp c (-s)

/-- The stretch keeps the base point and moves the height. -/
def cutStretch (c : ℝ) (lower upper m : E → ℝ) (p : E × ℝ) : E × ℝ :=
  (p.1, stretchHeight c lower upper m p.1 p.2)

theorem stretchHeight_zero (hc : 0 < c) (z : E) : stretchHeight c lower upper m z 0 = m z := by
  unfold stretchHeight
  rw [neg_zero, stepUp_of_nonpos hc le_rfl]
  ring

theorem stretchHeight_of_ge (hc : 0 < c) (z : E) {s : ℝ} (hs : c ≤ s) :
    stretchHeight c lower upper m z s = upper z + s := by
  unfold stretchHeight
  rw [stepUp_of_ge hc hs, stepUp_of_nonpos hc (by linarith)]
  ring

theorem stretchHeight_of_le (hc : 0 < c) (z : E) {s : ℝ} (hs : s ≤ -c) :
    stretchHeight c lower upper m z s = lower z + s := by
  unfold stretchHeight
  rw [stepUp_of_nonpos hc (by linarith), stepUp_of_ge hc (by linarith)]
  ring

/-- The explicit lower slope on every fibre. -/
theorem stretchHeight_slope (hc : 0 < c) (hw : 0 ≤ w) {z : E} (hlo : lower z - w ≤ m z)
    (hhi : m z ≤ upper z + w) {s t : ℝ} (hst : s ≤ t) :
    (1 - 3*w/c) * (t - s) ≤
      stretchHeight c lower upper m z t - stretchHeight c lower upper m z s := by
  have h1 := stepUp_monotone hc hst
  have h2 := stepUp_sub_le hc hst
  have h3 := stepUp_monotone hc (show -t ≤ -s by linarith)
  have h4 := stepUp_sub_le hc (show -t ≤ -s by linarith)
  have he : 3*w/c * (t - s) = w * (3/(2*c) * (t - s)) + w * (3/(2*c) * (-s - -t)) := by
    field_simp
    ring
  have ha : 0 ≤ (upper z - m z + w) * (stepUp c t - stepUp c s) :=
    mul_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ (m z - lower z + w) * (stepUp c (-s) - stepUp c (-t)) :=
    mul_nonneg (by linarith) (by linarith)
  have hc1 := mul_le_mul_of_nonneg_left h2 hw
  have hc2 := mul_le_mul_of_nonneg_left h4 hw
  unfold stretchHeight
  nlinarith

theorem stretchHeight_strictMono (hc : 0 < c) (hw : 0 ≤ w) (hwc : 3*w < c) {z : E}
    (hlo : lower z - w ≤ m z) (hhi : m z ≤ upper z + w) :
    StrictMono (stretchHeight c lower upper m z) := by
  intro s t hst
  have h := stretchHeight_slope hc hw hlo hhi hst.le
  have hk : 0 < 1 - 3*w/c := by
    rw [sub_pos, div_lt_one hc]
    exact hwc
  nlinarith [mul_pos hk (sub_pos.mpr hst)]

theorem contDiff_stretchHeight (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper)
    (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (fun p : E × ℝ => stretchHeight c lower upper m p.1 p.2) := by
  have h1 : ContDiff ℝ ∞ (fun p : E × ℝ => stepUp c p.2) := (contDiff_stepUp c).comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun p : E × ℝ => stepUp c (-p.2)) :=
    (contDiff_stepUp c).comp contDiff_snd.neg
  exact ((contDiff_snd.add (hm.comp contDiff_fst)).add
    (((hu.comp contDiff_fst).sub (hm.comp contDiff_fst)).mul h1)).sub
    (((hm.comp contDiff_fst).sub (hl.comp contDiff_fst)).mul h2)

theorem contDiff_cutStretch (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper)
    (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (cutStretch c lower upper m) :=
  contDiff_fst.prodMk (contDiff_stretchHeight hl hu hm)

theorem stretchHeight_surjective (hc : 0 < c) (z : E) :
    Surjective (stretchHeight c lower upper m z) := by
  have hcont : Continuous (stretchHeight c lower upper m z) := by
    unfold stretchHeight
    have h1 := (contDiff_stepUp c).continuous
    fun_prop
  apply hcont.surjective
  · have h : Tendsto (fun s : ℝ => upper z + s) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    apply h.congr'
    filter_upwards [eventually_ge_atTop c] with s hs
    exact (stretchHeight_of_ge hc z hs).symm
  · have h : Tendsto (fun s : ℝ => lower z + s) atBot atBot := tendsto_atBot_add_const_left _ _ tendsto_id
    apply h.congr'
    filter_upwards [eventually_le_atBot (-c)] with s hs
    exact (stretchHeight_of_le hc z hs).symm

end Stretch

section Diffeomorphism
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {c w : ℝ} {lower upper m : E → ℝ}

/-- The hypotheses on the two sheets and the middle height. -/
structure StretchData (c w : ℝ) (lower upper m : E → ℝ) : Prop where
  pos : 0 < c
  width_nonneg : 0 ≤ w
  width_lt : 3*w < c
  lower_smooth : ContDiff ℝ ∞ lower
  upper_smooth : ContDiff ℝ ∞ upper
  height_smooth : ContDiff ℝ ∞ m
  lower_le : ∀ z, lower z - w ≤ m z
  le_upper : ∀ z, m z ≤ upper z + w

variable (h : StretchData c w lower upper m)
include h

theorem StretchData.slope_pos : 0 < 1 - 3*w/c := by
  rw [sub_pos, div_lt_one h.pos]
  exact h.width_lt

theorem cutStretch_bijective : Bijective (cutStretch c lower upper m) := by
  constructor
  · rintro ⟨x, s⟩ ⟨y, t⟩ hst
    have hxy : x = y := congrArg Prod.fst hst
    subst hxy
    have hs := (stretchHeight_strictMono h.pos h.width_nonneg h.width_lt (h.lower_le x)
      (h.le_upper x)).injective (congrArg Prod.snd hst)
    exact Prod.ext rfl hs
  · rintro ⟨z, y⟩
    obtain ⟨s, hs⟩ := stretchHeight_surjective (lower := lower) (upper := upper) (m := m) h.pos z y
    exact ⟨(z, s), Prod.ext rfl hs⟩

theorem cutStretch_fderiv_fst (p v : E × ℝ) :
    (fderiv ℝ (cutStretch c lower upper m) p v).1 = v.1 := by
  have hd := (contDiff_cutStretch (c := c) h.lower_smooth h.upper_smooth h.height_smooth).differentiable
    (by simp) p
  have hh := ((hasFDerivAt_fst (p := cutStretch c lower upper m p)).comp p hd.hasFDerivAt).fderiv
  have he : Prod.fst ∘ cutStretch c lower upper m = Prod.fst := rfl
  rw [he, fderiv_fst] at hh
  exact (congrArg (fun D : (E × ℝ) →L[ℝ] E => D v) hh).symm

theorem cutStretch_fderiv_vertical_pos (p : E × ℝ) :
    0 < (fderiv ℝ (cutStretch c lower upper m) p ((0:E), (1:ℝ))).2 := by
  have hd := (contDiff_cutStretch (c := c) h.lower_smooth h.upper_smooth h.height_smooth).differentiable
    (by simp) p
  have hline : HasDerivAt (fun t : ℝ => ((p.1, t) : E × ℝ)) ((0:E), (1:ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hcurve : HasDerivAt (fun t : ℝ => cutStretch c lower upper m (p.1, t))
      (fderiv ℝ (cutStretch c lower upper m) p ((0:E), (1:ℝ))) p.2 :=
    (show HasFDerivAt (cutStretch c lower upper m) (fderiv ℝ (cutStretch c lower upper m) p)
      ((fun t : ℝ => ((p.1, t) : E × ℝ)) p.2) from hd.hasFDerivAt).comp_hasDerivAt p.2 hline
  have hsnd : HasDerivAt (fun t : ℝ => stretchHeight c lower upper m p.1 t)
      (fderiv ℝ (cutStretch c lower upper m) p ((0:E), (1:ℝ))).2 p.2 := by
    have h3 : HasDerivAt (Prod.snd ∘ fun t : ℝ => cutStretch c lower upper m (p.1, t))
        ((ContinuousLinearMap.snd ℝ E ℝ)
          (fderiv ℝ (cutStretch c lower upper m) p ((0:E), (1:ℝ)))) p.2 :=
      HasFDerivAt.comp_hasDerivAt p.2 hasFDerivAt_snd hcurve
    exact h3
  have hmono : Monotone (fun t : ℝ => stretchHeight c lower upper m p.1 t - (1 - 3*w/c) * t) := by
    intro s t hst
    have := stretchHeight_slope h.pos h.width_nonneg (h.lower_le p.1) (h.le_upper p.1) hst
    simp only
    linarith
  have hder := (hsnd.sub ((hasDerivAt_id p.2).const_mul (1 - 3*w/c))).deriv
  have hnn := hmono.deriv_nonneg (x := p.2)
  simp only [id_eq, mul_one] at hder
  have hk := h.slope_pos
  have h0 : 0 ≤ (fderiv ℝ (cutStretch c lower upper m) p ((0:E), (1:ℝ))).2 - (1 - 3*w/c) := by
    rw [← hder]
    exact hnn
  linarith

theorem cutStretch_fderiv_injective (p : E × ℝ) :
    Injective (fderiv ℝ (cutStretch c lower upper m) p) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v, τ⟩ h0
  have hv : v = 0 := by
    have h1 := cutStretch_fderiv_fst h p (v, τ)
    rw [h0] at h1
    exact h1.symm
  subst hv
  have hτ : ((0:E), τ) = τ • ((0:E), (1:ℝ)) := by ext <;> simp
  rw [hτ, map_smul] at h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2
  have hpos := cutStretch_fderiv_vertical_pos h p
  have : τ = 0 := by
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 hpos.ne'
  rw [this]
  rfl

/-- The differential as a continuous linear equivalence. -/
def cutStretchEquivAt (p : E × ℝ) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ (cutStretch c lower upper m) p).toLinearMap
    (cutStretch_fderiv_injective h p)).toContinuousLinearEquiv

theorem hasFDerivAt_cutStretch (p : E × ℝ) :
    HasFDerivAt (cutStretch c lower upper m)
      (cutStretchEquivAt h p : E × ℝ →L[ℝ] E × ℝ) p := by
  have he : fderiv ℝ (cutStretch c lower upper m) p =
      (cutStretchEquivAt h p : E × ℝ →L[ℝ] E × ℝ) := by ext v <;> rfl
  rw [← he]
  exact ((contDiff_cutStretch (c := c) h.lower_smooth h.upper_smooth h.height_smooth).differentiable
    (by simp) p).hasFDerivAt

/-- The stretch as a homeomorphism. -/
def cutStretchHomeomorph : (E × ℝ) ≃ₜ (E × ℝ) :=
  (Equiv.ofBijective (cutStretch c lower upper m)
    (cutStretch_bijective h)).toHomeomorphOfContinuousOpen
    (contDiff_cutStretch (c := c) h.lower_smooth h.upper_smooth h.height_smooth).continuous
    (isOpenMap_of_hasStrictFDerivAt_equiv (f' := cutStretchEquivAt h)
      (fun p => (contDiff_cutStretch (c := c) h.lower_smooth h.upper_smooth
        h.height_smooth).contDiffAt.hasStrictFDerivAt' (hasFDerivAt_cutStretch h p) (by simp)))

/-- The stretch and its inverse are smooth. -/
def cutStretchDiffeomorph : Diffeomorph 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E × ℝ) (E × ℝ) (E × ℝ) ∞ where
  toEquiv := (cutStretchHomeomorph h).toEquiv
  contMDiff_toFun :=
    (contDiff_cutStretch (c := c) h.lower_smooth h.upper_smooth h.height_smooth).contMDiff
  contMDiff_invFun := (Homeomorph.contDiff_symm (cutStretchHomeomorph h)
    (f₀' := cutStretchEquivAt h) (hasFDerivAt_cutStretch h)
    (contDiff_cutStretch (c := c) h.lower_smooth h.upper_smooth h.height_smooth)).contMDiff

@[simp] theorem cutStretchDiffeomorph_apply (p : E × ℝ) :
    cutStretchDiffeomorph h p = cutStretch c lower upper m p := rfl

/-- The stretch carries the vertical fibres of the standard rounded
cylinder onto those of the rounded lens. -/
theorem cutStretch_mem_lens_iff {η b : ℝ} (hη : 0 < η) (hb : 4*η ≤ b) (hcb : c ≤ b - η)
    (ψ : E → ℝ) (horder : ∀ z, lower z ≤ upper z) (p : E × ℝ) :
    WithLp.toLp 2 (cutStretch c lower upper m p) ∈ roundedGraphLens η b ψ lower upper ↔
      WithLp.toLp 2 p ∈ roundedGraphLens η b ψ (fun _ => 0) (fun _ => 0) := by
  have hf := stretchHeight_strictMono h.pos h.width_nonneg h.width_lt (h.lower_le p.1)
    (h.le_upper p.1)
  have hθ : -η ≤ smoothMaximumZeroThreshold η hη (ψ p.1) :=
    (smoothMaximumZeroThreshold_mem hη (ψ p.1)).1
  have hlo : stretchHeight c lower upper m p.1 (-b - smoothMaximumZeroThreshold η hη (ψ p.1)) =
      lower p.1 - b - smoothMaximumZeroThreshold η hη (ψ p.1) := by
    rw [stretchHeight_of_le h.pos p.1 (by linarith)]
    ring
  have hup : stretchHeight c lower upper m p.1 (b + smoothMaximumZeroThreshold η hη (ψ p.1)) =
      upper p.1 + b + smoothMaximumZeroThreshold η hη (ψ p.1) := by
    rw [stretchHeight_of_ge h.pos p.1 (by linarith)]
    ring
  rw [roundedGraphLens_mem_iff_vertical hη hb ψ lower upper horder,
    roundedGraphLens_mem_iff_vertical hη hb ψ (fun _ => 0) (fun _ => 0) (fun _ => le_rfl)]
  change (ψ p.1 ≤ 0 ∧ lower p.1 - b - smoothMaximumZeroThreshold η hη (ψ p.1) ≤
      stretchHeight c lower upper m p.1 p.2 ∧
      stretchHeight c lower upper m p.1 p.2 ≤
        upper p.1 + b + smoothMaximumZeroThreshold η hη (ψ p.1)) ↔
    (ψ p.1 ≤ 0 ∧ 0 - b - smoothMaximumZeroThreshold η hη (ψ p.1) ≤ p.2 ∧
      p.2 ≤ 0 + b + smoothMaximumZeroThreshold η hη (ψ p.1))
  rw [← hlo, ← hup, hf.le_iff_le, hf.le_iff_le]
  simp only [zero_sub, zero_add]

/-- The global diffeomorphism of the product ambient space combining a base
diffeomorphism with the stretch. -/
def cutLensDiffeomorph (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) :
    Diffeomorph 𝓘(ℝ,WithLp 2 (E × ℝ)) 𝓘(ℝ,WithLp 2 (E × ℝ))
      (WithLp 2 (E × ℝ)) (WithLp 2 (E × ℝ)) ∞ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toDiffeomorph.trans
    ((horizontalDiffeomorph e).trans
      ((cutStretchDiffeomorph h).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toDiffeomorph))

theorem cutLensDiffeomorph_apply (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞)
    (p : WithLp 2 (E × ℝ)) :
    cutLensDiffeomorph h e p =
      WithLp.toLp 2 (e p.fst, stretchHeight c lower upper m (e p.fst) p.snd) := rfl

theorem cutLensDiffeomorph_mem_iff (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) {η b : ℝ}
    (hη : 0 < η) (hb : 4*η ≤ b) (hcb : c ≤ b - η) {ψ sourceSide : E → ℝ}
    (horder : ∀ z, lower z ≤ upper z) (hside : ∀ z, ψ (e z) = sourceSide z)
    (p : WithLp 2 (E × ℝ)) :
    cutLensDiffeomorph h e p ∈ roundedGraphLens η b ψ lower upper ↔
      p ∈ roundedGraphLens η b sourceSide (fun _ => 0) (fun _ => 0) := by
  change WithLp.toLp 2 (cutStretch c lower upper m (e p.fst, p.snd)) ∈ _ ↔ _
  rw [cutStretch_mem_lens_iff h hη hb hcb ψ horder]
  change smoothMaximum η (ψ (e p.fst)) (smoothMaximum η (0-b-p.snd) (p.snd-0-b)) ≤ 0 ↔
    smoothMaximum η (sourceSide p.fst) (smoothMaximum η (0-b-p.snd) (p.snd-0-b)) ≤ 0
  rw [hside]

theorem cutLensDiffeomorph_image (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) {η b : ℝ}
    (hη : 0 < η) (hb : 4*η ≤ b) (hcb : c ≤ b - η) {ψ sourceSide : E → ℝ}
    (horder : ∀ z, lower z ≤ upper z) (hside : ∀ z, ψ (e z) = sourceSide z) :
    cutLensDiffeomorph h e '' roundedGraphLens η b sourceSide (fun _ => 0) (fun _ => 0) =
      roundedGraphLens η b ψ lower upper := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (cutLensDiffeomorph_mem_iff h e hη hb hcb horder hside x).mpr hx
  · intro hp
    refine ⟨(cutLensDiffeomorph h e).symm p, ?_, (cutLensDiffeomorph h e).apply_symm_apply p⟩
    apply (cutLensDiffeomorph_mem_iff h e hη hb hcb horder hside _).mp
    rw [(cutLensDiffeomorph h e).apply_symm_apply]
    exact hp

/-- The flat middle slice goes to the graph of the prescribed height. -/
theorem cutLensDiffeomorph_flat (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) (x : E) :
    cutLensDiffeomorph h e (WithLp.toLp 2 (x, 0)) = WithLp.toLp 2 (e x, m (e x)) := by
  rw [cutLensDiffeomorph_apply]
  change WithLp.toLp 2 (e x, stretchHeight c lower upper m (e x) 0) = _
  rw [stretchHeight_zero h.pos]

/-- The upper half goes to the part on or above the graph. -/
theorem cutLensDiffeomorph_above_iff (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞)
    (p : WithLp 2 (E × ℝ)) :
    m (cutLensDiffeomorph h e p).fst ≤ (cutLensDiffeomorph h e p).snd ↔ 0 ≤ p.snd := by
  have hf := stretchHeight_strictMono h.pos h.width_nonneg h.width_lt (h.lower_le (e p.fst))
    (h.le_upper (e p.fst))
  change m (e p.fst) ≤ stretchHeight c lower upper m (e p.fst) p.snd ↔ _
  conv_lhs => rw [← stretchHeight_zero (lower := lower) (upper := upper) (m := m) h.pos (e p.fst)]
  exact hf.le_iff_le

theorem cutLensDiffeomorph_below_iff (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞)
    (p : WithLp 2 (E × ℝ)) :
    (cutLensDiffeomorph h e p).snd ≤ m (cutLensDiffeomorph h e p).fst ↔ p.snd ≤ 0 := by
  have hf := stretchHeight_strictMono h.pos h.width_nonneg h.width_lt (h.lower_le (e p.fst))
    (h.le_upper (e p.fst))
  change stretchHeight c lower upper m (e p.fst) p.snd ≤ m (e p.fst) ↔ _
  conv_lhs => rw [← stretchHeight_zero (lower := lower) (upper := upper) (m := m) h.pos (e p.fst)]
  exact hf.le_iff_le

end Diffeomorphism

end ExtendibilityPaper.SectionNine.ReverseEquatorialHalf

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.stretchHeight_slope,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.cutStretchDiffeomorph,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.cutStretch_mem_lens_iff,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.cutLensDiffeomorph,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.cutLensDiffeomorph_image,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.cutLensDiffeomorph_flat,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialHalf.cutLensDiffeomorph_above_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
