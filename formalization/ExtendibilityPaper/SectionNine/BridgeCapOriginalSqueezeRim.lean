import ExtendibilityPaper.Geometry.SmoothRegion
import ExtendibilityPaper.Geometry.ConfinedDilation
import ExtendibilityPaper.Geometry.SmoothChartSupportedMotion

/-! A compactly supported squeeze of the collar coordinates toward the rim.

In the collar coordinates `(t,x)` the rim is the sphere `t = 0`,
`‖x‖ = 1`. The pair of the normal coordinate `t` and the radial excess
`‖x‖ - 1` is a planar coordinate of the two-sided product band around the
rim. A planar diffeomorphism which multiplies every point by a positive
factor and fixes the exterior of a disk of radius less than one acts on
the collar coordinates, keeping the direction of `x`. The resulting map is
a diffeomorphism of the collar coordinates. It preserves the sign of `t`,
the unit cylinder and its exterior, and it is the identity outside a
compact band around the rim.

For the confined radial shrink the band of radius `B` is carried into the
band of radius `k * B`, for every `0 < k ≤ 1`, and the map is the identity
outside the band of radius `2 * B`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}

/-- The planar coordinate of the band around the rim: the normal
coordinate and the radial excess. -/
def rimCoord (p : ℝ × Ambient m) : ℂ := ⟨p.1,‖p.2‖-1⟩

@[simp] theorem rimCoord_re (p : ℝ × Ambient m) : (rimCoord p).re=p.1 := rfl
@[simp] theorem rimCoord_im (p : ℝ × Ambient m) : (rimCoord p).im=‖p.2‖-1 := rfl

theorem rimCoord_eq : (rimCoord : ℝ × Ambient m → ℂ)=
    fun p => (p.1:ℂ)+((‖p.2‖-1:ℝ):ℂ)*Complex.I := by
  funext p
  apply Complex.ext <;> simp

theorem continuous_rimCoord : Continuous (rimCoord : ℝ × Ambient m → ℂ) := by
  rw [rimCoord_eq]
  exact (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp (continuous_snd.norm.sub continuous_const)).mul
      continuous_const)

theorem abs_fst_le_rimCoord (p : ℝ × Ambient m) : |p.1|≤‖rimCoord p‖ :=
  Complex.abs_re_le_norm (rimCoord p)

theorem abs_excess_le_rimCoord (p : ℝ × Ambient m) : |‖p.2‖-1|≤‖rimCoord p‖ :=
  Complex.abs_im_le_norm (rimCoord p)

/-- The closed band of planar radius `r` around the rim. -/
def rimBand (m : ℕ) (r : ℝ) : Set (ℝ × Ambient m) := {p | ‖rimCoord p‖≤r}

theorem rimBand_mono {r r' : ℝ} (h : r≤r') : rimBand m r ⊆ rimBand m r' :=
  fun _ hp => le_trans hp h

theorem isCompact_rimBand (r : ℝ) : IsCompact (rimBand m r) := by
  have closed : IsClosed (rimBand m r) := isClosed_le continuous_rimCoord.norm continuous_const
  apply (isCompact_Icc.prod (isCompact_closedBall (0:Ambient m) (1+r))).of_isClosed_subset closed
  intro p hp
  have h1 := (abs_le.mp ((abs_fst_le_rimCoord p).trans hp))
  have h2 := (abs_le.mp ((abs_excess_le_rimCoord p).trans hp))
  exact ⟨⟨h1.1,h1.2⟩,mem_closedBall_zero_iff.mpr (by linarith [h2.2])⟩

/-- A planar map which fixes the exterior of the disk of radius `R` and
multiplies every point by a positive factor. -/
structure PlanarRay (R : ℝ) (D : ℂ → ℂ) : Prop where
  fixed : ∀ w, R≤‖w‖ → D w=w
  ray : ∀ w, ∃ μ : ℝ, 0<μ ∧ D w=μ • w
  inj : Injective D

theorem PlanarRay.symm {R : ℝ} {D : ℂ ≃ₘ[ℝ] ℂ} (H : PlanarRay R D) : PlanarRay R D.symm where
  fixed := fun w far => D.injective ((D.apply_symm_apply w).trans (H.fixed w far).symm)
  ray := fun w => by
    obtain ⟨μ,pos,eq⟩ := H.ray (D.symm w)
    rw [D.apply_symm_apply] at eq
    refine ⟨μ⁻¹,inv_pos.mpr pos,?_⟩
    have back : μ⁻¹ • w=D.symm w := by
      conv_lhs => rw [eq]
      rw [smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
    exact back.symm
  inj := D.symm.injective

theorem PlanarRay.im_gt {R : ℝ} {D : ℂ → ℂ} (H : PlanarRay R D) (hR : R<1) {w : ℂ}
    (hw : -1<w.im) : -1<(D w).im := by
  by_cases far : R≤‖w‖
  · rw [H.fixed w far]; exact hw
  · have inside : ‖D w‖<R := by
      by_contra out
      have large := not_lt.mp out
      have eq := H.inj (H.fixed (D w) large)
      rw [eq] at large
      exact far large
    have bound := abs_le.mp (Complex.abs_im_le_norm (D w))
    linarith [bound.1]

/-- The action of a planar map on the collar coordinates. The direction of
the transverse coordinate is kept. -/
def rimFun (D : ℂ → ℂ) (p : ℝ × Ambient m) : ℝ × Ambient m :=
  ((D (rimCoord p)).re,((1+(D (rimCoord p)).im)/‖p.2‖) • p.2)

section Ray
variable {R : ℝ} {D : ℂ → ℂ}

theorem rimFun_fixed (H : PlanarRay R D) {p : ℝ × Ambient m} (far : R≤‖rimCoord p‖) :
    rimFun D p=p := by
  apply Prod.ext
  · change (D (rimCoord p)).re=p.1
    rw [H.fixed _ far]; rfl
  · change ((1+(D (rimCoord p)).im)/‖p.2‖) • p.2=p.2
    rw [H.fixed _ far,rimCoord_im,add_sub_cancel]
    by_cases hx : p.2=0
    · rw [hx,smul_zero]
    · rw [div_self (norm_ne_zero_iff.mpr hx),one_smul]

theorem far_of_snd_eq_zero (hR : R<1) {p : ℝ × Ambient m} (hx : p.2=0) : R≤‖rimCoord p‖ := by
  have h := abs_excess_le_rimCoord p
  rw [hx,norm_zero,zero_sub,abs_neg,abs_one] at h
  linarith

theorem norm_snd_rimFun (H : PlanarRay R D) (hR : R<1) (p : ℝ × Ambient m) :
    ‖(rimFun D p).2‖=1+(D (rimCoord p)).im := by
  by_cases hx : p.2=0
  · rw [rimFun_fixed H (far_of_snd_eq_zero hR hx),H.fixed _ (far_of_snd_eq_zero hR hx),
      rimCoord_im]
    ring
  · have pos : 0<1+(D (rimCoord p)).im := by
      have inner : -1<(rimCoord p).im := by
        rw [rimCoord_im]; linarith [norm_pos_iff.mpr hx]
      linarith [H.im_gt hR inner]
    change ‖((1+(D (rimCoord p)).im)/‖p.2‖) • p.2‖=_
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg pos.le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

/-- In the planar coordinate the action is the given planar map. -/
theorem rimCoord_rimFun (H : PlanarRay R D) (hR : R<1) (p : ℝ × Ambient m) :
    rimCoord (rimFun D p)=D (rimCoord p) := by
  apply Complex.ext
  · rfl
  · rw [rimCoord_im,norm_snd_rimFun H hR]; ring

theorem rimFun_cancel (H : PlanarRay R D) (hR : R<1) {D' : ℂ → ℂ} (inv : ∀ w, D' (D w)=w)
    (p : ℝ × Ambient m) : rimFun D' (rimFun D p)=p := by
  apply Prod.ext
  · change (D' (rimCoord (rimFun D p))).re=p.1
    rw [rimCoord_rimFun H hR,inv]; rfl
  · change ((1+(D' (rimCoord (rimFun D p))).im)/‖(rimFun D p).2‖) • (rimFun D p).2=p.2
    rw [rimCoord_rimFun H hR,inv,rimCoord_im,add_sub_cancel,norm_snd_rimFun H hR]
    by_cases hx : p.2=0
    · have zero : (rimFun D p).2=0 := by
        rw [rimFun_fixed H (far_of_snd_eq_zero hR hx)]; exact hx
      rw [zero,smul_zero,hx]
    · have pos : 0<1+(D (rimCoord p)).im := by
        have inner : -1<(rimCoord p).im := by
          rw [rimCoord_im]; linarith [norm_pos_iff.mpr hx]
        linarith [H.im_gt hR inner]
      change (‖p.2‖/(1+(D (rimCoord p)).im)) • ((1+(D (rimCoord p)).im)/‖p.2‖) • p.2=p.2
      rw [smul_smul,div_mul_div_comm,mul_comm,div_self
        (mul_ne_zero pos.ne' (norm_ne_zero_iff.mpr hx)),one_smul]

theorem contDiff_rimFun (smooth : ContDiff ℝ ∞ D) (H : PlanarRay R D) (hR : R<1) :
    ContDiff ℝ ∞ (rimFun (m:=m) D) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hx : p.2=0
  · have near : {q : ℝ × Ambient m | ‖q.2‖<1-R}∈𝓝 p :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by
        change ‖p.2‖<1-R
        rw [hx,norm_zero]; linarith)
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [near] with q hq
    change rimFun D q=q
    apply rimFun_fixed H
    have h := abs_excess_le_rimCoord q
    have hq' : ‖q.2‖<1-R := hq
    linarith [neg_abs_le (‖q.2‖-1)]
  · have norm : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => ‖q.2‖) p :=
      (contDiffAt_norm ℝ hx).comp p contDiffAt_snd
    have coord : ContDiffAt ℝ ∞ (rimCoord : ℝ × Ambient m → ℂ) p := by
      rw [rimCoord_eq]
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_fst).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp p (norm.sub contDiffAt_const)).mul
          contDiffAt_const)
    have planar : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => D (rimCoord q)) p :=
      smooth.contDiffAt.comp p coord
    have re : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => (D (rimCoord q)).re) p :=
      Complex.reCLM.contDiff.contDiffAt.comp p planar
    have im : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient m => (D (rimCoord q)).im) p :=
      Complex.imCLM.contDiff.contDiffAt.comp p planar
    exact re.prodMk (((contDiffAt_const.add im).div norm (norm_ne_zero_iff.mpr hx)).smul
      contDiffAt_snd)

end Ray

/-- The diffeomorphism of the collar coordinates induced by a planar
diffeomorphism which fixes the exterior of a disk of radius less than one
and multiplies every point by a positive factor. -/
def rimDiffeo (D : ℂ ≃ₘ[ℝ] ℂ) {R : ℝ} (hR : R<1) (H : PlanarRay R D) :
    (ℝ × Ambient m) ≃ₘ[ℝ] (ℝ × Ambient m) where
  toFun := rimFun D
  invFun := rimFun D.symm
  left_inv := rimFun_cancel H hR D.symm_apply_apply
  right_inv := rimFun_cancel H.symm hR D.apply_symm_apply
  contMDiff_toFun := (contDiff_rimFun D.contDiff H hR).contMDiff
  contMDiff_invFun := (contDiff_rimFun D.symm.contDiff H.symm hR).contMDiff

section Squeeze
variable {B k : ℝ} (hB : 0<B) (hk : 0<k) (hk1 : k≤1)

theorem planarRay_shrink : PlanarRay (2*B) (ConfinedDilation.shrink (0:ℂ) B hB hk hk1) where
  fixed := fun w far => ConfinedDilation.shrink_exterior 0 B hB hk hk1 (by rwa [dist_zero_right])
  ray := fun w => by
    have unit := Real.smoothTransition.nonneg (‖B⁻¹ • w‖^2-1)
    refine ⟨CompactRadialShrink.coefficient k (B⁻¹ • w),?_,?_⟩
    · have h : 0≤(1-k)*Real.smoothTransition (‖B⁻¹ • w‖^2-1) :=
        mul_nonneg (by linarith) unit
      change 0<k+(1-k)*Real.smoothTransition (‖B⁻¹ • w‖^2-1)
      linarith
    · rw [ConfinedDilation.shrink_apply,zero_add,sub_zero,CompactRadialShrink.radialMap,
        smul_smul,smul_smul,mul_comm B,mul_assoc,mul_inv_cancel₀ hB.ne',mul_one]
  inj := (ConfinedDilation.shrink (0:ℂ) B hB hk hk1).injective

/-- The squeeze of the collar coordinates toward the rim. -/
def rimSqueeze (hB2 : 2*B<1) : (ℝ × Ambient m) ≃ₘ[ℝ] (ℝ × Ambient m) :=
  rimDiffeo (ConfinedDilation.shrink (0:ℂ) B hB hk hk1) hB2 (planarRay_shrink hB hk hk1)

variable (hB2 : 2*B<1)

/-- The squeeze is the identity outside the band of radius `2 * B`. -/
theorem rimSqueeze_fixed {p : ℝ × Ambient m} (far : p∉rimBand m (2*B)) :
    rimSqueeze hB hk hk1 hB2 p=p :=
  rimFun_fixed (planarRay_shrink hB hk hk1) (not_le.mp far).le

/-- In the planar coordinate the squeeze multiplies by a factor between
`k` and one. -/
theorem rimSqueeze_scale (p : ℝ × Ambient m) : ∃ μ : ℝ, k≤μ ∧ μ≤1 ∧
    rimCoord (rimSqueeze hB hk hk1 hB2 p)=μ • rimCoord p := by
  have unit0 := Real.smoothTransition.nonneg (‖B⁻¹ • rimCoord p‖^2-1)
  have unit1 := Real.smoothTransition.le_one (‖B⁻¹ • rimCoord p‖^2-1)
  refine ⟨CompactRadialShrink.coefficient k (B⁻¹ • rimCoord p),?_,?_,?_⟩
  · change k≤k+(1-k)*Real.smoothTransition (‖B⁻¹ • rimCoord p‖^2-1)
    nlinarith
  · change k+(1-k)*Real.smoothTransition (‖B⁻¹ • rimCoord p‖^2-1)≤1
    nlinarith
  · change rimCoord (rimFun _ p)=_
    rw [rimCoord_rimFun (planarRay_shrink hB hk hk1) hB2,ConfinedDilation.shrink_apply,zero_add,
      sub_zero,CompactRadialShrink.radialMap,smul_smul,smul_smul,mul_comm B,mul_assoc,
      mul_inv_cancel₀ hB.ne',mul_one]

/-- On the band of radius `B` the squeeze is the dilation by `k` in the
planar coordinate. -/
theorem rimSqueeze_core {p : ℝ × Ambient m} (hp : p∈rimBand m B) :
    rimCoord (rimSqueeze hB hk hk1 hB2 p)=k • rimCoord p := by
  change rimCoord (rimFun _ p)=_
  rw [rimCoord_rimFun (planarRay_shrink hB hk hk1) hB2,
    ConfinedDilation.shrink_core 0 B hB hk hk1 (by rwa [dist_zero_right]),zero_add,sub_zero]

theorem rimSqueeze_core_mem {p : ℝ × Ambient m} (hp : p∈rimBand m B) :
    rimSqueeze hB hk hk1 hB2 p∈rimBand m (k*B) := by
  change ‖rimCoord (rimSqueeze hB hk hk1 hB2 p)‖≤k*B
  rw [rimSqueeze_core hB hk hk1 hB2 hp,norm_smul,Real.norm_of_nonneg hk.le]
  exact mul_le_mul_of_nonneg_left hp hk.le

theorem rimSqueeze_mem {r : ℝ} {p : ℝ × Ambient m} (hp : p∈rimBand m r) :
    rimSqueeze hB hk hk1 hB2 p∈rimBand m r := by
  obtain ⟨μ,lo,hi,eq⟩ := rimSqueeze_scale hB hk hk1 hB2 p
  change ‖rimCoord (rimSqueeze hB hk hk1 hB2 p)‖≤r
  rw [eq,norm_smul,Real.norm_of_nonneg (hk.le.trans lo)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans hp

/-- The normal coordinate is multiplied by a factor between `k` and one,
and so is the radial excess. -/
theorem rimSqueeze_coordinates (p : ℝ × Ambient m) : ∃ μ : ℝ, k≤μ ∧ μ≤1 ∧
    (rimSqueeze hB hk hk1 hB2 p).1=μ*p.1 ∧
    ‖(rimSqueeze hB hk hk1 hB2 p).2‖-1=μ*(‖p.2‖-1) := by
  obtain ⟨μ,lo,hi,eq⟩ := rimSqueeze_scale hB hk hk1 hB2 p
  refine ⟨μ,lo,hi,?_,?_⟩
  · have h := congrArg Complex.re eq
    simpa using h
  · have h := congrArg Complex.im eq
    simpa using h

theorem rimSqueeze_fst_nonpos (p : ℝ × Ambient m) :
    (rimSqueeze hB hk hk1 hB2 p).1≤0 ↔ p.1≤0 := by
  obtain ⟨μ,lo,_,eq,_⟩ := rimSqueeze_coordinates hB hk hk1 hB2 p
  rw [eq]
  have pos : 0<μ := hk.trans_le lo
  constructor
  · intro h; by_contra pos'; nlinarith [mul_pos pos (not_le.mp pos')]
  · intro h; nlinarith [mul_nonneg pos.le (neg_nonneg.mpr h)]

theorem rimSqueeze_snd_ball (p : ℝ × Ambient m) :
    (rimSqueeze hB hk hk1 hB2 p).2∈closedBall (0:Ambient m) 1 ↔ p.2∈closedBall (0:Ambient m) 1 := by
  obtain ⟨μ,lo,_,_,eq⟩ := rimSqueeze_coordinates hB hk hk1 hB2 p
  have pos : 0<μ := hk.trans_le lo
  rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff]
  constructor
  · intro h; by_contra big; nlinarith [mul_pos pos (sub_pos.mpr (not_le.mp big))]
  · intro h; nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h)]

end Squeeze
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.isCompact_rimBand,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.rimDiffeo,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.rimSqueeze,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.rimSqueeze_fixed,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.rimSqueeze_core_mem,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.rimSqueeze_coordinates] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
