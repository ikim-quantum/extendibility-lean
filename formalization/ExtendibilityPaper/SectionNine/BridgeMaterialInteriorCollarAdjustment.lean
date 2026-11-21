import ExtendibilityPaper.SectionNine.BridgeCalibratedInteriorReference
import ExtendibilityPaper.SectionNine.BridgeMaterialPieceSmoothPresentation

/-! A radial change of the collar of a ball to the exponential gauge, and
the adjusted matching of a three-disk diagram with the reference.

`expCollar a b` is the radial map `w ↦ profile a b ‖w‖ • (w / ‖w‖)` with

  `profile a b r = (1 - χ) * r + χ * exp (r - 1)`,

where `χ` is a smooth monotone cutoff in `r²`, zero for `r² ≤ a` and one for
`b ≤ r²`. For `0 < a < b ≤ 1` it is a diffeomorphism of the ambient space
which

* is the identity on the closed ball of radius `√a`;
* fixes the unit sphere pointwise and maps the closed unit ball onto itself;
* in the collar `b ≤ r²` sends the point at depth `t` below the sphere,
  `(1 - t) • n`, to `exp (-t) • n`.

The profile increases at rate at least `exp (-1)`, because `exp (r - 1) ≥ r`
and the cutoff is monotone. So the map expands distances by at least
`exp (-1)`, which gives injectivity and an injective derivative everywhere
with no differentiation of the cutoff. Surjectivity is the intermediate
value theorem on each ray.

`radialAdjust` applies this change after the middle map and after both end
maps of a ball matching. The result is again a ball matching with the same
turns. Sets which the end maps send into the closed ball of radius `√a`,
in particular the holes, have the same images as before. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference

namespace InteriorCollar

/-! ### The cutoff and the radial profile -/

/-- A smooth monotone cutoff: zero up to `a`, one from `b` on. -/
def cut (a b n : ℝ) : ℝ := Real.smoothTransition ((n - a)/(b - a))

theorem cut_nonneg (a b n : ℝ) : 0 ≤ cut a b n := Real.smoothTransition.nonneg _

theorem cut_le_one (a b n : ℝ) : cut a b n ≤ 1 := Real.smoothTransition.le_one _

theorem cut_of_le {a b n : ℝ} (hab : a < b) (h : n ≤ a) : cut a b n = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem cut_of_ge {a b n : ℝ} (hab : a < b) (h : b ≤ n) : cut a b n = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by linarith)]
    linarith)

theorem cut_mono {a b : ℝ} (hab : a < b) : Monotone (cut a b) := fun x y h =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

theorem contDiff_cut (a b : ℝ) : ContDiff ℝ ∞ (cut a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The radial profile: the identity in the core and `exp (r - 1)` in the
collar. -/
def profile (a b r : ℝ) : ℝ := (1 - cut a b (r^2)) * r + cut a b (r^2) * Real.exp (r - 1)

theorem profile_of_small {a b r : ℝ} (hab : a < b) (h : r^2 ≤ a) : profile a b r = r := by
  unfold profile
  rw [cut_of_le hab h]
  ring

theorem profile_of_large {a b r : ℝ} (hab : a < b) (h : b ≤ r^2) :
    profile a b r = Real.exp (r - 1) := by
  unfold profile
  rw [cut_of_ge hab h]
  ring

theorem profile_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) : profile a b 0 = 0 :=
  profile_of_small hab (by rw [zero_pow two_ne_zero]; exact ha.le)

theorem profile_one {a b : ℝ} (hab : a < b) (hb : b ≤ 1) : profile a b 1 = 1 := by
  rw [profile_of_large hab (by rw [one_pow]; exact hb),sub_self,Real.exp_zero]

theorem continuous_profile (a b : ℝ) : Continuous (profile a b) := by
  have c : Continuous fun r : ℝ => cut a b (r^2) :=
    (contDiff_cut a b).continuous.comp (continuous_id.pow 2)
  exact ((continuous_const.sub c).mul continuous_id).add
    (c.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const)))

theorem exp_neg_one_le_one : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)

/-- The profile increases at rate at least `exp (-1)`. -/
theorem profile_lower {a b r₁ r₂ : ℝ} (hab : a < b) (h1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    Real.exp (-1) * (r₂ - r₁) ≤ profile a b r₂ - profile a b r₁ := by
  have c1 := exp_neg_one_le_one
  have x1 := cut_nonneg a b (r₁^2)
  have x2 := cut_nonneg a b (r₂^2)
  have x2le := cut_le_one a b (r₂^2)
  have xm : cut a b (r₁^2) ≤ cut a b (r₂^2) := cut_mono hab (pow_le_pow_left₀ h1 h12 2)
  have E1 : r₁ ≤ Real.exp (r₁ - 1) := by
    have := Real.add_one_le_exp (r₁ - 1)
    linarith
  have Elow : Real.exp (-1) ≤ Real.exp (r₁ - 1) := Real.exp_le_exp.mpr (by linarith)
  have step : Real.exp (r₂ - 1) = Real.exp (r₁ - 1) * Real.exp (r₂ - r₁) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have grow : 1 + (r₂ - r₁) ≤ Real.exp (r₂ - r₁) := by
    have := Real.add_one_le_exp (r₂ - r₁)
    linarith
  have Ediff : Real.exp (-1) * (r₂ - r₁) ≤ Real.exp (r₂ - 1) - Real.exp (r₁ - 1) := by
    rw [step]
    nlinarith [mul_nonneg (Real.exp_pos (r₁ - 1)).le (sub_nonneg.mpr grow),
      mul_nonneg (sub_nonneg.mpr Elow) (sub_nonneg.mpr h12)]
  unfold profile
  nlinarith [mul_nonneg (sub_nonneg.mpr x2le) (mul_nonneg (sub_nonneg.mpr h12)
      (sub_nonneg.mpr c1)),mul_nonneg x2 (sub_nonneg.mpr Ediff),
    mul_nonneg (sub_nonneg.mpr xm) (sub_nonneg.mpr E1)]

/-! ### The radial map -/

section Radial
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The radial factor. -/
def gain (a b : ℝ) (w : X) : ℝ := 1 + cut a b (‖w‖^2) * (Real.exp (‖w‖ - 1)/‖w‖ - 1)

/-- The radial change of the collar to the exponential gauge. -/
def expCollar (a b : ℝ) (w : X) : X := gain a b w • w

omit [InnerProductSpace ℝ X] in
theorem gain_mul_norm {a b : ℝ} (ha : 0 < a) (hab : a < b) (w : X) :
    gain a b w * ‖w‖ = profile a b ‖w‖ := by
  by_cases hw : ‖w‖ = 0
  · rw [hw,mul_zero,profile_zero ha hab]
  · unfold gain profile
    field_simp
    ring

omit [InnerProductSpace ℝ X] in
theorem one_le_gain {a b : ℝ} (ha : 0 < a) (hab : a < b) (w : X) : 1 ≤ gain a b w := by
  unfold gain
  by_cases hw : ‖w‖ = 0
  · rw [hw,cut_of_le hab (by rw [zero_pow two_ne_zero]; exact ha.le)]
    simp
  · have pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    have E := Real.add_one_le_exp (‖w‖ - 1)
    have q : 1 ≤ Real.exp (‖w‖ - 1)/‖w‖ := by
      rw [le_div_iff₀ pos]
      linarith
    nlinarith [mul_nonneg (cut_nonneg a b (‖w‖^2)) (sub_nonneg.mpr q)]

theorem norm_expCollar {a b : ℝ} (ha : 0 < a) (hab : a < b) (w : X) :
    ‖expCollar a b w‖ = profile a b ‖w‖ := by
  unfold expCollar
  rw [norm_smul,Real.norm_of_nonneg (by linarith [one_le_gain ha hab w]),gain_mul_norm ha hab]

/-- The map is the identity in the core. -/
theorem expCollar_of_small {a b : ℝ} (hab : a < b) {w : X} (h : ‖w‖^2 ≤ a) :
    expCollar a b w = w := by
  unfold expCollar gain
  rw [cut_of_le hab h]
  simp

/-- The map on a ray. -/
theorem expCollar_smul_unit {a b : ℝ} (ha : 0 < a) (hab : a < b) {u : X} (hu : ‖u‖ = 1)
    {s : ℝ} (hs : 0 ≤ s) : expCollar a b (s • u) = profile a b s • u := by
  have n : ‖s • u‖ = s := by rw [norm_smul,Real.norm_of_nonneg hs,hu,mul_one]
  have g := gain_mul_norm ha hab (s • u)
  rw [n] at g
  unfold expCollar
  rw [smul_smul,g]

/-- In the collar the point at radius `s` goes to radius `exp (s - 1)`. -/
theorem expCollar_collar {a b : ℝ} (ha : 0 < a) (hab : a < b) {u : X} (hu : ‖u‖ = 1) {s : ℝ}
    (hs : 0 ≤ s) (large : b ≤ s^2) : expCollar a b (s • u) = Real.exp (s - 1) • u := by
  rw [expCollar_smul_unit ha hab hu hs,profile_of_large hab large]

/-- The unit sphere is fixed pointwise. -/
theorem expCollar_of_unit {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) {u : X}
    (hu : ‖u‖ = 1) : expCollar a b u = u := by
  have h := expCollar_smul_unit ha hab hu (s:=1) zero_le_one
  rwa [one_smul,profile_one hab hb,one_smul] at h

theorem contDiff_expCollar {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ ∞ (expCollar (X:=X) a b) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    apply contDiffAt_id.congr_of_eventuallyEq
    have nb : {y : X | ‖y‖^2 < a} ∈ 𝓝 (0:X) :=
      (isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds (by
        change ‖(0:X)‖^2 < a
        rw [norm_zero,zero_pow two_ne_zero]
        exact ha)
    filter_upwards [nb] with y hy
    exact expCollar_of_small hab (le_of_lt hy)
  · have nw : ContDiffAt ℝ ∞ (fun y : X => ‖y‖) w := contDiffAt_norm ℝ hw
    have ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have g : ContDiffAt ℝ ∞ (gain (X:=X) a b) w :=
      contDiffAt_const.add (((contDiff_cut a b).contDiffAt.comp w (nw.pow 2)).mul
        (((Real.contDiff_exp.contDiffAt.comp w (nw.sub contDiffAt_const)).div nw ne).sub
          contDiffAt_const))
    exact g.smul contDiffAt_id

/-- The map expands distances by at least `exp (-1)`. -/
theorem expCollar_antilipschitz {a b : ℝ} (ha : 0 < a) (hab : a < b) (y w : X) :
    Real.exp (-1) * ‖y - w‖ ≤ ‖expCollar a b y - expCollar a b w‖ := by
  have c0 := (Real.exp_pos (-1)).le
  have c1 := exp_neg_one_le_one
  have gy := one_le_gain ha hab y
  have gw := one_le_gain ha hab w
  have ry := gain_mul_norm ha hab y
  have rw' := gain_mul_norm ha hab w
  have rad : (Real.exp (-1) * (‖y‖ - ‖w‖))^2 ≤ (gain a b y * ‖y‖ - gain a b w * ‖w‖)^2 := by
    rw [ry,rw']
    rcases le_total ‖w‖ ‖y‖ with h|h
    · exact pow_le_pow_left₀ (mul_nonneg c0 (sub_nonneg.mpr h))
        (profile_lower hab (norm_nonneg w) h) 2
    · have e : (Real.exp (-1) * (‖y‖ - ‖w‖))^2 = (Real.exp (-1) * (‖w‖ - ‖y‖))^2 := by ring
      have e' : (profile a b ‖y‖ - profile a b ‖w‖)^2 =
          (profile a b ‖w‖ - profile a b ‖y‖)^2 := by ring
      rw [e,e']
      exact pow_le_pow_left₀ (mul_nonneg c0 (sub_nonneg.mpr h))
        (profile_lower hab (norm_nonneg y) h) 2
  have cs : ⟪y,w⟫_ℝ ≤ ‖y‖ * ‖w‖ := real_inner_le_norm y w
  have sqΦ : ‖expCollar a b y - expCollar a b w‖^2 =
      (gain a b y * ‖y‖)^2 + (gain a b w * ‖w‖)^2 - 2 * (gain a b y * gain a b w) * ⟪y,w⟫_ℝ := by
    unfold expCollar
    rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
      Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg (by linarith)]
    ring
  have sqd : ‖y - w‖^2 = ‖y‖^2 + ‖w‖^2 - 2 * ⟪y,w⟫_ℝ := by
    rw [norm_sub_sq_real]
    ring
  have gg : Real.exp (-1)^2 ≤ gain a b y * gain a b w := by nlinarith
  have key : (Real.exp (-1) * ‖y - w‖)^2 ≤ ‖expCollar a b y - expCollar a b w‖^2 := by
    rw [mul_pow,sqd,sqΦ]
    nlinarith [rad,mul_nonneg (sub_nonneg.mpr gg) (sub_nonneg.mpr cs)]
  exact (sq_le_sq₀ (mul_nonneg c0 (norm_nonneg _)) (norm_nonneg _)).mp key

theorem expCollar_injective {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Injective (expCollar (X:=X) a b) := by
  intro y w eq
  have h := expCollar_antilipschitz ha hab y w
  rw [eq,sub_self,norm_zero] at h
  have n : ‖y - w‖ ≤ 0 := by nlinarith [Real.exp_pos (-1),norm_nonneg (y - w)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp n)

/-- The derivative is injective at every point. -/
theorem expCollar_fderiv_injective {a b : ℝ} (ha : 0 < a) (hab : a < b) (w : X) :
    Injective (fderiv ℝ (expCollar (X:=X) a b) w) := by
  have d := ((contDiff_expCollar (X:=X) ha hab).differentiable (by simp) w).hasFDerivAt
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra ne
  have c0 := Real.exp_pos (-1)
  have ev := (hasFDerivAt_iff_isLittleO_nhds_zero.mp d).def (half_pos c0)
  obtain ⟨r,hr,inBall⟩ := Metric.mem_nhds_iff.mp ev
  have vpos : 0 < ‖v‖ := norm_pos_iff.mpr ne
  have τpos : 0 < r/(2*‖v‖) := by positivity
  have half : r/(2*‖v‖)*‖v‖ = r/2 := by field_simp
  have mem : (r/(2*‖v‖)) • v ∈ ball (0:X) r := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg τpos.le,half]
    linarith
  have bound : ‖expCollar a b (w + (r/(2*‖v‖)) • v) - expCollar a b w -
      fderiv ℝ (expCollar (X:=X) a b) w ((r/(2*‖v‖)) • v)‖ ≤
      Real.exp (-1)/2 * ‖(r/(2*‖v‖)) • v‖ := inBall mem
  rw [map_smul,hv,smul_zero,sub_zero] at bound
  have anti := expCollar_antilipschitz ha hab (w + (r/(2*‖v‖)) • v) w
  rw [add_sub_cancel_left] at anti
  have npos : 0 < ‖(r/(2*‖v‖)) • v‖ := by
    rw [norm_smul,Real.norm_of_nonneg τpos.le,half]
    linarith
  nlinarith [mul_pos c0 npos]

theorem expCollar_surjective {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Surjective (expCollar (X:=X) a b) := by
  intro y
  by_cases hy : y = 0
  · refine ⟨0,?_⟩
    rw [hy]
    exact expCollar_of_small hab (by rw [norm_zero,zero_pow two_ne_zero]; exact ha.le)
  · have ypos := norm_pos_iff.mpr hy
    have R1 : 1 ≤ max ‖y‖ (b+1) := le_trans (by linarith) (le_max_right _ _)
    have Rb : b ≤ (max ‖y‖ (b+1))^2 := by nlinarith [le_max_right ‖y‖ (b+1)]
    have mem : ‖y‖ ∈ Icc (profile a b 0) (profile a b (max ‖y‖ (b+1))) := by
      refine ⟨by rw [profile_zero ha hab]; exact norm_nonneg _,?_⟩
      rw [profile_of_large hab Rb]
      have := Real.add_one_le_exp (max ‖y‖ (b+1) - 1)
      linarith [le_max_left ‖y‖ (b+1)]
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc (by linarith : (0:ℝ) ≤ max ‖y‖ (b+1))
      (continuous_profile a b).continuousOn mem
    have unit : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ ypos.ne']
    refine ⟨s • (‖y‖⁻¹ • y),?_⟩
    rw [expCollar_smul_unit ha hab unit hs.1,eq,smul_smul,mul_inv_cancel₀ ypos.ne',one_smul]

/-- The closed unit ball is mapped onto itself. -/
theorem expCollar_image_closedBall {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    expCollar (X:=X) a b '' closedBall 0 1 = closedBall 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    have n := mem_closedBall_zero_iff.mp hw
    rw [mem_closedBall_zero_iff,norm_expCollar ha hab]
    have low := profile_lower hab (norm_nonneg w) n
    rw [profile_one hab hb] at low
    nlinarith [Real.exp_pos (-1)]
  · intro y hy
    obtain ⟨w,rfl⟩ := expCollar_surjective (X:=X) ha hab y
    refine ⟨w,?_,rfl⟩
    rw [mem_closedBall_zero_iff] at hy ⊢
    by_contra big
    have lt : 1 < ‖w‖ := not_le.mp big
    have low := profile_lower hab zero_le_one lt.le
    rw [profile_one hab hb,← norm_expCollar ha hab] at low
    nlinarith [Real.exp_pos (-1)]

variable [FiniteDimensional ℝ X]

theorem exists_expCollar_chart {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ e : OpenPartialHomeomorph X X, e.source = univ ∧ (∀ x, e x = expCollar a b x) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target :=
  chart_of_injOn_regular rfl isOpen_univ (expCollar_injective ha hab).injOn
    (contDiff_expCollar ha hab).contDiffOn (fun x _ => expCollar_fderiv_injective ha hab x)

/-- The radial change of the collar as a diffeomorphism. -/
def expCollarDiffeo (a b : ℝ) (ha : 0 < a) (hab : a < b) : X ≃ₘ[ℝ] X where
  toEquiv := Equiv.ofBijective (expCollar a b)
    ⟨expCollar_injective ha hab,expCollar_surjective ha hab⟩
  contMDiff_toFun := (contDiff_expCollar ha hab).contMDiff
  contMDiff_invFun := by
    obtain ⟨e,src,app,-,sinv⟩ := exists_expCollar_chart (X:=X) ha hab
    have tgt : e.target = univ := by
      rw [← e.image_source_eq_target,src,image_univ]
      ext y
      simp only [mem_range,mem_univ,iff_true]
      obtain ⟨w,hw⟩ := expCollar_surjective (X:=X) ha hab y
      exact ⟨w,(app w).trans hw⟩
    have eq : ⇑(Equiv.ofBijective (expCollar (X:=X) a b)
        ⟨expCollar_injective ha hab,expCollar_surjective ha hab⟩).symm = e.symm := by
      funext y
      apply expCollar_injective (X:=X) ha hab
      refine (Equiv.ofBijective_apply_symm_apply (expCollar (X:=X) a b)
        ⟨expCollar_injective ha hab,expCollar_surjective ha hab⟩ y).trans ?_
      rw [← app]
      exact (e.right_inv (tgt ▸ mem_univ y)).symm
    rw [tgt] at sinv
    change ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ ⇑(Equiv.ofBijective (expCollar (X:=X) a b)
      ⟨expCollar_injective ha hab,expCollar_surjective ha hab⟩).symm
    rw [eq]
    exact (contDiffOn_univ.mp sinv).contMDiff

theorem expCollarDiffeo_apply {a b : ℝ} (ha : 0 < a) (hab : a < b) (w : X) :
    expCollarDiffeo a b ha hab w = expCollar a b w := rfl

end Radial

/-! ### The adjusted matching -/

variable {m : ℕ}

/-- The matching followed by the radial change of the collar on the middle
disk and on both ends. -/
def radialAdjust (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    {f g h k : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)} (A : BallMatch f g h k) :
    BallMatch f g h k where
  A := A.A.trans (expCollarDiffeo a b ha hab)
  C i := (A.C i).trans (expCollarDiffeo a b ha hab)
  O := A.O
  ballA := by
    change (expCollar a b ∘ A.A) '' closedBall (0:Ambient (m+1)) 1 = _
    rw [image_comp,A.ballA,expCollar_image_closedBall ha hab hb]
  ballC i := by
    change (expCollar a b ∘ A.C i) '' closedBall (0:Ambient (m+1)) 1 = _
    rw [image_comp,A.ballC,expCollar_image_closedBall ha hab hb]
  placeA i x := by
    change expCollar a b (A.A (f i x).val) = _
    rw [A.placeA]
    exact expCollar_of_unit ha hab hb (mem_sphere_zero_iff_norm.mp (g i _).property)
  placeC i x := by
    change expCollar a b (A.C i (h i x).val) = _
    rw [A.placeC]
    exact expCollar_of_unit ha hab hb (mem_sphere_zero_iff_norm.mp (k i _).property)

theorem radialAdjust_A {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    {f g h k : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)} (A : BallMatch f g h k)
    (v : Ambient (m+1)) : (radialAdjust a b ha hab hb A).A v = expCollar a b (A.A v) := rfl

theorem radialAdjust_C {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    {f g h k : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)} (A : BallMatch f g h k)
    (i : Bool) (v : Ambient (m+1)) :
    (radialAdjust a b ha hab hb A).C i v = expCollar a b (A.C i v) := rfl

/-- Sets which an end map sends into the core keep their images. In
particular the holes are kept. -/
theorem radialAdjust_image {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    {f g h k : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)} (A : BallMatch f g h k)
    (i : Bool) {Sx : Set (Ambient (m+1))} (core : ∀ v ∈ Sx, ‖A.C i v‖^2 ≤ a) :
    (radialAdjust a b ha hab hb A).C i '' Sx = A.C i '' Sx :=
  image_congr fun v hv => expCollar_of_small hab (core v hv)

end InteriorCollar
end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.profile_lower,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.expCollar_antilipschitz,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.expCollar_fderiv_injective,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.expCollar_image_closedBall,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.expCollarDiffeo,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.radialAdjust,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.InteriorCollar.radialAdjust_image] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
