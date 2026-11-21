import ExtendibilityPaper.SectionNine.BridgeInwardExteriorGap
import ExtendibilityPaper.Geometry.RawFamilyParametricNormalCollar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The planar lobe `exp (b z)`, `|z| ≤ 1`.

For `0 < b < π` the complex exponential embeds the closed disk of radius
`b`. Its image winds around the origin, and as `b` increases to `π` its
two ends approach the negative real axis from the two sides. At `b = π`
the ends touch in one point and the map is still an immersion of the
closed disk.

The rate `b = (π - δ) / cos δ` places the two facing boundary points at
the source points `(-sin δ, ± cos δ)`. Their images are mirror images in
the real axis, the boundary is horizontal there, and the open chord
between them contains no point of the lobe. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold Real
namespace ExtendibilityPaper.SectionNine.ExteriorGap
open Geometry

/-- The plane as the complex numbers. -/
def plane : ℂ ≃ₗᵢ[ℝ] Ambient 2 := Complex.orthonormalBasisOneI.repr

/-- The ambient map `w ↦ exp (b w)`. -/
def expMap (b : ℝ) (w : Ambient 2) : Ambient 2 := plane (Complex.exp ((b : ℂ) * plane.symm w))

theorem contDiff_expMap : ContDiff ℝ ∞ (fun p : ℝ × Ambient 2 => expMap p.1 p.2) := by
  have scalar : ContDiff ℝ ∞ (fun p : ℝ × Ambient 2 => (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have point : ContDiff ℝ ∞ (fun p : ℝ × Ambient 2 => plane.symm p.2) :=
    plane.symm.contDiff.comp contDiff_snd
  exact plane.contDiff.comp (Complex.contDiff_exp.comp (scalar.mul point))

/-- The real derivative of `expMap b` at `w`. -/
def expDerivative (b : ℝ) (w : Ambient 2) : Ambient 2 →L[ℝ] Ambient 2 :=
  (plane.toContinuousLinearEquiv : ℂ →L[ℝ] Ambient 2) ∘L
    (((1 : ℂ →L[ℂ] ℂ).smulRight (Complex.exp ((b : ℂ) * plane.symm w) * (b : ℂ))).restrictScalars ℝ) ∘L
      (plane.symm.toContinuousLinearEquiv : Ambient 2 →L[ℝ] ℂ)

theorem expDerivative_apply (b : ℝ) (w v : Ambient 2) :
    expDerivative b w v =
      plane (plane.symm v * (Complex.exp ((b : ℂ) * plane.symm w) * (b : ℂ))) := rfl

theorem hasFDerivAt_expMap (b : ℝ) (w : Ambient 2) :
    HasFDerivAt (expMap b) (expDerivative b w) w := by
  have inner : HasDerivAt (fun z : ℂ => Complex.exp ((b : ℂ) * z))
      (Complex.exp ((b : ℂ) * plane.symm w) * (b : ℂ)) (plane.symm w) := by
    simpa using ((hasDerivAt_id (plane.symm w)).const_mul (b : ℂ)).cexp
  have real := inner.hasFDerivAt.restrictScalars ℝ
  exact (plane.toContinuousLinearEquiv.hasFDerivAt.comp w
    (real.comp w plane.symm.toContinuousLinearEquiv.hasFDerivAt))

theorem expDerivative_injective {b : ℝ} (hb : b ≠ 0) (w : Ambient 2) :
    Injective (expDerivative b w) := by
  intro v₁ v₂ eq
  rw [expDerivative_apply, expDerivative_apply] at eq
  have factor : Complex.exp ((b : ℂ) * plane.symm w) * (b : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hb)
  exact plane.symm.injective (mul_right_cancel₀ factor (plane.injective eq))

/-- The restriction of `expMap b` to the closed unit disk. -/
def sourceMap (b : ℝ) : C^∞⟮𝓡∂ 2, RoundBall.Source 2; 𝓡 2, Ambient 2⟯ :=
  ⟨fun x => expMap b x.val,
    (contDiff_expMap.comp (contDiff_prodMk_right b)).contMDiff.comp (RoundBall.contMDiff_coe 2)⟩

theorem mfderiv_sourceMap (b : ℝ) (x : RoundBall.Source 2) :
    mfderiv (𝓡∂ 2) (𝓡 2) (sourceMap b) x =
      (expDerivative b x.val).comp
        (mfderiv (𝓡∂ 2) (𝓡 2) (fun x : RoundBall.Source 2 => x.val) x) := by
  have inner := ((RoundBall.contMDiff_coe 2).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  exact ((hasFDerivAt_expMap b x.val).hasMFDerivAt.comp x inner).mfderiv

/-- The immersed lobe. Its rate may equal `π`. -/
def region (b : ℝ) (hb : b ≠ 0) :
    ImmersedRegion 2 (RoundBall.Source 2) (RoundBall.Boundary 2) where
  boundary := RoundBall.boundary 2
  map := sourceMap b
  differential_injective x := by
    rw [mfderiv_sourceMap]
    exact (expDerivative_injective hb x.val).comp (RoundBall.mfderiv_coe_injective 2 x)

theorem expMap_injOn {b : ℝ} (pos : 0 < b) (small : b < π) :
    InjOn (expMap b) (closedBall 0 1) := by
  intro w₁ h₁ w₂ h₂ eq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (plane.injective eq)
  have n₁ : ‖plane.symm w₁‖ ≤ 1 := by simpa using h₁
  have n₂ : ‖plane.symm w₂‖ ≤ 1 := by simpa using h₂
  have diff : (b : ℂ) * (plane.symm w₁ - plane.symm w₂) = n * (2 * π * Complex.I) := by
    rw [mul_sub, hn]; ring
  have size : |(n : ℝ)| * (2 * π) ≤ b * 2 := by
    have h := congrArg norm diff
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs,
      abs_of_pos pos] at h
    have two : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      simp
    rw [two] at h
    rw [← h]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) pos.le
  have zero : n = 0 := by
    have lt : |(n : ℝ)| < 1 := by
      by_contra! big
      nlinarith [Real.pi_pos]
    exact_mod_cast Int.abs_lt_one_iff.mp (by exact_mod_cast lt)
  rw [zero] at hn
  have same : plane.symm w₁ = plane.symm w₂ := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne')
    simpa using hn
  exact plane.symm.injective same

/-- The embedded lobe for a rate below `π`. -/
def disk (b : ℝ) (pos : 0 < b) (small : b < π) : SmoothDiskEmbedding 2 where
  map := sourceMap b
  injective x y eq := Subtype.ext (expMap_injOn pos small x.property y.property eq)
  differential_injective := (region b pos.ne').differential_injective

theorem disk_toImmersedRegion (b : ℝ) (pos : 0 < b) (small : b < π) :
    (disk b pos small).toImmersedRegion = region b pos.ne' := rfl

theorem mem_disk_image {b : ℝ} (pos : 0 < b) (small : b < π) {y : Ambient 2} :
    y ∈ (disk b pos small).image ↔
      ∃ w : ℂ, ‖w‖ ≤ 1 ∧ Complex.exp ((b : ℂ) * w) = plane.symm y := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨plane.symm x.val, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.mp x.property
    change _ = plane.symm (plane _)
    simp
  · rintro ⟨w, hw, eq⟩
    refine ⟨⟨plane w, by simpa using hw⟩, ?_⟩
    change plane (Complex.exp ((b : ℂ) * plane.symm (plane w))) = y
    simp [eq]

/-- The rate that places the facing boundary points at source angle `δ`. -/
def rate (δ : ℝ) : ℝ := (π - δ) / Real.cos δ

/-- The common modulus of the two facing boundary points. -/
def modulus (δ : ℝ) : ℝ := Real.exp (-(rate δ * Real.sin δ))

/-- The width of the exterior gap. -/
def gap (δ : ℝ) : ℝ := 2 * (modulus δ * Real.sin δ)

section Rate
variable {δ : ℝ}

theorem cos_pos (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4) : 0 < Real.cos δ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩

theorem rate_mul_cos (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4) : rate δ * Real.cos δ = π - δ :=
  div_mul_cancel₀ _ (cos_pos h₀ h₁).ne'

theorem rate_pos (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4) : 0 < rate δ :=
  div_pos (by linarith [Real.two_le_pi]) (cos_pos h₀ h₁)

theorem rate_lt_pi (h₀ : 0 < δ) (h₁ : δ ≤ 1/4) : rate δ < π := by
  rw [rate, div_lt_iff₀ (cos_pos h₀.le h₁)]
  have lower := Real.one_sub_sq_div_two_le_cos (x := δ)
  have scaled := mul_le_mul_of_nonneg_left lower Real.pi_pos.le
  have square : δ ^ 2 ≤ δ / 4 := by nlinarith
  have four : π * δ ^ 2 ≤ 4 * δ ^ 2 := mul_le_mul_of_nonneg_right Real.pi_le_four (sq_nonneg δ)
  nlinarith

theorem modulus_pos : 0 < modulus δ := Real.exp_pos _

theorem sin_pos (h₀ : 0 < δ) (h₁ : δ ≤ 1/4) : 0 < Real.sin δ :=
  Real.sin_pos_of_pos_of_lt_pi h₀ (by linarith [Real.two_le_pi])

theorem modulus_le_one (h₀ : 0 < δ) (h₁ : δ ≤ 1/4) : modulus δ ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (rate_pos h₀.le h₁).le (sin_pos h₀ h₁).le))

theorem gap_pos (h₀ : 0 < δ) (h₁ : δ ≤ 1/4) : 0 < gap δ :=
  mul_pos two_pos (mul_pos modulus_pos (sin_pos h₀ h₁))

theorem gap_le (h₀ : 0 < δ) (h₁ : δ ≤ 1/4) : gap δ ≤ 2 * δ := by
  have s := sin_pos h₀ h₁
  have bound : modulus δ * Real.sin δ ≤ 1 * δ :=
    mul_le_mul (modulus_le_one h₀ h₁) (Real.sin_le h₀.le) s.le zero_le_one
  rw [gap]
  linarith

/-- The exponential sends the source point `(-sin δ, σ cos δ)` to
`modulus δ • (-cos δ, σ sin δ)`. -/
theorem exp_tip (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Complex.exp ((rate δ : ℂ) * ⟨-Real.sin δ, σ * Real.cos δ⟩) =
      ⟨-(modulus δ * Real.cos δ), σ * (modulus δ * Real.sin δ)⟩ := by
  have angle : rate δ * (σ * Real.cos δ) = σ * (π - δ) := by
    rw [← rate_mul_cos h₀ h₁]; ring
  apply Complex.ext
  · rw [Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul, angle]
    rcases hσ with rfl | rfl
    · simp only [one_mul, Real.cos_pi_sub, modulus]
      ring_nf
    · simp only [neg_mul, one_mul, Real.cos_neg, Real.cos_pi_sub, modulus]
      ring_nf
  · rw [Complex.exp_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, angle]
    rcases hσ with rfl | rfl
    · simp only [one_mul, Real.sin_pi_sub, modulus]
      ring_nf
    · simp only [neg_mul, one_mul, Real.sin_neg, Real.sin_pi_sub, modulus]
      ring_nf

/-- No point of the open chord between the two facing boundary points
is a value of the exponential on the closed disk. -/
theorem exp_ne_of_chord (h₀ : 0 < δ) (h₁ : δ ≤ 1/4) {q : ℂ}
    (re : q.re = -(modulus δ * Real.cos δ)) (inside : ‖q‖ < modulus δ)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : Complex.exp ((rate δ : ℂ) * w) ≠ q := by
  rintro rfl
  have b := rate_pos h₀.le h₁
  have c := cos_pos h₀.le h₁
  have s := sin_pos h₀ h₁
  set u := rate δ * w.re with hu
  set v := rate δ * w.im with hv
  rw [Complex.norm_exp, Complex.re_ofReal_mul, modulus, Real.exp_lt_exp] at inside
  rw [Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at re
  have disk : u ^ 2 + v ^ 2 ≤ rate δ ^ 2 := by
    have sq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have h := Complex.sq_norm w
      rw [Complex.normSq_apply] at h
      nlinarith [norm_nonneg w]
    rw [hu, hv]
    nlinarith [sq_nonneg (rate δ)]
  have deep : (rate δ * Real.sin δ) ^ 2 < u ^ 2 := by
    have neg : u < -(rate δ * Real.sin δ) := inside
    nlinarith [mul_pos b s]
  have angle : v ^ 2 < (π - δ) ^ 2 := by
    rw [← rate_mul_cos h₀.le h₁]
    have pyth := Real.sin_sq_add_cos_sq δ
    nlinarith [sq_nonneg (rate δ)]
  have small : |v| < π - δ := abs_lt_of_sq_lt_sq angle (by linarith [Real.two_le_pi])
  have cosine : -Real.cos δ < Real.cos v := by
    rw [← Real.cos_pi_sub, ← Real.cos_abs v]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg v) (by linarith) small
  have shrink : Real.exp u < Real.exp (-(rate δ * Real.sin δ)) := Real.exp_lt_exp.mpr inside
  have e := Real.exp_pos u
  rw [modulus] at re
  nlinarith [mul_pos e c]

end Rate

section Tip
variable {δ : ℝ}

/-- The source of a facing boundary point, in complex coordinates. -/
def tipSource (δ σ : ℝ) : ℂ := ⟨-Real.sin δ, σ * Real.cos δ⟩

theorem norm_tipSource (δ : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ‖tipSource δ σ‖ = 1 := by
  have sq : ‖tipSource δ σ‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, tipSource]
    rcases hσ with rfl | rfl <;> nlinarith [Real.sin_sq_add_cos_sq δ]
  nlinarith [norm_nonneg (tipSource δ σ)]

/-- A facing boundary point, as a point of the source circle. The upper
one has `σ = 1` and the lower one has `σ = -1`. -/
def tip (δ : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : RoundBall.Boundary 2 :=
  ⟨plane (tipSource δ σ), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_tipSource δ hσ]⟩

/-- The physical position of a facing boundary point. -/
def tipImage (δ σ : ℝ) : ℂ := ⟨-(modulus δ * Real.cos δ), σ * (modulus δ * Real.sin δ)⟩

theorem expMap_tip (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    expMap (rate δ) (tip δ hσ : Ambient 2) = plane (tipImage δ σ) := by
  change plane (Complex.exp ((rate δ : ℂ) * plane.symm (plane (tipSource δ σ)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, tipSource, exp_tip h₀ h₁ hσ, tipImage]

/-- Every vector orthogonal to a boundary source point is a boundary
velocity, and its image is given by the ambient derivative. -/
theorem exists_boundaryDerivative_eq {b : ℝ} (hb : b ≠ 0) (x : RoundBall.Boundary 2)
    {τ : Ambient 2} (hτ : inner ℝ τ (x : Ambient 2) = 0) :
    ∃ v, (region b hb).boundaryDerivative x v = expDerivative b x.val τ := by
  have mem : τ ∈ (ℝ ∙ (x : Ambient 2))ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hτ
  rw [← range_mvfderiv_subtypeVal (n := 2-1) x] at mem
  obtain ⟨v, hv⟩ := mem
  refine ⟨v, ?_⟩
  have inner := ((RoundBall.contMDiff_boundary_coe 2).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have total := ((hasFDerivAt_expMap b x.val).hasMFDerivAt.comp x inner).mfderiv
  change mfderiv (𝓡 (2-1)) (𝓡 2) (expMap b ∘ fun n : RoundBall.Boundary 2 => (n : Ambient 2)) x v = _
  rw [total]
  exact congrArg (expDerivative b x.val) hv

/-- A unit normal at a facing boundary point is vertical. -/
theorem normal_tip_vertical (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/4) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (n : (region (rate δ) (rate_pos h₀ h₁).ne').UnitNormal) :
    n.map (tip δ hσ) = plane Complex.I ∨ n.map (tip δ hσ) = -plane Complex.I := by
  have b := rate_pos h₀ h₁
  have unit := norm_tipSource δ hσ
  have tangent : inner ℝ (plane (Complex.I * tipSource δ σ)) (tip δ hσ : Ambient 2) = 0 := by
    change inner ℝ (plane (Complex.I * tipSource δ σ)) (plane (tipSource δ σ)) = 0
    rw [LinearIsometryEquiv.inner_map_map, Complex.inner]
    simp [tipSource]
    ring
  obtain ⟨v, hv⟩ := exists_boundaryDerivative_eq b.ne' (tip δ hσ) tangent
  have value : expDerivative (rate δ) (tip δ hσ : Ambient 2) (plane (Complex.I * tipSource δ σ)) =
      plane ((rate δ * modulus δ * σ : ℝ) : ℂ) := by
    rw [expDerivative_apply]
    congr 1
    change plane.symm (plane _) * (Complex.exp ((rate δ : ℂ) * plane.symm (plane (tipSource δ σ))) * _) = _
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, tipSource,
      exp_tip h₀ h₁ hσ]
    apply Complex.ext
    · simp
      have pyth := Real.sin_sq_add_cos_sq δ
      rcases hσ with rfl | rfl
      · linear_combination (rate δ * modulus δ) * pyth
      · linear_combination (-(rate δ * modulus δ)) * pyth
    · simp
      rcases hσ with rfl | rfl <;> ring
  have orth := n.orthogonal (tip δ hσ) v
  rw [hv, value] at orth
  set m := plane.symm (n.map (tip δ hσ)) with hm
  have back : n.map (tip δ hσ) = plane m := by rw [hm, LinearIsometryEquiv.apply_symm_apply]
  rw [back, LinearIsometryEquiv.inner_map_map, Complex.inner] at orth
  have re : m.re = 0 := by
    have h : m.re = 0 ∨ (rate δ = 0 ∨ modulus δ = 0) ∨ σ = 0 := by simpa using orth
    rcases h with h | (h | h) | h
    · exact h
    · exact absurd h b.ne'
    · exact absurd h modulus_pos.ne'
    · rcases hσ with rfl | rfl <;> norm_num at h
  have one : ‖m‖ = 1 := by rw [hm, LinearIsometryEquiv.norm_map]; exact n.norm_one _
  have im : m.im ^ 2 = 1 := by
    have h := Complex.sq_norm m
    rw [Complex.normSq_apply, one, re] at h
    nlinarith
  have cases : m.im = 1 ∨ m.im = -1 := by
    have product : (m.im - 1) * (m.im + 1) = 0 := by linear_combination im
    rcases mul_eq_zero.mp product with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [back, ← map_neg]
  rcases cases with h | h
  · exact Or.inl (congrArg plane (Complex.ext (by simp [re]) (by simp [h])))
  · exact Or.inr (congrArg plane (Complex.ext (by simp [re]) (by simp [h])))

end Tip

/-- The lower facing point lies below the upper one by the gap. -/
theorem tipImage_lower (δ : ℝ) :
    tipImage δ (-1) = tipImage δ 1 + gap δ • -Complex.I := by
  apply Complex.ext
  · simp only [tipImage, Complex.add_re, Complex.smul_re, Complex.neg_re, Complex.I_re, neg_zero,
      smul_zero, add_zero]
  · simp only [tipImage, gap, Complex.add_im, Complex.smul_im, Complex.neg_im, Complex.I_im,
      smul_eq_mul]
    ring

section Lobe
variable {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ ≤ 1/4)

/-- The embedded lobe whose facing boundary points have source angle `δ`. -/
def lobe : SmoothDiskEmbedding 2 := disk (rate δ) (rate_pos h₀.le h₁) (rate_lt_pi h₀ h₁)

theorem lobe_boundaryMap_tip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (lobe h₀ h₁).boundaryMap (tip δ hσ) = plane (tipImage δ σ) :=
  expMap_tip h₀.le h₁ hσ

/-- The open chord between the two facing boundary points is outside
the lobe. -/
theorem chord_notMem {y : ℝ} (hy : |y| < modulus δ * Real.sin δ) :
    plane ⟨-(modulus δ * Real.cos δ), y⟩ ∉ (lobe h₀ h₁).image := by
  intro mem
  obtain ⟨w, hw, eq⟩ := (mem_disk_image _ _).mp mem
  rw [LinearIsometryEquiv.symm_apply_apply] at eq
  refine exp_ne_of_chord h₀ h₁ rfl ?_ hw eq
  have bound := abs_lt.mp hy
  have square : y ^ 2 < (modulus δ * Real.sin δ) ^ 2 := sq_lt_sq' bound.1 bound.2
  have norm : ‖(⟨-(modulus δ * Real.cos δ), y⟩ : ℂ)‖ ^ 2 < modulus δ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have pyth := Real.sin_sq_add_cos_sq δ
    have expand : modulus δ ^ 2 =
        (modulus δ * Real.cos δ) ^ 2 + (modulus δ * Real.sin δ) ^ 2 := by
      linear_combination (-(modulus δ ^ 2)) * pyth
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 modulus_pos.le norm

/-- The normal of an inward collar points into the gap at both facing
boundary points. -/
theorem collar_normal_tip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {ν : (lobe h₀ h₁).toImmersedRegion.UnitNormal} {R : ℝ}
    (v : (lobe h₀ h₁).toImmersedRegion.InnerNormalCollar ν R) (hR : 0 < R) :
    ν.map (tip δ hσ) = -(σ • plane Complex.I) := by
  have s := sin_pos h₀ h₁
  have wrong : ν.map (tip δ hσ) ≠ σ • plane Complex.I := by
    intro eq
    let t := min (R / 2) (modulus δ * Real.sin δ)
    have tpos : 0 < t := lt_min (half_pos hR) (mul_pos modulus_pos s)
    have fit : t < R := (min_le_left _ _).trans_lt (half_lt_self hR)
    have inside := (BridgeFrame.inward_normal_depth (lobe h₀ h₁) v hR (tip δ hσ) tpos.le fit).1
    rw [lobe_boundaryMap_tip, eq] at inside
    have point : plane (tipImage δ σ) - t • σ • plane Complex.I =
        plane ⟨-(modulus δ * Real.cos δ), σ * (modulus δ * Real.sin δ - t)⟩ := by
      rw [← map_smul, ← map_smul, ← map_sub]
      congr 1
      apply Complex.ext <;> simp [tipImage]
      ring
    rw [point] at inside
    refine chord_notMem h₀ h₁ ?_ inside
    have size : |σ * (modulus δ * Real.sin δ - t)| = modulus δ * Real.sin δ - t := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
      rcases hσ with rfl | rfl <;> simp
    rw [size]
    linarith
  rcases normal_tip_vertical h₀.le h₁ hσ ν with h | h
  · rcases hσ with rfl | rfl
    · exact absurd (by rw [h, one_smul]) wrong
    · rw [h]; simp
  · rcases hσ with rfl | rfl
    · rw [h]; simp
    · exact absurd (by rw [h]; simp) wrong

/-- The two facing boundary points of the lobe face each other across
the exterior chord. -/
def facingPair {ν : (lobe h₀ h₁).toImmersedRegion.UnitNormal} {R : ℝ}
    (v : (lobe h₀ h₁).toImmersedRegion.InnerNormalCollar ν R) (hR : 0 < R) :
    FacingPair (lobe h₀ h₁) ν (gap δ) where
  first := tip δ (Or.inl rfl)
  second := tip δ (Or.inr rfl)
  positive := gap_pos h₀ h₁
  opposite := by
    rw [collar_normal_tip h₀ h₁ _ v hR, collar_normal_tip h₀ h₁ _ v hR]
    simp
  across := by
    rw [lobe_boundaryMap_tip, lobe_boundaryMap_tip, collar_normal_tip h₀ h₁ _ v hR,
      one_smul, ← map_neg, ← map_smul, ← map_add, tipImage_lower]
  exterior s hs := by
    rw [lobe_boundaryMap_tip, collar_normal_tip h₀ h₁ _ v hR, one_smul, ← map_neg, ← map_smul,
      ← map_add]
    have point : tipImage δ 1 + s • -Complex.I =
        ⟨-(modulus δ * Real.cos δ), modulus δ * Real.sin δ - s⟩ := by
      apply Complex.ext <;> simp [tipImage]
      ring
    rw [point]
    apply chord_notMem h₀ h₁
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, show gap δ = 2 * (modulus δ * Real.sin δ) from rfl]

/-- No normal tube of the lobe is injective at a radius above the gap,
for any choice of unit normal. -/
theorem lobe_tame_radius_le {r : ℝ} (tame : (lobe h₀ h₁).IsTameBoundary r) : r ≤ gap δ := by
  obtain ⟨_, n, _, inj⟩ := tame
  by_contra! big
  have g := gap_pos h₀ h₁
  have lower : (lobe h₀ h₁).boundaryMap (tip δ (Or.inr rfl)) =
      (lobe h₀ h₁).boundaryMap (tip δ (Or.inl rfl)) + gap δ • -plane Complex.I := by
    rw [lobe_boundaryMap_tip, lobe_boundaryMap_tip, ← map_neg, ← map_smul, ← map_add,
      tipImage_lower]
  have base : WorkingCollar.normalTube (lobe h₀ h₁).toImmersedRegion n (tip δ (Or.inr rfl), 0) =
      (lobe h₀ h₁).boundaryMap (tip δ (Or.inr rfl)) := by
    change _ + (0 : ℝ) • _ = _
    rw [zero_smul, add_zero]
    rfl
  rcases normal_tip_vertical h₀.le h₁ (Or.inl rfl) n with h | h
  · have eq : WorkingCollar.normalTube (lobe h₀ h₁).toImmersedRegion n (tip δ (Or.inl rfl), -gap δ) =
        WorkingCollar.normalTube (lobe h₀ h₁).toImmersedRegion n (tip δ (Or.inr rfl), 0) := by
      rw [base, lower]
      change _ + (-gap δ) • n.map _ = _
      rw [h, neg_smul, smul_neg]
      rfl
    have same := inj ⟨mem_univ _, by linarith, by linarith⟩ ⟨mem_univ _, by linarith, by linarith⟩ eq
    exact g.ne' (neg_eq_zero.mp (congrArg Prod.snd same))
  · have eq : WorkingCollar.normalTube (lobe h₀ h₁).toImmersedRegion n (tip δ (Or.inl rfl), gap δ) =
        WorkingCollar.normalTube (lobe h₀ h₁).toImmersedRegion n (tip δ (Or.inr rfl), 0) := by
      rw [base, lower]
      change _ + gap δ • n.map _ = _
      rw [h]
      rfl
    have same := inj ⟨mem_univ _, by linarith, by linarith⟩ ⟨mem_univ _, by linarith, by linarith⟩ eq
    exact g.ne' (congrArg Prod.snd same)

include h₀ h₁ in
theorem one_le_rate : 1 ≤ rate δ := by
  rw [rate, le_div_iff₀ (cos_pos h₀.le h₁)]
  linarith [Real.cos_le_one δ, Real.two_le_pi]

/-- The round ball of radius `1/2` about the image of the center lies in
the lobe. A smaller concentric ball can serve as the hole of an annulus. -/
theorem hole_subset : closedBall (plane 1) (1/2) ⊆ (lobe h₀ h₁).image := by
  intro y hy
  rw [lobe, mem_disk_image]
  have near : ‖plane.symm y - 1‖ ≤ 1/2 := by
    have h := mem_closedBall.mp hy
    rwa [← plane.apply_symm_apply y, LinearIsometryEquiv.dist_map, dist_eq_norm] at h
  have log := Complex.norm_log_one_add_half_le_self near
  rw [add_sub_cancel] at log
  have ne : plane.symm y ≠ 0 := by
    intro zero
    rw [zero] at near
    norm_num at near
  have b := one_le_rate h₀ h₁
  refine ⟨Complex.log (plane.symm y) / rate δ, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      div_le_one (by linarith)]
    linarith
  · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by linarith)), Complex.exp_log ne]

/-- The sites behind the two facing boundary points are at distance
above `1/2` from that ball. -/
theorem hole_dist_tip_site {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {ν : (lobe h₀ h₁).toImmersedRegion.UnitNormal} {R : ℝ}
    (v : (lobe h₀ h₁).toImmersedRegion.InnerNormalCollar ν R) (hR : 0 < R) (t : ℝ)
    {y : Ambient 2} (hy : y ∈ closedBall (plane 1) (1/2)) :
    1/2 < dist y ((lobe h₀ h₁).boundaryMap (tip δ hσ) - t • ν.map (tip δ hσ)) := by
  have near : ‖plane.symm y - 1‖ ≤ 1/2 := by
    have h := mem_closedBall.mp hy
    rwa [← plane.apply_symm_apply y, LinearIsometryEquiv.dist_map, dist_eq_norm] at h
  have real : 1/2 ≤ (plane.symm y).re := by
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans near)).1
    rw [Complex.sub_re, Complex.one_re] at h
    linarith
  rw [lobe_boundaryMap_tip, collar_normal_tip h₀ h₁ hσ v hR, ← map_smul, ← map_neg, ← map_smul,
    ← map_sub, ← plane.apply_symm_apply y, LinearIsometryEquiv.dist_map, dist_eq_norm]
  refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
  have value : (plane.symm y - (tipImage δ σ - t • -(σ • Complex.I))).re =
      (plane.symm y).re + modulus δ * Real.cos δ := by
    simp only [tipImage, Complex.sub_re, Complex.smul_re, Complex.neg_re, Complex.I_re, smul_zero,
      neg_zero, sub_zero]
    ring
  have positive := mul_pos (modulus_pos (δ := δ)) (cos_pos h₀.le h₁)
  rw [value, abs_of_pos (by linarith)]
  linarith

end Lobe

end ExtendibilityPaper.SectionNine.ExteriorGap
