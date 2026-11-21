import ExtendibilityPaper.Geometry.NearestPointDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A radial collar at a quadratically vanishing sphere

Pure analysis, no geometry. Let `g ≥ 0` be `C∞` on an open neighbourhood `U` of the round
sphere `‖v‖ = R` of a finite dimensional inner product space, vanish on that sphere, and
dominate the square of `‖v‖² - R²` near every point of it, with a constant that may
depend on the point:

  `(‖v‖² - R²)² ≤ C(v₀) · g v`  for `v` near `v₀`.

Then with `P v = Dg(v)·v` the radial derivative:

* `P = 0` on the sphere and `DP(v₀)·v₀ ≥ 2R⁴/C(v₀) > 0` there (a second-order Taylor
  argument on the ray through `v₀`);
* by compactness there is `η > 0` such that on the whole closed annulus `|‖v‖ - R| ≤ η`
  the function `g` is smooth and `DP(v)·v > 0`;
* consequently `P < 0` on the inner half `R - η ≤ ‖v‖ < R` and `P > 0` on the outer half
  `R < ‖v‖ ≤ R + η`: `g` strictly increases along every ray when leaving the sphere, on
  either side, with one uniform width.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.Seed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial derivative `Dg(v)·v`. -/
def radialDeriv (g : E → ℝ) (v : E) : ℝ := fderiv ℝ g v v

theorem contDiffOn_radialDeriv {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (radialDeriv g) U :=
  (hg.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_id

/-- Differentiating along the scaling of a fixed vector. -/
theorem hasDerivAt_comp_smul {f : E → ℝ} {v : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t • v)) :
    HasDerivAt (fun r : ℝ => f (r • v)) (fderiv ℝ f (t • v) v) t := by
  have h1 : HasDerivAt (fun r : ℝ => r • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  exact hf.hasFDerivAt.comp_hasDerivAt t h1

/-- Along a ray, the derivative of `g` is the radial derivative divided by the scale. -/
theorem hasDerivAt_ray {g : E → ℝ} {v : E} {t : ℝ} (ht : t ≠ 0)
    (hf : DifferentiableAt ℝ g (t • v)) :
    HasDerivAt (fun r : ℝ => g (r • v)) (radialDeriv g (t • v) / t) t := by
  have h := hasDerivAt_comp_smul hf
  have he : radialDeriv g (t • v) / t = fderiv ℝ g (t • v) v := by
    unfold radialDeriv
    rw [map_smul, smul_eq_mul, mul_div_cancel_left₀ _ ht]
  rw [he]
  exact h

/-- A nonnegative function has vanishing differential at a zero. -/
theorem fderiv_eq_zero_of_nonneg {g : E → ℝ} (hnonneg : ∀ v, 0 ≤ g v) {v₀ : E}
    (hzero : g v₀ = 0) : fderiv ℝ g v₀ = 0 :=
  IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun v => by rw [hzero]; exact hnonneg v)

theorem radialDeriv_eq_zero_of_nonneg {g : E → ℝ} (hnonneg : ∀ v, 0 ≤ g v) {v₀ : E}
    (hzero : g v₀ = 0) : radialDeriv g v₀ = 0 := by
  unfold radialDeriv
  rw [fderiv_eq_zero_of_nonneg hnonneg hzero]
  rfl

/-- **Second radial derivative at the sphere.** A quadratic lower bound near a zero on the
sphere of radius `R` forces `DP(v₀)·v₀ ≥ 2R⁴/C`. -/
theorem two_mul_le_fderiv_radialDeriv {g : E → ℝ} {U : Set E} {R : ℝ}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hnonneg : ∀ v, 0 ≤ g v) {v₀ : E}
    (hv₀ : ‖v₀‖ = R) (hv₀U : v₀ ∈ U) (hzero : g v₀ = 0) {C : ℝ} (hC : 0 < C)
    (hquad : ∀ᶠ v in 𝓝 v₀, (‖v‖^2 - R^2)^2 ≤ C * g v) :
    2 * (R^4 / C) ≤ fderiv ℝ (radialDeriv g) v₀ v₀ := by
  set c := R^4 / C with hc
  by_contra hlt
  rw [not_le] at hlt
  set μ := fderiv ℝ (radialDeriv g) v₀ v₀ with hμ
  have hP := contDiffOn_radialDeriv hU hg
  have hcont : Tendsto (fun r : ℝ => r • v₀) (𝓝 1) (𝓝 v₀) := by
    have h : Continuous (fun r : ℝ => r • v₀) := continuous_id.smul continuous_const
    simpa using h.tendsto 1
  have hUev : ∀ᶠ r in 𝓝 (1:ℝ), r • v₀ ∈ U := hcont.eventually (hU.mem_nhds hv₀U)
  have hquadev : ∀ᶠ r in 𝓝 (1:ℝ), (‖r • v₀‖^2 - R^2)^2 ≤ C * g (r • v₀) :=
    hcont.eventually hquad
  have hposev : ∀ᶠ r in 𝓝 (1:ℝ), (0:ℝ) < r := lt_mem_nhds one_pos
  have hP0 : radialDeriv g v₀ = 0 := radialDeriv_eq_zero_of_nonneg hnonneg hzero
  have hψ : HasDerivAt (fun r : ℝ => radialDeriv g (r • v₀)) μ 1 := by
    have hd : DifferentiableAt ℝ (radialDeriv g) ((1:ℝ) • v₀) := by
      rw [one_smul]
      exact (hP.contDiffAt (hU.mem_nhds hv₀U)).differentiableAt (by simp)
    have h := hasDerivAt_comp_smul hd
    rw [one_smul] at h
    exact h
  have hξ : HasDerivAt (fun r : ℝ => radialDeriv g (r • v₀) / r - 2 * c * (r - 1))
      (μ - 2 * c) 1 := by
    have h1 := hψ.div (hasDerivAt_id' (1:ℝ)) one_ne_zero
    have h2 := ((hasDerivAt_id' (1:ℝ)).sub_const 1).const_mul (2 * c)
    have h3 := h1.sub h2
    have he : (μ * 1 - radialDeriv g ((1:ℝ) • v₀) * 1) / 1 ^ 2 - 2 * c * 1 = μ - 2 * c := by
      rw [one_smul, hP0]; ring
    rw [he] at h3
    exact h3
  have hslope : ∀ᶠ r in 𝓝 (1:ℝ), r ≠ 1 →
      slope (fun r : ℝ => radialDeriv g (r • v₀) / r - 2 * c * (r - 1)) 1 r < 0 := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hξ).eventually (Iio_mem_nhds (sub_neg.mpr hlt))
    exact eventually_nhdsWithin_iff.mp h
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp
    (((hUev.and hquadev).and hposev).and hslope)
  set r₁ : ℝ := 1 + ε/2 with hr₁
  have hnear : ∀ r ∈ Icc 1 r₁, dist r 1 < ε := by
    intro r hr
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2]
  let φ : ℝ → ℝ := fun r => g (r • v₀) - c * (r - 1)^2
  let ξ : ℝ → ℝ := fun r => radialDeriv g (r • v₀) / r - 2 * c * (r - 1)
  have hφ : ∀ r ∈ Icc 1 r₁, HasDerivAt φ (ξ r) r := by
    intro r hr
    obtain ⟨⟨⟨hrU, _⟩, hrpos⟩, _⟩ := hall (hnear r hr)
    have hd : DifferentiableAt ℝ g (r • v₀) :=
      (hg.contDiffAt (hU.mem_nhds hrU)).differentiableAt (by simp)
    have h1 := hasDerivAt_ray hrpos.ne' hd
    have h2 := (((hasDerivAt_id' r).sub_const 1).pow 2).const_mul c
    have h3 := h1.sub h2
    have he : radialDeriv g (r • v₀) / r - c * (((2:ℕ):ℝ) * (r - 1) ^ (2 - 1) * 1) = ξ r := by
      change _ = radialDeriv g (r • v₀) / r - 2 * c * (r - 1)
      norm_num
      ring
    exact he ▸ h3
  have hr₁gt : (1:ℝ) < r₁ := by rw [hr₁]; linarith
  obtain ⟨r', hr', hmvt⟩ := exists_hasDerivAt_eq_slope φ ξ hr₁gt
    (fun r hr => (hφ r hr).continuousAt.continuousWithinAt)
    (fun r hr => hφ r (Ioo_subset_Icc_self hr))
  have hξneg : ξ r' < 0 := by
    obtain ⟨_, hsl⟩ := hall (hnear r' (Ioo_subset_Icc_self hr'))
    have h := hsl hr'.1.ne'
    rw [slope_def_field] at h
    have hξ1 : radialDeriv g ((1:ℝ) • v₀) / 1 - 2 * c * (1 - 1) = 0 := by
      rw [one_smul, hP0]; ring
    rw [hξ1, sub_zero] at h
    have hpos : 0 < r' - 1 := by linarith [hr'.1]
    by_contra hnn
    rw [not_lt] at hnn
    exact absurd h (not_lt.mpr (div_nonneg hnn hpos.le))
  have hφ1 : φ 1 = 0 := by
    change g ((1:ℝ) • v₀) - c * (1 - 1)^2 = 0
    rw [one_smul, hzero]; ring
  have hφneg : φ r₁ < 0 := by
    rw [hφ1, sub_zero] at hmvt
    have hpos : 0 < r₁ - 1 := by linarith
    have : φ r₁ = ξ r' * (r₁ - 1) := by rw [hmvt]; field_simp
    rw [this]
    exact mul_neg_of_neg_of_pos hξneg hpos
  have hφnn : 0 ≤ φ r₁ := by
    obtain ⟨⟨⟨_, hq⟩, hrpos⟩, _⟩ := hall (hnear r₁ ⟨hr₁gt.le, le_rfl⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, hv₀] at hq
    change 0 ≤ g (r₁ • v₀) - c * (r₁ - 1)^2
    have h1 : (r₁ - 1)^2 ≤ (r₁ - 1)^2 * (r₁ + 1)^2 :=
      le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    have h2 : (r₁ * R)^2 - R^2 = R^2 * ((r₁ - 1) * (r₁ + 1)) := by ring
    rw [h2] at hq
    have h3 : R^4 * (r₁ - 1)^2 ≤ C * g (r₁ • v₀) := by
      calc R^4 * (r₁ - 1)^2 ≤ R^4 * ((r₁ - 1)^2 * (r₁ + 1)^2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (R^2 * ((r₁ - 1) * (r₁ + 1)))^2 := by ring
        _ ≤ _ := hq
    have h4 : c * (r₁ - 1)^2 ≤ g (r₁ • v₀) := by
      rw [hc, div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm (g _) C]
      exact h3
    linarith
  exact absurd hφneg (not_lt.mpr hφnn)

variable [FiniteDimensional ℝ E]

/-- **The uniform radial collar.** -/
theorem exists_radial_collar {g : E → ℝ} {U : Set E} {R : ℝ} (hR : 0 < R) (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hsub : sphere (0:E) R ⊆ U)
    (hnonneg : ∀ v, 0 ≤ g v) (hzero : ∀ v ∈ sphere (0:E) R, g v = 0)
    (hquad : ∀ v₀ ∈ sphere (0:E) R, ∃ C > 0, ∀ᶠ v in 𝓝 v₀, (‖v‖^2 - R^2)^2 ≤ C * g v) :
    ∃ η > 0, η < R ∧ (∀ v : E, |‖v‖ - R| ≤ η → v ∈ U) ∧
      (∀ v : E, |‖v‖ - R| ≤ η → 0 < fderiv ℝ (radialDeriv g) v v) ∧
      (∀ v : E, R - η ≤ ‖v‖ → ‖v‖ < R → radialDeriv g v < 0) ∧
      (∀ v : E, R < ‖v‖ → ‖v‖ ≤ R + η → 0 < radialDeriv g v) := by
  have hP := contDiffOn_radialDeriv hU hg
  have hμcont : ContinuousOn (fun v => fderiv ℝ (radialDeriv g) v v) U :=
    ((hP.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_id).continuousOn
  have hWopen : IsOpen (U ∩ (fun v => fderiv ℝ (radialDeriv g) v v) ⁻¹' Ioi 0) :=
    hμcont.isOpen_inter_preimage hU isOpen_Ioi
  have hSW : sphere (0:E) R ⊆ U ∩ (fun v => fderiv ℝ (radialDeriv g) v v) ⁻¹' Ioi 0 := by
    intro v hv
    obtain ⟨C, hC, hq⟩ := hquad v hv
    have h := two_mul_le_fderiv_radialDeriv hU hg hnonneg (mem_sphere_zero_iff_norm.mp hv)
      (hsub hv) (hzero v hv) hC hq
    refine ⟨hsub hv, ?_⟩
    change 0 < fderiv ℝ (radialDeriv g) v v
    have : 0 < 2 * (R^4 / C) := by positivity
    linarith
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_sphere (0:E) R).exists_thickening_subset_open hWopen hSW
  have hη : 0 < min δ R / 2 := by positivity
  have hηR : min δ R / 2 < R := by
    have := min_le_right δ R
    linarith
  have hηδ : min δ R / 2 < δ := by
    have := min_le_left δ R
    linarith
  -- every point of the closed annulus lies in the good open set
  have hann : ∀ v : E, |‖v‖ - R| ≤ min δ R / 2 →
      v ∈ U ∩ (fun v => fderiv ℝ (radialDeriv g) v v) ⁻¹' Ioi 0 := by
    intro v hv
    have hvpos : 0 < ‖v‖ := by
      have := (abs_le.mp hv).1
      linarith
    apply hthick
    rw [mem_thickening_iff]
    refine ⟨(R / ‖v‖) • v, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hvpos),
        div_mul_cancel₀ _ hvpos.ne']
    · have he : v - (R / ‖v‖) • v = ((‖v‖ - R) / ‖v‖) • v := by
        rw [sub_div, div_self hvpos.ne', sub_smul, one_smul]
      rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hvpos,
        div_mul_cancel₀ _ hvpos.ne']
      linarith
  have hzeroP : ∀ w : E, ‖w‖ = R → radialDeriv g w = 0 := fun w hw =>
    radialDeriv_eq_zero_of_nonneg hnonneg (hzero w (mem_sphere_zero_iff_norm.mpr hw))
  -- derivative of the radial derivative along a ray inside the annulus
  have hray : ∀ (v : E) (r : ℝ), 0 < r → |‖r • v‖ - R| ≤ min δ R / 2 →
      HasDerivAt (fun r : ℝ => radialDeriv g (r • v)) (fderiv ℝ (radialDeriv g) (r • v) v) r ∧
        0 < fderiv ℝ (radialDeriv g) (r • v) v := by
    intro v r hr hrv
    obtain ⟨hrU, hrpos⟩ := hann (r • v) hrv
    have hd : DifferentiableAt ℝ (radialDeriv g) (r • v) :=
      (hP.contDiffAt (hU.mem_nhds hrU)).differentiableAt (by simp)
    refine ⟨hasDerivAt_comp_smul hd, ?_⟩
    have h : 0 < r * fderiv ℝ (radialDeriv g) (r • v) v := by
      have := hrpos
      change 0 < fderiv ℝ (radialDeriv g) (r • v) (r • v) at this
      rwa [map_smul, smul_eq_mul] at this
    exact (mul_pos_iff_of_pos_left hr).mp h
  refine ⟨min δ R / 2, hη, hηR, fun v hv => (hann v hv).1, fun v hv => (hann v hv).2, ?_, ?_⟩
  · intro v hlow hlt
    have hvpos : 0 < ‖v‖ := by linarith
    set Λ := R / ‖v‖ with hΛ
    have hΛ1 : 1 < Λ := (one_lt_div hvpos).mpr hlt
    have hin : ∀ r ∈ Icc 1 Λ, 0 < r ∧ |‖r • v‖ - R| ≤ min δ R / 2 := by
      intro r hr
      have hrpos : 0 < r := by linarith [hr.1]
      refine ⟨hrpos, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, abs_le]
      have h1 : ‖v‖ ≤ r * ‖v‖ := le_mul_of_one_le_left hvpos.le hr.1
      have h2 : r * ‖v‖ ≤ R := by
        have := mul_le_mul_of_nonneg_right hr.2 hvpos.le
        rwa [hΛ, div_mul_cancel₀ _ hvpos.ne'] at this
      constructor <;> linarith
    obtain ⟨r', hr', hmvt⟩ := exists_hasDerivAt_eq_slope
      (fun r : ℝ => radialDeriv g (r • v)) (fun r => fderiv ℝ (radialDeriv g) (r • v) v) hΛ1
      (fun r hr => (hray v r (hin r hr).1 (hin r hr).2).1.continuousAt.continuousWithinAt)
      (fun r hr => (hray v r (hin r (Ioo_subset_Icc_self hr)).1
        (hin r (Ioo_subset_Icc_self hr)).2).1)
    have hpos := (hray v r' (hin r' (Ioo_subset_Icc_self hr')).1
      (hin r' (Ioo_subset_Icc_self hr')).2).2
    rw [hmvt] at hpos
    have hΛv : radialDeriv g (Λ • v) = 0 := by
      apply hzeroP
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hΛ, div_mul_cancel₀ _ hvpos.ne']
    simp only [hΛv, one_smul, zero_sub] at hpos
    have hden : 0 < Λ - 1 := by linarith
    have := (div_pos_iff_of_pos_right hden).mp hpos
    linarith
  · intro v hgt hup
    have hvpos : 0 < ‖v‖ := by linarith
    set Λ := R / ‖v‖ with hΛ
    have hΛpos : 0 < Λ := div_pos hR hvpos
    have hΛ1 : Λ < 1 := (div_lt_one hvpos).mpr hgt
    have hin : ∀ r ∈ Icc Λ 1, 0 < r ∧ |‖r • v‖ - R| ≤ min δ R / 2 := by
      intro r hr
      have hrpos : 0 < r := by linarith [hr.1]
      refine ⟨hrpos, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, abs_le]
      have h1 : r * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left hvpos.le hr.2
      have h2 : R ≤ r * ‖v‖ := by
        have := mul_le_mul_of_nonneg_right hr.1 hvpos.le
        rwa [hΛ, div_mul_cancel₀ _ hvpos.ne'] at this
      constructor <;> linarith
    obtain ⟨r', hr', hmvt⟩ := exists_hasDerivAt_eq_slope
      (fun r : ℝ => radialDeriv g (r • v)) (fun r => fderiv ℝ (radialDeriv g) (r • v) v) hΛ1
      (fun r hr => (hray v r (hin r hr).1 (hin r hr).2).1.continuousAt.continuousWithinAt)
      (fun r hr => (hray v r (hin r (Ioo_subset_Icc_self hr)).1
        (hin r (Ioo_subset_Icc_self hr)).2).1)
    have hpos := (hray v r' (hin r' (Ioo_subset_Icc_self hr')).1
      (hin r' (Ioo_subset_Icc_self hr')).2).2
    rw [hmvt] at hpos
    have hΛv : radialDeriv g (Λ • v) = 0 := by
      apply hzeroP
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hΛpos, hΛ, div_mul_cancel₀ _ hvpos.ne']
    simp only [hΛv, one_smul, sub_zero] at hpos
    have hden : 0 < 1 - Λ := by linarith
    exact (div_pos_iff_of_pos_right hden).mp hpos

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.Seed
