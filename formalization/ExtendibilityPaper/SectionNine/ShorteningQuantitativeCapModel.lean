import ExtendibilityPaper.SectionNine.ShorteningQuantitativeCapProfile
import ExtendibilityPaper.SectionNine.ShorteningBentChart
import ExtendibilityPaper.Geometry.SmoothRegularLevelReach
import ExtendibilityPaper.Geometry.SmoothLevelHypersurface

/-!
# The straight capped cylinder with explicit gradient and Hessian bounds

The defining function `model d ρ z = ‖transverse z‖² - capProfile ρ (z 0)` is
smooth, its gradient is the explicit vector
`2 • transverse z + (ρ * ramp (z 0/ρ) / 6) • e₀`, its derivative is globally
`2`-Lipschitz, and on the zero level the gradient has norm at least `ρ/6`.
The project's regular-level theorems then give injective normal offsets on
the strip of radius `ρ/48` and the bound `48/ρ` for the derivative of the
actual unit normal. No reach or tube is assumed.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff NNReal RealInnerProductSpace

namespace ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap
open ExtendibilityPaper.Geometry

/-- Squared radius of the capped cylinder at axial position `u`; scale `ρ`. -/
def capProfile (ρ u : ℝ) : ℝ := ρ^2 * (1 - lift (u/ρ) / 6)

/-- Defining function: negative inside the capped cylinder
`‖transverse z‖² ≤ capProfile ρ (z 0)`. -/
def model (d : ℕ) (ρ : ℝ) (z : Hairpin.Ambient d) : ℝ :=
  ‖Hairpin.transverse d z‖^2 - capProfile ρ (z 0)

theorem capProfile_contDiff (ρ : ℝ) : ContDiff ℝ ∞ (capProfile ρ) :=
  contDiff_const.mul
    (contDiff_const.sub ((lift_contDiff.comp (contDiff_id.div_const ρ)).div_const 6))

theorem capProfile_cylinder {ρ u : ℝ} (hρ : 0 < ρ) (hu : u ≤ -ρ) : capProfile ρ u = ρ^2 := by
  have h : u/ρ ≤ -1 := (div_le_iff₀ hρ).mpr (by linarith)
  rw [capProfile, lift_zero h]
  ring

theorem capProfile_le {ρ : ℝ} (u : ℝ) : capProfile ρ u ≤ ρ^2 := by
  have h := mul_nonneg (sq_nonneg ρ) (lift_nonneg (u/ρ))
  rw [capProfile]
  linarith

theorem capProfile_neg {ρ u : ℝ} (hρ : 0 < ρ) (hu : 8*ρ < u) : capProfile ρ u < 0 := by
  have h : 8 < u/ρ := (lt_div_iff₀ hρ).mpr hu
  have hl := lift_ge (u := u/ρ) (by linarith)
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- On the non-flat side `u ≤ 2ρ` the squared radius is at least `ρ²/2`. -/
theorem capProfile_ge_half {ρ u : ℝ} (hu : u/ρ ≤ 2) : ρ^2/2 ≤ capProfile ρ u := by
  have h := mul_le_mul_of_nonneg_left (lift_le hu) (sq_nonneg ρ)
  rw [capProfile]
  linarith

theorem capProfile_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    HasDerivAt (capProfile ρ) (-(ρ * ramp (u/ρ) / 6)) u := by
  have h1 : HasDerivAt (fun u : ℝ => u/ρ) (1/ρ) u := (hasDerivAt_id u).div_const ρ
  have h2 : HasDerivAt (fun u : ℝ => lift (u/ρ)) (ramp (u/ρ) * (1/ρ)) u :=
    HasDerivAt.comp (h₂ := lift) u (lift_hasDerivAt (u/ρ)) h1
  have h3 : HasDerivAt (capProfile ρ) (ρ^2 * -(ramp (u/ρ) * (1/ρ) / 6)) u :=
    ((h2.div_const 6).const_sub 1).const_mul (ρ^2)
  convert h3 using 1
  field_simp

theorem model_contDiff (d : ℕ) (ρ : ℝ) : ContDiff ℝ ∞ (model d ρ) := by
  have ht : ContDiff ℝ ∞ (Hairpin.transverse d) := by
    unfold Hairpin.transverse Hairpin.plane
    fun_prop
  exact ((contDiff_norm_sq ℝ).comp ht).sub
    ((capProfile_contDiff ρ).comp (f := fun z : Hairpin.Ambient d => z 0) (by fun_prop))

/-- The explicit gradient vector of the model. -/
def modelGradient (d : ℕ) (ρ : ℝ) (z : Hairpin.Ambient d) : Hairpin.Ambient d :=
  (2:ℝ) • Hairpin.transverse d z +
    (ρ * ramp (z 0/ρ) / 6) • EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ)

theorem transverse_sub (d : ℕ) (a b : Hairpin.Ambient d) :
    Hairpin.transverse d (a - b) = Hairpin.transverse d a - Hairpin.transverse d b := by
  simp only [Hairpin.transverse, Hairpin.plane, PiLp.sub_apply, sub_smul, zero_smul, add_zero]
  abel

theorem transverse_apply_zero (d : ℕ) (a : Hairpin.Ambient d) :
    Hairpin.transverse d a 0 = 0 := by
  simp [Hairpin.transverse]

/-- The transverse and axial parts are orthogonal. -/
theorem norm_sq_transverse_add_axis (d : ℕ) (w : Hairpin.Ambient d) (c : ℝ) :
    ‖(2:ℝ) • Hairpin.transverse d w + c • EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ)‖^2 =
      4 * ‖Hairpin.transverse d w‖^2 + c^2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_right, transverse_apply_zero]
  simp only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, mul_pow, sq_abs]
  norm_num

theorem model_hasFDerivAt (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (z : Hairpin.Ambient d) :
    HasFDerivAt (model d ρ)
      (InnerProductSpace.toDual ℝ (Hairpin.Ambient d) (modelGradient d ρ z) :
        Hairpin.Ambient d →L[ℝ] ℝ) z := by
  have hfun : model d ρ =
      fun z : Hairpin.Ambient d => ‖z‖^2 - (z 0)^2 - capProfile ρ (z 0) := by
    funext z
    have h := Hairpin.norm_axial_split d z
    rw [model]
    linarith
  let P : Hairpin.Ambient d →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (d+2))
  have hP : HasFDerivAt (fun z : Hairpin.Ambient d => z 0) P z := P.hasFDerivAt
  have h1 : HasFDerivAt (fun z : Hairpin.Ambient d => ‖z‖^2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 : HasFDerivAt (fun z : Hairpin.Ambient d => (z 0)^2) ((2 * z 0) • P) z := by
    have h := hP.mul hP
    convert h using 1
    · funext y
      simp only [Pi.mul_apply]
      ring
    · ext v
      simp
      ring
  have h3 : HasFDerivAt (fun z : Hairpin.Ambient d => capProfile ρ (z 0))
      ((-(ρ * ramp (z 0/ρ) / 6)) • P) z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := capProfile ρ) (f := fun z : Hairpin.Ambient d => z 0)
      z (capProfile_hasDerivAt hρ (z 0)) hP
  have h := (h1.sub h2).sub h3
  rw [hfun]
  convert h using 1
  ext v
  simp only [modelGradient, Hairpin.transverse, Hairpin.plane, InnerProductSpace.toDual_apply_apply,
    inner_add_left, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
    sub_apply, smul_apply, innerSL_apply_apply, P, smul_eq_mul, nsmul_eq_mul]
  simp
  ring

theorem model_fderiv (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (z : Hairpin.Ambient d) :
    fderiv ℝ (model d ρ) z =
      InnerProductSpace.toDual ℝ (Hairpin.Ambient d) (modelGradient d ρ z) :=
  (model_hasFDerivAt d hρ z).fderiv

theorem norm_model_fderiv (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (z : Hairpin.Ambient d) :
    ‖fderiv ℝ (model d ρ) z‖ = ‖modelGradient d ρ z‖ := by
  rw [model_fderiv d hρ z, LinearIsometryEquiv.norm_map]

/-- explicit gradient -/
theorem model_gradient (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (z : Hairpin.Ambient d) :
    SmoothLevel.scalarGradient (model d ρ) z =
      (2:ℝ) • Hairpin.transverse d z +
        (ρ * ramp (z 0/ρ) / 6) • EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) := by
  rw [SmoothLevel.scalarGradient, model_fderiv d hρ z, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- Explicit squared norm of the gradient. -/
theorem norm_sq_model_fderiv (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (z : Hairpin.Ambient d) :
    ‖fderiv ℝ (model d ρ) z‖^2 =
      4 * ‖Hairpin.transverse d z‖^2 + (ρ * ramp (z 0/ρ) / 6)^2 := by
  rw [norm_model_fderiv d hρ z, modelGradient, norm_sq_transverse_add_axis]

theorem model_fderiv_lipschitz (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith 2 (fderiv ℝ (model d ρ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  rw [model_fderiv d hρ z, model_fderiv d hρ z', LinearIsometryEquiv.dist_map,
    dist_eq_norm, dist_eq_norm]
  have hdiff : modelGradient d ρ z - modelGradient d ρ z' =
      (2:ℝ) • Hairpin.transverse d (z - z') +
        (ρ * ramp (z 0/ρ) / 6 - ρ * ramp (z' 0/ρ) / 6) •
          EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) := by
    rw [transverse_sub, modelGradient, modelGradient]
    module
  have hr := ramp_lipschitz.dist_le_mul (z 0/ρ) (z' 0/ρ)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← sub_div, abs_div,
    abs_of_pos hρ] at hr
  have hc : |ρ * ramp (z 0/ρ) / 6 - ρ * ramp (z' 0/ρ) / 6| ≤ |z 0 - z' 0| / 6 := by
    have he : ρ * ramp (z 0/ρ) / 6 - ρ * ramp (z' 0/ρ) / 6 =
        ρ/6 * (ramp (z 0/ρ) - ramp (z' 0/ρ)) := by ring
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < ρ/6)]
    calc ρ/6 * |ramp (z 0/ρ) - ramp (z' 0/ρ)| ≤ ρ/6 * (|z 0 - z' 0| / ρ) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = |z 0 - z' 0| / 6 := by field_simp
  have hc2 : (ρ * ramp (z 0/ρ) / 6 - ρ * ramp (z' 0/ρ) / 6)^2 ≤ (z 0 - z' 0)^2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs, div_pow, sq_abs] at h1
    nlinarith [sq_nonneg (z 0 - z' 0)]
  have hsplit := Hairpin.norm_axial_split d (z - z')
  rw [PiLp.sub_apply] at hsplit
  have hsq : ‖modelGradient d ρ z - modelGradient d ρ z'‖^2 ≤ (2 * ‖z - z'‖)^2 := by
    rw [hdiff, norm_sq_transverse_add_axis]
    nlinarith [sq_nonneg (z 0 - z' 0)]
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  rw [h2]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem model_grad_lower (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {z : Hairpin.Ambient d}
    (hz : model d ρ z = 0) : ρ/6 ≤ ‖fderiv ℝ (model d ρ) z‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [norm_sq_model_fderiv d hρ z]
  have hlevel : ‖Hairpin.transverse d z‖^2 = capProfile ρ (z 0) := by
    rw [model] at hz
    linarith
  rcases le_total (z 0/ρ) 2 with h | h
  · have hhalf := capProfile_ge_half (ρ := ρ) h
    nlinarith [sq_nonneg (ρ * ramp (z 0/ρ) / 6), sq_nonneg ρ]
  · rw [ramp_one h]
    nlinarith [sq_nonneg ‖Hairpin.transverse d z‖]

theorem model_grad_pos (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {z : Hairpin.Ambient d}
    (hz : model d ρ z = 0) : 0 < ‖fderiv ℝ (model d ρ) z‖ :=
  lt_of_lt_of_le (by positivity) (model_grad_lower d hρ hz)

theorem model_offset_injOn (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    Set.InjOn (fun p : Hairpin.Ambient d × ℝ => p.1 + p.2 • SmoothLevel.normal (model d ρ) p.1)
      ({z | model d ρ z = 0} ×ˢ Set.Ioo (-(ρ/48)) (ρ/48)) := by
  have h := SmoothLevel.regularLevel_normalOffset_injOn (f := model d ρ) (L := 2) (m := ρ/6)
    (a := 0) ((model_contDiff d ρ).differentiable (by simp)) (model_fderiv_lipschitz d hρ)
    (by positivity) (by norm_num) (fun x hx => model_grad_lower d hρ hx)
  have he : ρ/6/(4*((2 : ℝ≥0) : ℝ)) = ρ/48 := by
    push_cast
    ring
  rwa [he] at h

theorem model_normal_fderiv (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {z : Hairpin.Ambient d}
    (hz : model d ρ z = 0) :
    ‖fderiv ℝ (SmoothLevel.normal (model d ρ)) z‖ ≤ 48/ρ := by
  let U : Set (Hairpin.Ambient d) := {x | ρ/12 < ‖fderiv ℝ (model d ρ) x‖}
  have hU : IsOpen U := isOpen_lt continuous_const
    ((model_contDiff d ρ).continuous_fderiv (by simp)).norm
  have hzU : z ∈ U := lt_of_lt_of_le (by linarith : ρ/12 < ρ/6) (model_grad_lower d hρ hz)
  have h := SmoothLevel.norm_fderiv_normal_le (f := model d ρ) (U := U) (K := 2) (a := ρ/12)
    (by positivity) (fun x hx => le_of_lt hx) (model_fderiv_lipschitz d hρ).lipschitzOnWith
    hU hzU
  have he : 2*((2 : ℝ≥0) : ℝ)/(ρ/12) = 48/ρ := by
    push_cast
    field_simp
    ring
  rwa [he] at h

theorem model_normal_differentiableAt (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {z : Hairpin.Ambient d}
    (hz : model d ρ z = 0) :
    DifferentiableAt ℝ (SmoothLevel.normal (model d ρ)) z :=
  (SmoothLevel.contDiffAt_normal (model_contDiff d ρ) (model_grad_pos d hρ hz)).differentiableAt
    (by simp)

/-- The normal at a level point is the normalised explicit gradient. -/
theorem model_normal_eq (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (z : Hairpin.Ambient d) :
    SmoothLevel.normal (model d ρ) z = ‖fderiv ℝ (model d ρ) z‖⁻¹ •
      ((2:ℝ) • Hairpin.transverse d z +
        (ρ * ramp (z 0/ρ) / 6) • EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ)) := by
  rw [SmoothLevel.normal, SmoothLevel.norm_scalarGradient, model_gradient d hρ z]

/-- On the exact cylinder part the unit normal is radial. -/
theorem model_normal_cylinder (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {z : Hairpin.Ambient d}
    (hz0 : z 0 ≤ -ρ) (hz : Hairpin.transverse d z ≠ 0) :
    SmoothLevel.normal (model d ρ) z =
      ‖Hairpin.transverse d z‖⁻¹ • Hairpin.transverse d z := by
  have h : z 0/ρ ≤ -1 := (div_le_iff₀ hρ).mpr (by linarith)
  have hn : ‖Hairpin.transverse d z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [model_normal_eq d hρ z, norm_model_fderiv d hρ z, modelGradient, ramp_zero h]
  simp only [mul_zero, zero_div, zero_smul, add_zero]
  rw [norm_smul, smul_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  field_simp

end ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.capProfile_contDiff,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.capProfile_cylinder,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.capProfile_le,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.capProfile_neg,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.capProfile_ge_half,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.capProfile_hasDerivAt,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.model_contDiff,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.model_hasFDerivAt,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.model_fderiv,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.norm_sq_model_fderiv,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.model_gradient,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.model_fderiv_lipschitz,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.model_grad_lower,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.model_offset_injOn,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.model_normal_fderiv,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.model_normal_differentiableAt,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.model_normal_cylinder,
      ``ExtendibilityPaper.SectionNine.Retraction.QuantitativeCap.model_normal_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
