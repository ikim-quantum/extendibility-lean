import ExtendibilityPaper.Degree.AnalyticSetup
import ExtendibilityPaper.Degree.Exactness

/-!
# `Φ(g, ·)` depends only on the integral of the test function

For a `C²` coercive map `g` of a finite-dimensional real normed space and an additive Haar
measure `μ`, the functional `Φ(g, φ) = ∫ φ(g x) det Dg(x) dμ` satisfies, for `C¹` compactly
supported test functions `φ, ψ`,
`Φ(g, φ) · ∫ ψ = Φ(g, ψ) · ∫ φ`.
Consequently `Φ(g, φ) = Φ(g, ψ)` whenever `∫ φ = ∫ ψ`, and in particular
`Φ(g, bump y ρ)` is independent of the centre `y` and the radius `ρ > 0`.

Route (no Poincaré lemma): exactness applied to the field `w = φ(· - c) • v` gives
`Φ(g, Dφ(· - c) v) = 0`; the fundamental theorem of calculus and Fubini give invariance of
`Φ(g, ·)` under translations; a second Fubini (convolution symmetry) gives the proportionality.
-/

open MeasureTheory Set Metric
open scoped Pointwise

namespace ExtendibilityPaper.Degree

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

section Main
variable (μ : Measure F) [μ.IsAddHaarMeasure] {g : F → F}

/-- The determinant factor is continuous for a `C²` map. -/
lemma continuous_detFactor (hg : ContDiff ℝ 2 g) :
    Continuous fun x => LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) :=
  ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv (by norm_num))

/-- Exactness for a translated derivative: `Φ(g, z ↦ Dφ(z - c) v) = 0`. -/
lemma Phi_fderiv_shift_eq_zero (hg : ContDiff ℝ 2 g) (hco : Coercive g) {φ : F → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (c v : F) :
    Phi μ g (fun z => fderiv ℝ φ (z - c) v) = 0 := by
  set w : F → F := fun z => φ (z - c) • v with hwdef
  have hsub : ContDiff ℝ 1 fun z : F => z - c := contDiff_id.sub contDiff_const
  have hw : ContDiff ℝ 1 w := (hφ.comp hsub).smul contDiff_const
  have hφc : HasCompactSupport fun z : F => φ (z - c) :=
    hφs.comp_homeomorph (Homeomorph.subRight c)
  have hwc : HasCompactSupport w := hφc.comp_left (g := fun r : ℝ => r • v) (by simp)
  have hfd : ∀ z, fderiv ℝ w z = (fderiv ℝ φ (z - c)).smulRight v := by
    intro z
    have h1 : HasFDerivAt (fun z : F => z - c) (ContinuousLinearMap.id ℝ F) z :=
      (hasFDerivAt_id z).sub_const c
    have h2 : HasFDerivAt (fun z : F => φ (z - c)) (fderiv ℝ φ (z - c)) z := by
      have := (hφ.differentiable one_ne_zero (z - c)).hasFDerivAt.comp z h1
      rw [ContinuousLinearMap.comp_id] at this
      exact this
    exact (h2.smul_const v).fderiv
  have key := integral_trace_fderiv_comp_mul_det_eq_zero μ hg hco hw hwc
  unfold Phi
  rw [← key]
  congr 1; ext x
  rw [hfd]
  have : LinearMap.trace ℝ F (((fderiv ℝ φ (g x - c)).smulRight v : F →L[ℝ] F) : F →ₗ[ℝ] F) =
      fderiv ℝ φ (g x - c) v :=
    LinearMap.trace_smulRight (fderiv ℝ φ (g x - c) : F →ₗ[ℝ] ℝ) v
  rw [this]

/-- Translation invariance of `Φ(g, ·)` on `C¹` compactly supported test functions. -/
theorem Phi_translate (hg : ContDiff ℝ 2 g) (hco : Coercive g) {φ : F → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (v : F) :
    Phi μ g (fun z => φ (z - v)) = Phi μ g φ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hD := continuous_detFactor hg
  have hφc : Continuous φ := hφ.continuous
  have hφ' : Continuous fun z => fderiv ℝ φ z := hφ.continuous_fderiv one_ne_zero
  have hsh : HasCompactSupport fun z : F => φ (z - v) :=
    hφs.comp_homeomorph (Homeomorph.subRight v)
  have hshc : Continuous fun z : F => φ (z - v) := hφc.comp (continuous_id.sub continuous_const)
  -- pointwise FTC
  have hftc : ∀ z : F, φ (z - v) - φ z =
      ∫ s in Ioc (0 : ℝ) 1, -(fderiv ℝ φ (z - s • v) v) := by
    intro z
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => φ (z - s • v)) (-(fderiv ℝ φ (z - s • v) v)) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => z - s • v) (-v) s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_sub z
      have h2 := (hφ.differentiable one_ne_zero (z - s • v)).hasFDerivAt.comp_hasDerivAt s h1
      exact h2.congr_deriv (by simp)
    have hcont : Continuous fun s : ℝ => -(fderiv ℝ φ (z - s • v) v) := by
      have : Continuous fun s : ℝ => fderiv ℝ φ (z - s • v) := hφ'.comp
        (continuous_const.sub (continuous_id.smul continuous_const))
      exact (this.clm_apply continuous_const).neg
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one] at this
    rw [this]; simp
  set J : F → ℝ → ℝ := fun x s => -(LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) *
    fderiv ℝ φ (g x - s • v) v) with hJ
  -- integrability of J on the product with the restricted measure
  have hJint : Integrable (Function.uncurry J) (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    obtain ⟨S, hS⟩ := (hφs.isCompact.isBounded.add
      (isBounded_closedBall (x := (0 : F)) (r := ‖v‖))).subset_closedBall (0 : F)
    obtain ⟨a, ha, c, hcoer⟩ := hco
    set R : ℝ := (S + c) / a with hR
    have hJc : Continuous (Function.uncurry J) := by
      have h1 : Continuous fun p : F × ℝ => fderiv ℝ φ (g p.1 - p.2 • v) :=
        hφ'.comp (((hg1.continuous.comp continuous_fst)).sub
          (continuous_snd.smul continuous_const))
      exact ((hD.comp continuous_fst).mul (h1.clm_apply continuous_const)).neg
    have hI : IntegrableOn (Function.uncurry J) (closedBall (0 : F) R ×ˢ Icc (0 : ℝ) 1)
        (μ.prod volume) :=
      hJc.continuousOn.integrableOn_compact ((isCompact_closedBall 0 R).prod isCompact_Icc)
    have hI2 : IntegrableOn (Function.uncurry J) (univ ×ˢ Ioc (0 : ℝ) 1) (μ.prod volume) := by
      refine hI.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioc) ?_
      rintro ⟨x, s⟩ ⟨⟨-, hs⟩, hn⟩
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have hx : R < ‖x‖ := by
        by_contra hle
        exact hn ⟨by simpa using not_lt.1 hle, hs'⟩
      have hnot : fderiv ℝ φ (g x - s • v) = 0 := by
        apply fderiv_of_notMem_tsupport
        intro hmem
        have hmem2 : g x ∈ tsupport φ + closedBall (0 : F) ‖v‖ := by
          refine ⟨g x - s • v, hmem, s • v, ?_, by abel⟩
          simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
          rw [abs_of_nonneg hs.1.le]
          nlinarith [norm_nonneg v, hs.2]
        have h1 := hS hmem2
        simp only [mem_closedBall, dist_zero_right] at h1
        have h2 := hcoer x
        have : R * a < ‖x‖ * a := by exact (mul_lt_mul_of_pos_right hx ha)
        rw [hR, div_mul_cancel₀ _ ha.ne'] at this
        nlinarith
      simp [hJ, hnot]
    have : μ.prod (volume.restrict (Ioc (0 : ℝ) 1)) =
        (μ.prod volume).restrict (univ ×ˢ Ioc (0 : ℝ) 1) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [this]; exact hI2
  have hAs : ∀ s : ℝ, ∫ x, J x s ∂μ = 0 := by
    intro s
    have := Phi_fderiv_shift_eq_zero μ hg hco hφ hφs (s • v) v
    unfold Phi at this
    simp only [hJ, integral_neg]
    rw [neg_eq_zero, ← this]
    congr 1; ext x; ring
  have hlhs : Phi μ g (fun z => φ (z - v)) - Phi μ g φ =
      ∫ x, (∫ s in Ioc (0 : ℝ) 1, J x s) ∂μ := by
    unfold Phi
    rw [← integral_sub (integrable_integrand μ hg1 hco hshc hsh)
      (integrable_integrand μ hg1 hco hφc hφs)]
    congr 1; ext x
    have : ∫ s in Ioc (0 : ℝ) 1, J x s =
        LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) * ∫ s in Ioc (0 : ℝ) 1,
          -(fderiv ℝ φ (g x - s • v) v) := by
      rw [← integral_const_mul]
      congr 1; ext s; simp [hJ]
    rw [this, ← hftc]; ring
  have := integral_integral_swap hJint
  have h0 : Phi μ g (fun z => φ (z - v)) - Phi μ g φ = 0 := by
    rw [hlhs, this]; simp [hAs]
  linarith

/-- Compact support of the two-variable integrand `(x, v) ↦ D(x) ψ(v) φ(g x - v)`. -/
lemma hasCompactSupport_conv_integrand (hg : ContDiff ℝ 2 g) (hco : Coercive g) {φ ψ : F → ℝ}
    (hφs : HasCompactSupport φ) (hψs : HasCompactSupport ψ) :
    HasCompactSupport fun p : F × F => LinearMap.det (fderiv ℝ g p.1 : F →ₗ[ℝ] F) *
      (ψ p.2 * φ (g p.1 - p.2)) := by
  obtain ⟨R, hR⟩ := (Coercive.isBounded_preimage hco
    (hφs.isCompact.add hψs.isCompact).isBounded).subset_closedBall (0 : F)
  refine HasCompactSupport.intro ((isCompact_closedBall (0 : F) R).prod hψs.isCompact) ?_
  rintro ⟨x, v⟩ hxv
  by_cases hv : v ∈ tsupport ψ
  · have hx : x ∉ closedBall (0 : F) R := fun h => hxv ⟨h, hv⟩
    have hgx : g x ∉ tsupport φ + tsupport ψ := fun h => hx (hR h)
    have : φ (g x - v) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hgx ⟨g x - v, h, v, hv, by abel⟩
    simp [this]
  · simp [image_eq_zero_of_notMem_tsupport hv]

/-- Fubini step: averaging the translates of `φ` against `ψ`. -/
lemma integral_mul_Phi_translate (hg : ContDiff ℝ 2 g) (hco : Coercive g) {φ ψ : F → ℝ}
    (hφ : Continuous φ) (hφs : HasCompactSupport φ) (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) :
    ∫ v, ψ v * Phi μ g (fun z => φ (z - v)) ∂μ =
      ∫ x, LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) * ∫ v, ψ v * φ (g x - v) ∂μ ∂μ := by
  have hD := continuous_detFactor hg
  have hint : Integrable (Function.uncurry fun x v => LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) *
      (ψ v * φ (g x - v))) (μ.prod μ) := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (hasCompactSupport_conv_integrand hg hco hφs hψs)
    exact (hD.comp continuous_fst).mul
      ((hψ.comp continuous_snd).mul (hφ.comp ((hg.continuous.comp continuous_fst).sub
        continuous_snd)))
  have := integral_integral_swap hint
  calc ∫ v, ψ v * Phi μ g (fun z => φ (z - v)) ∂μ
      = ∫ v, ∫ x, LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) * (ψ v * φ (g x - v)) ∂μ ∂μ := by
        congr 1; ext v
        unfold Phi
        rw [← integral_const_mul]
        congr 1; ext x; ring
    _ = ∫ x, ∫ v, LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) * (ψ v * φ (g x - v)) ∂μ ∂μ :=
        this.symm
    _ = _ := by
        congr 1; ext x
        rw [integral_const_mul]

/-- Commutativity of the convolution (substitution `v ↦ z - v`). -/
lemma integral_mul_sub_comm (φ ψ : F → ℝ) (z : F) :
    ∫ v, ψ v * φ (z - v) ∂μ = ∫ v, φ v * ψ (z - v) ∂μ := by
  rw [← integral_sub_left_eq_self (fun v => ψ v * φ (z - v)) μ z]
  congr 1; ext v
  simp [mul_comm]

/-- **Proportionality.**  For `C¹` compactly supported `φ, ψ`,
`Φ(g, φ) · ∫ ψ = Φ(g, ψ) · ∫ φ`. -/
theorem Phi_mul_integral_comm (hg : ContDiff ℝ 2 g) (hco : Coercive g) {φ ψ : F → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hψ : ContDiff ℝ 1 ψ)
    (hψs : HasCompactSupport ψ) :
    Phi μ g φ * ∫ v, ψ v ∂μ = Phi μ g ψ * ∫ v, φ v ∂μ := by
  have h1 := integral_mul_Phi_translate μ hg hco hφ.continuous hφs hψ.continuous hψs
  have h2 := integral_mul_Phi_translate μ hg hco hψ.continuous hψs hφ.continuous hφs
  simp only [Phi_translate μ hg hco hφ hφs, Phi_translate μ hg hco hψ hψs,
    integral_mul_const] at h1 h2
  have h3 : ∀ x, ∫ v, ψ v * φ (g x - v) ∂μ = ∫ v, φ v * ψ (g x - v) ∂μ :=
    fun x => integral_mul_sub_comm μ φ ψ (g x)
  simp only [h3] at h1
  rw [← h1] at h2
  linarith

/-- `C¹` functions with compact support: `Φ(g, ·)` depends only on the integral. -/
theorem Phi_eq_of_integral_eq (hg : ContDiff ℝ 2 g) (hco : Coercive g) {φ ψ : F → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (hψ : ContDiff ℝ 1 ψ)
    (hψs : HasCompactSupport ψ) (h : ∫ x, φ x ∂μ = ∫ x, ψ x ∂μ) :
    Phi μ g φ = Phi μ g ψ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  set b : F → ℝ := bump μ 0 1 with hb
  have hb1 : ContDiff ℝ 1 b := (contDiff_bump μ (0 : F) one_pos).of_le (mod_cast le_top)
  have hbs : HasCompactSupport b := hasCompactSupport_bump μ (0 : F) one_pos
  have hbi : ∫ x, b x ∂μ = 1 := integral_bump μ (0 : F) one_pos
  set χ : F → ℝ := (φ + (-1 : ℝ) • ψ) + b with hχ
  have hm : Continuous (φ + (-1 : ℝ) • ψ) := hφ.continuous.add (hψ.continuous.const_smul _)
  have hms : HasCompactSupport (φ + (-1 : ℝ) • ψ) := hφs.add hψs.smul_left
  have hχ1 : ContDiff ℝ 1 χ := (hφ.add (hψ.const_smul (-1 : ℝ))).add hb1
  have hχs : HasCompactSupport χ := hms.add hbs
  have hint : ∫ x, χ x ∂μ = 1 := by
    have iφ : Integrable φ μ := hφ.continuous.integrable_of_hasCompactSupport hφs
    have iψ : Integrable ψ μ := hψ.continuous.integrable_of_hasCompactSupport hψs
    have ib : Integrable b μ := hb1.continuous.integrable_of_hasCompactSupport hbs
    simp only [hχ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e1 := integral_add (μ := μ) (f := fun x => φ x + -1 * ψ x) (g := b)
      (iφ.add (iψ.const_mul (-1))) ib
    have e2 := integral_add (μ := μ) (f := φ) (g := fun x => -1 * ψ x) iφ (iψ.const_mul (-1))
    rw [e1, e2, integral_const_mul, hbi, h]
    ring
  have key := Phi_mul_integral_comm μ hg hco hχ1 hχs hb1 hbs
  rw [hint, hbi, mul_one, mul_one] at key
  have hΦ : Phi μ g χ = Phi μ g φ - Phi μ g ψ + Phi μ g b := by
    rw [hχ, Phi_add μ hg1 hco hm hms hb1.continuous hbs,
      Phi_add μ hg1 hco hφ.continuous hφs (hψ.continuous.const_smul _) hψs.smul_left,
      Phi_smul]
    ring
  linarith

end Main

/-- **Moving bump.**  `Φ(g, bump y ρ)` does not depend on the centre `y` or the radius `ρ > 0`. -/
theorem Phi_bump_indep (μ : Measure F) [μ.IsAddHaarMeasure] {g : F → F} (hg : ContDiff ℝ 2 g)
    (hco : Coercive g) (y y' : F) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    Phi μ g (bump μ y ρ) = Phi μ g (bump μ y' ρ') :=
  Phi_eq_of_integral_eq μ hg hco
    ((contDiff_bump μ y hρ).of_le (mod_cast le_top)) (hasCompactSupport_bump μ y hρ)
    ((contDiff_bump μ y' hρ').of_le (mod_cast le_top)) (hasCompactSupport_bump μ y' hρ')
    (by rw [integral_bump μ y hρ, integral_bump μ y' hρ'])

end ExtendibilityPaper.Degree

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Degree.Phi_translate,
      ``ExtendibilityPaper.Degree.Phi_mul_integral_comm,
      ``ExtendibilityPaper.Degree.Phi_eq_of_integral_eq,
      ``ExtendibilityPaper.Degree.Phi_bump_indep] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
