import Mathlib

/-!
# Analytic setup for an integer-valued Brouwer degree (Heinz-style)

Plan.  For a `C²` map `g : F → F` of a finite-dimensional real normed space which is
*coercive* (`a‖x‖ - c ≤ ‖g x‖`), and a test function `φ` with compact support, we set
`Φ(g, φ) = ∫ φ(g x) · det (Dg x) dμ(x)`.  Later files show that `Φ` is integer-valued on
normalised bumps and homotopy invariant, and define the degree of a sphere map through the
homogeneous extension `x ↦ ‖x‖ f(x/‖x‖)`.

This file contains only the elementary analytic setup:

* `Coercive`, its boundedness-of-preimages property and stability under sublinear perturbation;
* `Phi`, compact support of `φ ∘ g`, integrability, linearity in `φ`;
* normalised smooth bumps (`bump`);
* continuity of `t ↦ Φ(H t, φ)` on `[0,1]` for a jointly `C¹`, uniformly coercive family.

Everything is stated for an arbitrary Haar measure `μ`.
-/

open MeasureTheory Set Metric

namespace ExtendibilityPaper.Degree

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A map is coercive if `‖g x‖` grows at least linearly. -/
def Coercive (g : F → F) : Prop := ∃ a > 0, ∃ c : ℝ, ∀ x, a * ‖x‖ - c ≤ ‖g x‖

/-- Preimages of bounded sets under a coercive map are bounded. -/
lemma Coercive.isBounded_preimage {g : F → F} (hg : Coercive g) {s : Set F}
    (hs : Bornology.IsBounded s) : Bornology.IsBounded (g ⁻¹' s) := by
  obtain ⟨a, ha, c, h⟩ := hg
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  rw [isBounded_iff_forall_norm_le]
  refine ⟨(R + c) / a, fun x hx => ?_⟩
  have h1 := h x
  have h2 : ‖g x‖ ≤ R := by simpa using hR hx
  rw [le_div_iff₀' ha]
  linarith

/-- A map sublinearly close to a coercive map is coercive: if `a‖x‖ - c ≤ ‖g x‖` and
`‖g x - h x‖ ≤ δ‖x‖ + c'` with `δ < a`, then `h` is coercive. -/
lemma Coercive.of_close {g h : F → F} {a c δ c' : ℝ} (ha : 0 < a)
    (hg : ∀ x, a * ‖x‖ - c ≤ ‖g x‖) (hδ : δ < a)
    (hgh : ∀ x, ‖g x - h x‖ ≤ δ * ‖x‖ + c') : Coercive h := by
  refine ⟨a - δ, by linarith, c + c', fun x => ?_⟩
  have h1 := hg x
  have h2 := hgh x
  have h3 : ‖g x‖ ≤ ‖h x‖ + ‖g x - h x‖ := by
    calc ‖g x‖ = ‖h x + (g x - h x)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  nlinarith

/-- The analytic degree functional `Φ(g, φ) = ∫ φ(g x) · det (Dg x) dμ`. -/
noncomputable def Phi (μ : Measure F) (g : F → F) (φ : F → ℝ) : ℝ :=
  ∫ x, φ (g x) * LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) ∂μ

/-- If `g` is continuous and coercive and `φ` has compact support, so does `φ ∘ g`. -/
lemma hasCompactSupport_comp {g : F → F} (hgc : Continuous g) (hg : Coercive g) {φ : F → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (fun x => φ (g x)) := by
  have hb : Bornology.IsBounded (g ⁻¹' tsupport φ) := hg.isBounded_preimage hφ.isCompact.isBounded
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hsub : tsupport (fun x => φ (g x)) ⊆ closedBall 0 R := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    exact hR (subset_tsupport _ hx)
  exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) (isClosed_tsupport _) hsub

/-- The integrand of `Phi` is continuous when `g` is `C¹`. -/
lemma continuous_integrand {g : F → F} (hg : ContDiff ℝ 1 g) {φ : F → ℝ} (hφ : Continuous φ) :
    Continuous fun x => φ (g x) * LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) := by
  have h1 : Continuous fun x => fderiv ℝ g x := hg.continuous_fderiv one_ne_zero
  exact (hφ.comp hg.continuous).mul (ContinuousLinearMap.continuous_det.comp h1)

/-- The integrand of `Phi` has compact support when `g` is continuous and coercive. -/
lemma hasCompactSupport_integrand {g : F → F} (hgc : Continuous g) (hg : Coercive g)
    {φ : F → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport fun x => φ (g x) * LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F) :=
  (hasCompactSupport_comp hgc hg hφ).mul_right

/-- The integrand of `Phi` is integrable for `C¹`, coercive `g` and `φ` continuous with
compact support. -/
lemma integrable_integrand (μ : Measure F) [IsFiniteMeasureOnCompacts μ] {g : F → F}
    (hg1 : ContDiff ℝ 1 g) (hg : Coercive g) {φ : F → ℝ} (hφ : Continuous φ)
    (hφs : HasCompactSupport φ) :
    Integrable (fun x => φ (g x) * LinearMap.det (fderiv ℝ g x : F →ₗ[ℝ] F)) μ :=
  (continuous_integrand hg1 hφ).integrable_of_hasCompactSupport
    (hasCompactSupport_integrand hg1.continuous hg hφs)

/-- `Phi` is additive in `φ`. -/
lemma Phi_add (μ : Measure F) [IsFiniteMeasureOnCompacts μ] {g : F → F} (hg1 : ContDiff ℝ 1 g)
    (hg : Coercive g) {φ ψ : F → ℝ} (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Phi μ g (φ + ψ) = Phi μ g φ + Phi μ g ψ := by
  unfold Phi
  rw [← integral_add (integrable_integrand μ hg1 hg hφ hφs) (integrable_integrand μ hg1 hg hψ hψs)]
  congr 1; ext x; simp [add_mul]

/-- `Phi` is homogeneous in `φ` (no integrability needed). -/
lemma Phi_smul (μ : Measure F) (g : F → F) (r : ℝ) (φ : F → ℝ) :
    Phi μ g (r • φ) = r * Phi μ g φ := by
  unfold Phi
  rw [← integral_const_mul]
  congr 1; ext x; simp [mul_assoc]

/-- `Phi` as a linear functional on compactly supported continuous test functions
(additivity and homogeneity packaged together). -/
lemma Phi_linear (μ : Measure F) [IsFiniteMeasureOnCompacts μ] {g : F → F}
    (hg1 : ContDiff ℝ 1 g) (hg : Coercive g) {φ ψ : F → ℝ} (r s : ℝ)
    (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Phi μ g (r • φ + s • ψ) = r * Phi μ g φ + s * Phi μ g ψ := by
  rw [Phi_add μ hg1 hg (hφ.const_smul r) (hφs.smul_left) (hψ.const_smul s) (hψs.smul_left),
    Phi_smul, Phi_smul]

/-! ### Normalised bumps -/

/-- The unnormalised bump with radii `ρ/2 < ρ`. -/
noncomputable def bumpAux (y : F) {ρ : ℝ} (hρ : 0 < ρ) : ContDiffBump y :=
  ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩

/-- A smooth normalised bump (integral `1` for `μ`) supported in `ball y ρ`, for `0 < ρ`;
the junk value for `ρ ≤ 0` is `0`. -/
noncomputable def bump (μ : Measure F) (y : F) (ρ : ℝ) : F → ℝ :=
  if h : 0 < ρ then
    (bumpAux y h).normed μ
  else 0

section Bump
variable (μ : Measure F) [μ.IsAddHaarMeasure] (y : F) {ρ : ℝ} (hρ : 0 < ρ)
include hρ

lemma bump_eq : bump μ y ρ =
    (bumpAux y hρ).normed μ := by
  simp [bump, hρ]

/-- The bump is smooth. -/
lemma contDiff_bump : ContDiff ℝ (⊤ : ℕ∞) (bump μ y ρ) := by
  rw [bump_eq μ y hρ]; exact (bumpAux y hρ).contDiff_normed

/-- The bump is nonnegative. -/
lemma bump_nonneg (x : F) : 0 ≤ bump μ y ρ x := by
  rw [bump_eq μ y hρ]; exact (bumpAux y hρ).nonneg_normed _

/-- The support of the bump lies in `ball y ρ`. -/
lemma support_bump_subset : Function.support (bump μ y ρ) ⊆ ball y ρ := by
  rw [bump_eq μ y hρ]
  exact (bumpAux y hρ).support_normed_eq.subset

/-- The bump has compact support. -/
lemma hasCompactSupport_bump : HasCompactSupport (bump μ y ρ) := by
  rw [bump_eq μ y hρ]; exact (bumpAux y hρ).hasCompactSupport_normed

/-- The bump has integral one. -/
lemma integral_bump : ∫ x, bump μ y ρ x ∂μ = 1 := by
  rw [bump_eq μ y hρ]; exact (bumpAux y hρ).integral_normed

end Bump

/-! ### Continuity in a parameter -/

/-- The `x`-derivative of the slice `H t` is the derivative of `H` precomposed with `inr`. -/
lemma fderiv_slice {H : ℝ × F → F} (hH : ContDiff ℝ 1 H) (t : ℝ) (x : F) :
    fderiv ℝ (fun z => H (t, z)) x =
      (fderiv ℝ H (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ F) := by
  have h1 : HasFDerivAt H (fderiv ℝ H (t, x)) (t, x) :=
    (hH.differentiable one_ne_zero (t, x)).hasFDerivAt
  exact (h1.comp x (hasFDerivAt_prodMk_right t x)).fderiv

/-- Joint continuity of the integrand of `Phi (H t ·) φ` in `(t, x)`. -/
lemma continuous_integrand_param {H : ℝ × F → F} (hH : ContDiff ℝ 1 H) {φ : F → ℝ}
    (hφ : Continuous φ) :
    Continuous fun p : ℝ × F => φ (H p) *
      LinearMap.det (fderiv ℝ (fun z => H (p.1, z)) p.2 : F →ₗ[ℝ] F) := by
  have h1 : Continuous fun p : ℝ × F =>
      (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ F) :=
    (hH.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have h2 := ContinuousLinearMap.continuous_det.comp h1
  refine (hφ.comp hH.continuous).mul ?_
  convert h2 using 2 with p
  rw [fderiv_slice hH]
  rfl

/-- **Continuity of `Φ` in a homotopy parameter.**  If `H : ℝ × F → F` is jointly `C¹`,
uniformly coercive for `t ∈ [0,1]`, and `φ` is continuous with compact support, then
`t ↦ Φ(H t, φ)` is continuous on `[0,1]`. -/
theorem continuousOn_Phi (μ : Measure F) [IsFiniteMeasureOnCompacts μ]
    {H : ℝ × F → F} (hH : ContDiff ℝ 1 H) {a c : ℝ} (ha : 0 < a)
    (hcoer : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, a * ‖x‖ - c ≤ ‖H (t, x)‖)
    {φ : F → ℝ} (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    ContinuousOn (fun t : ℝ => Phi μ (fun x => H (t, x)) φ) (Icc 0 1) := by
  obtain ⟨S, hS⟩ := hφs.isCompact.isBounded.subset_closedBall (0 : F)
  set R : ℝ := (S + c) / a with hRdef
  set J : ℝ × F → ℝ := fun p => φ (H p) *
    LinearMap.det (fderiv ℝ (fun z => H (p.1, z)) p.2 : F →ₗ[ℝ] F) with hJ
  have hJc : Continuous J := continuous_integrand_param hH hφ
  -- vanishing outside the ball
  have hvan : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ closedBall (0 : F) R → J (t, x) = 0 := by
    intro t ht x hx
    have hx' : R < ‖x‖ := by simpa using hx
    have h1 := hcoer t ht x
    have h2 : S < ‖H (t, x)‖ := by
      have : S + c < a * ‖x‖ := by
        have := (div_lt_iff₀ ha).1 hx' ; linarith
      linarith
    have : φ (H (t, x)) = 0 := by
      by_contra hne
      have hmem : H (t, x) ∈ tsupport φ := subset_tsupport _ hne
      have := hS hmem
      simp only [mem_closedBall, dist_zero_right] at this
      linarith
    simp [hJ, this]
  -- uniform bound on the compact set
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : F) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hJc.continuousOn
  have hB' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖J (t, x)‖ ≤ (closedBall (0 : F) R).indicator
      (fun _ => B) x := by
    intro t ht x
    by_cases hx : x ∈ closedBall (0 : F) R
    · simpa [hx] using hB (t, x) ⟨ht, hx⟩
    · simp [hx, hvan t ht x hx]
  have hint : Integrable ((closedBall (0 : F) R).indicator (fun _ => B)) μ :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall 0 R).measure_lt_top.ne)
  unfold Phi
  refine continuousOn_of_dominated (bound := (closedBall (0 : F) R).indicator (fun _ => B))
    (fun t _ => ?_) (fun t ht => Filter.Eventually.of_forall (hB' t ht)) hint
    (Filter.Eventually.of_forall fun x => ?_)
  · exact (hJc.comp (Continuous.prodMk_right t)).aestronglyMeasurable
  · exact (hJc.comp (Continuous.prodMk_left x)).continuousOn

end ExtendibilityPaper.Degree

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Degree.Coercive.isBounded_preimage,
      ``ExtendibilityPaper.Degree.Coercive.of_close,
      ``ExtendibilityPaper.Degree.hasCompactSupport_comp,
      ``ExtendibilityPaper.Degree.integrable_integrand,
      ``ExtendibilityPaper.Degree.Phi_linear,
      ``ExtendibilityPaper.Degree.integral_bump,
      ``ExtendibilityPaper.Degree.continuousOn_Phi] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
