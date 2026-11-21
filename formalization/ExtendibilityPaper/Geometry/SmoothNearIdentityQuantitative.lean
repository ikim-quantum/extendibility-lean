import ExtendibilityPaper.Geometry.ConvolutionSecondDerivativeBound
import ExtendibilityPaper.Geometry.SmoothNearIdentity

/-! Quantitative smooth replacement of a raw near-identity map.
A single fixed-dimension mollification of the deviation supplies the smooth
map, its actual smooth global inverse, and all approximation and derivative
bounds. The original map is only required to have Lipschitz deviation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped NNReal ContDiff Manifold
namespace ExtendibilityPaper.Geometry

/-- The identity is kept exact; only its globally Lipschitz deviation is smoothed. -/
def smoothNearIdentityAtScale (d : ℕ) (ρ : ℝ) (g : Ambient d → Ambient d) :
    Ambient d → Ambient d :=
  fun x => x+dimensionMollification d ρ (fun y => g y-y) x

theorem smoothNearIdentityAtScale_contDiff (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {g : Ambient d → Ambient d}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) :
    ContDiff ℝ ∞ (smoothNearIdentityAtScale d ρ g) :=
  contDiff_id.add (dimensionMollification_spec d hρ h).1

theorem smoothNearIdentityAtScale_lipschitz_deviation (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {g : Ambient d → Ambient d}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) :
    LipschitzWith (1/2 : ℝ≥0) (fun x => smoothNearIdentityAtScale d ρ g x-x) := by
  simpa only [smoothNearIdentityAtScale,add_sub_cancel_left] using
    (dimensionMollification_spec d hρ h).2.1

theorem smoothNearIdentityAtScale_error (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {g : Ambient d → Ambient d}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) (x : Ambient d) :
    dist (smoothNearIdentityAtScale d ρ g x) (g x) ≤ ρ/2 := by
  have he : dist (smoothNearIdentityAtScale d ρ g x) (g x) =
      dist (dimensionMollification d ρ (fun y => g y-y) x) (g x-x) := by
    simp only [smoothNearIdentityAtScale,dist_eq_norm]
    congr 1
    abel
  rw [he]
  convert (dimensionMollification_spec d hρ h).2.2.1 x using 1
  norm_num
  ring

/-- The actual global C∞ diffeomorphism supplied by the same approximation. -/
def smoothNearIdentityAtScaleDiffeomorph (d : ℕ) (ρ : ℝ) (g : Ambient d → Ambient d)
    (hρ : 0 < ρ) (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) :
    Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞ :=
  perturbationDiffeomorph (smoothNearIdentityAtScale d ρ g) (by norm_num)
    (smoothNearIdentityAtScale_lipschitz_deviation d hρ h)
    (smoothNearIdentityAtScale_contDiff d hρ h)

@[simp] theorem smoothNearIdentityAtScaleDiffeomorph_apply (d : ℕ) (ρ : ℝ)
    (g : Ambient d → Ambient d) (hρ : 0 < ρ)
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) (x : Ambient d) :
    smoothNearIdentityAtScaleDiffeomorph d ρ g hρ h x = smoothNearIdentityAtScale d ρ g x := rfl

/-- The inverse is uniformly 2-Lipschitz, independently of scale and dimension. -/
theorem smoothNearIdentityAtScaleDiffeomorph_inverse_lipschitz (d : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) {g : Ambient d → Ambient d}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) :
    LipschitzWith 2 (smoothNearIdentityAtScaleDiffeomorph d ρ g hρ h).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let e := smoothNearIdentityAtScaleDiffeomorph d ρ g hρ h
  have hb := perturbation_inverse_bound (smoothNearIdentityAtScale d ρ g)
    (by norm_num : (1/2 : ℝ≥0) < 1)
    (smoothNearIdentityAtScale_lipschitz_deviation d hρ h) (e.symm x) (e.symm y)
  have hx : smoothNearIdentityAtScale d ρ g (e.symm x) = x := e.apply_symm_apply x
  have hy : smoothNearIdentityAtScale d ρ g (e.symm y) = y := e.apply_symm_apply y
  rw [hx,hy] at hb
  norm_num at hb ⊢
  exact hb

/-- Adding the identity leaves all differences of derivatives unchanged. -/
theorem smoothNearIdentityAtScale_fderiv (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {g : Ambient d → Ambient d}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) (x : Ambient d) :
    fderiv ℝ (smoothNearIdentityAtScale d ρ g) x = ContinuousLinearMap.id ℝ (Ambient d) +
      fderiv ℝ (dimensionMollification d ρ (fun y => g y-y)) x := by
  exact (hasFDerivAt_id x).add
    (((dimensionMollification_spec d hρ h).1.differentiable (by simp) x).hasFDerivAt) |>.fderiv

/-- The coefficient is C_d/(2ρ), for the same fixed dimensional constant
used by the concrete mollifier. -/
theorem smoothNearIdentityAtScale_fderiv_lipschitz (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {g : Ambient d → Ambient d}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) :
    LipschitzWith (mollifierSecondDerivativeConstant d/(2*⟨ρ,hρ.le⟩))
      (fderiv ℝ (smoothNearIdentityAtScale d ρ g)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [smoothNearIdentityAtScale_fderiv d hρ h,smoothNearIdentityAtScale_fderiv d hρ h,
    dist_add_left]
  have hb := (dimensionMollification_spec d hρ h).2.2.2.1.dist_le_mul x y
  convert hb using 1
  congr 1
  push_cast
  ring

/-- Explicit pointwise bound on the actual second Fréchet derivative. -/
theorem smoothNearIdentityAtScale_second_fderiv_bound (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {g : Ambient d → Ambient d}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) (x : Ambient d) :
    ‖fderiv ℝ (fderiv ℝ (smoothNearIdentityAtScale d ρ g)) x‖ ≤
      (mollifierSecondDerivativeConstant d : ℝ)/(2*ρ) :=
  norm_fderiv_le_of_lipschitz ℝ (smoothNearIdentityAtScale_fderiv_lipschitz d hρ h)

/-- Complete quantitative replacement theorem from only raw Lipschitz control. -/
theorem smoothNearIdentityAtScale_spec (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {g : Ambient d → Ambient d}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) :
    ContDiff ℝ ∞ (smoothNearIdentityAtScale d ρ g) ∧
      LipschitzWith (1/2 : ℝ≥0) (fun x => smoothNearIdentityAtScale d ρ g x-x) ∧
      (∀ x,dist (smoothNearIdentityAtScale d ρ g x) (g x) ≤ ρ/2) ∧
      ContDiff ℝ ∞ (smoothNearIdentityAtScaleDiffeomorph d ρ g hρ h).symm ∧
      LipschitzWith 2 (smoothNearIdentityAtScaleDiffeomorph d ρ g hρ h).symm ∧
      LipschitzWith (mollifierSecondDerivativeConstant d/(2*⟨ρ,hρ.le⟩))
        (fderiv ℝ (smoothNearIdentityAtScale d ρ g)) ∧
      (∀ x,‖fderiv ℝ (fderiv ℝ (smoothNearIdentityAtScale d ρ g)) x‖ ≤
        (mollifierSecondDerivativeConstant d : ℝ)/(2*ρ)) := by
  refine ⟨smoothNearIdentityAtScale_contDiff d hρ h,
    smoothNearIdentityAtScale_lipschitz_deviation d hρ h,
    smoothNearIdentityAtScale_error d hρ h,?_,
    smoothNearIdentityAtScaleDiffeomorph_inverse_lipschitz d hρ h,
    smoothNearIdentityAtScale_fderiv_lipschitz d hρ h,
    smoothNearIdentityAtScale_second_fderiv_bound d hρ h⟩
  exact perturbationHomeomorph_contDiff_symm (by norm_num : (1/2 : ℝ≥0) < 1)
    (smoothNearIdentityAtScale_lipschitz_deviation d hρ h)
    (smoothNearIdentityAtScale_contDiff d hρ h)

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.smoothNearIdentityAtScaleDiffeomorph,
      ``ExtendibilityPaper.Geometry.smoothNearIdentityAtScaleDiffeomorph_inverse_lipschitz,
      ``ExtendibilityPaper.Geometry.smoothNearIdentityAtScale_fderiv_lipschitz,
      ``ExtendibilityPaper.Geometry.smoothNearIdentityAtScale_second_fderiv_bound,
      ``ExtendibilityPaper.Geometry.smoothNearIdentityAtScale_spec] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
