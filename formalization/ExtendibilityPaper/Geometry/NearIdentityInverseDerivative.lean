import ExtendibilityPaper.Geometry.SmoothNearIdentity

/-! # Quantitative derivatives of the constructed near-identity inverse

The inverse is the actual inverse of the proved global homeomorphism. All
inverse-derivative identities follow by differentiating its inverse laws.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NNReal ContDiff
namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def nearIdentityInverse (g : E → E)
    (h : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x)) : E → E :=
  (perturbationHomeomorph g (by norm_num) h).symm

omit [NormedSpace ℝ E] in
theorem nearIdentityInverse_right {g : E → E}
    (h : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x)) (x : E) :
    g (nearIdentityInverse g h x)=x :=
  (perturbationHomeomorph g (by norm_num) h).apply_symm_apply x

omit [NormedSpace ℝ E] in
@[simp] theorem nearIdentityInverse_left {g : E → E}
    (h : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x)) (x : E) :
    nearIdentityInverse g h (g x)=x :=
  (perturbationHomeomorph g (by norm_num) h).symm_apply_apply x

omit [NormedSpace ℝ E] in
theorem nearIdentityInverse_lipschitz {g : E → E}
    (h : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x)) :
    LipschitzWith 2 (nearIdentityInverse g h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hh := perturbation_inverse_bound g (by norm_num : (1/2:ℝ≥0)<1) h
    (nearIdentityInverse g h x) (nearIdentityInverse g h y)
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,nearIdentityInverse_right,
    show (1-(1/2:ℝ))⁻¹=2 by norm_num] at hh ⊢
  exact hh

theorem nearIdentityInverse_contDiff {g : E → E}
    (h : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x)) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (nearIdentityInverse g h) :=
  perturbationHomeomorph_contDiff_symm (by norm_num) h hg

theorem nearIdentityInverse_derivative_bound {g : E → E}
    (h : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x)) (x : E) :
    ‖fderiv ℝ (nearIdentityInverse g h) x‖ ≤ 2 := by
  simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) (nearIdentityInverse_lipschitz h)

theorem nearIdentityInverse_derivative_right {g : E → E}
    (h : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x)) (hg : ContDiff ℝ ∞ g) (x : E) :
    (fderiv ℝ g (nearIdentityInverse g h x)).comp
      (fderiv ℝ (nearIdentityInverse g h) x) = ContinuousLinearMap.id ℝ E := by
  have hh := ((hg.differentiable (by simp) _).hasFDerivAt.comp x
    ((nearIdentityInverse_contDiff h hg).differentiable (by simp) x).hasFDerivAt).fderiv
  have he : g ∘ nearIdentityInverse g h = id := funext (nearIdentityInverse_right h)
  rw [he,fderiv_id] at hh
  exact hh.symm

theorem nearIdentityInverse_derivative_left {g : E → E}
    (h : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x)) (hg : ContDiff ℝ ∞ g) (x : E) :
    (fderiv ℝ (nearIdentityInverse g h) x).comp
      (fderiv ℝ g (nearIdentityInverse g h x)) = ContinuousLinearMap.id ℝ E := by
  have hh := (((nearIdentityInverse_contDiff h hg).differentiable (by simp) _).hasFDerivAt.comp
    (nearIdentityInverse g h x) (hg.differentiable (by simp) _).hasFDerivAt).fderiv
  have he : nearIdentityInverse g h ∘ g = id := funext (nearIdentityInverse_left h)
  rw [he,fderiv_id,nearIdentityInverse_right h x] at hh
  exact hh.symm

/-- The actual inverse derivative has global Lipschitz constant 8M. -/
theorem nearIdentityInverse_derivative_lipschitz {g : E → E} {M : ℝ≥0}
    (h : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x)) (hg : ContDiff ℝ ∞ g)
    (hD : LipschitzWith M (fderiv ℝ g)) :
    LipschitzWith (8*M) (fderiv ℝ (nearIdentityInverse g h)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let Bx := fderiv ℝ (nearIdentityInverse g h) x
  let By := fderiv ℝ (nearIdentityInverse g h) y
  let Ax := fderiv ℝ g (nearIdentityInverse g h x)
  let Ay := fderiv ℝ g (nearIdentityInverse g h y)
  have hl : Bx.comp Ax=ContinuousLinearMap.id ℝ E := nearIdentityInverse_derivative_left h hg x
  have hr : Ay.comp By=ContinuousLinearMap.id ℝ E := nearIdentityInverse_derivative_right h hg y
  have he : Bx-By=Bx.comp ((Ay-Ax).comp By) := by
    ext v
    have hrv := congrArg (fun D : E →L[ℝ] E => D v) hr
    have hlv := congrArg (fun D : E →L[ℝ] E => D (By v)) hl
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hrv hlv
    simp only [ContinuousLinearMap.comp_apply,sub_apply,map_sub,hrv,hlv]
  have hBx : ‖Bx‖≤2 := nearIdentityInverse_derivative_bound h x
  have hBy : ‖By‖≤2 := nearIdentityInverse_derivative_bound h y
  have hA : ‖Ay-Ax‖≤(M:ℝ)*(2*dist x y) := by
    have hh := (hD.dist_le_mul (nearIdentityInverse g h y) (nearIdentityInverse g h x)).trans
      (mul_le_mul_of_nonneg_left ((nearIdentityInverse_lipschitz h).dist_le_mul y x) M.coe_nonneg)
    simpa only [dist_eq_norm,NNReal.coe_ofNat,norm_sub_rev] using hh
  rw [dist_eq_norm]
  change ‖Bx-By‖≤_
  rw [he]
  have hinner : ‖(Ay-Ax).comp By‖ ≤ ((M:ℝ)*(2*dist x y))*2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hA hBy (norm_nonneg _) (by positivity))
  have hout := (ContinuousLinearMap.opNorm_comp_le Bx ((Ay-Ax).comp By)).trans
    (mul_le_mul hBx hinner (norm_nonneg _) (by norm_num : (0:ℝ)≤2))
  simpa only [NNReal.coe_mul,NNReal.coe_ofNat] using hout.trans (le_of_eq (by ring))
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.nearIdentityInverse_contDiff,
      ``ExtendibilityPaper.Geometry.nearIdentityInverse_derivative_bound,
      ``ExtendibilityPaper.Geometry.nearIdentityInverse_derivative_left,
      ``ExtendibilityPaper.Geometry.nearIdentityInverse_derivative_right,
      ``ExtendibilityPaper.Geometry.nearIdentityInverse_derivative_lipschitz] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
