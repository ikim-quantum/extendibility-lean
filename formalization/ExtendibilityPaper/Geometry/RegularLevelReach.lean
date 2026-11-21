import ExtendibilityPaper.Geometry.GraphEquatorReach
import ExtendibilityPaper.Geometry.SmoothLevelNearestPoint

/-! # Genuine reach of a compact regular scalar level

A global Lipschitz bound for the actual derivative gives a quadratic normal
chord estimate. Nearest-point normality is derived by the existing implicit
function theorem, and compactness supplies existence. No reach or normality
certificate is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped InnerProductSpace ContDiff NNReal
namespace ExtendibilityPaper.Geometry.SmoothLevel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The constructed normalized gradient has a global quadratic normal chord bound. -/
theorem regularLevel_normal_chord {f : E → ℝ} {M : ℝ≥0} {m a : ℝ}
    (hf : Differentiable ℝ f) (hD : LipschitzWith M (fderiv ℝ f)) (hm : 0<m)
    {x y : E} (hx : f x=a) (hy : f y=a) (hgrad : m≤‖fderiv ℝ f x‖) :
    |⟪normal f x,y-x⟫_ℝ| ≤ (M:ℝ)/m*‖y-x‖^2 := by
  have hrem := parametric_taylor_remainder hf hD x y
  rw [hx,hy,sub_self,zero_sub,norm_neg,Real.norm_eq_abs] at hrem
  rw [normal,real_inner_smul_left,abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    norm_scalarGradient,inner_scalarGradient]
  have hgpos : 0<‖fderiv ℝ f x‖ := hm.trans_le hgrad
  have hinv : ‖fderiv ℝ f x‖⁻¹ ≤ m⁻¹ := inv_anti₀ hm hgrad
  calc
    _ ≤ m⁻¹*((M:ℝ)*‖y-x‖^2) := mul_le_mul hinv hrem (abs_nonneg _) (inv_nonneg.mpr hm.le)
    _ = _ := by ring

/-- Two literal distance minimizers on a regular level coincide within m/(2M). -/
theorem regularLevel_minimizers_eq {f : E → ℝ} {M : ℝ≥0} {m a : ℝ}
    (hf : ContDiff ℝ ∞ f) (hD : LipschitzWith M (fderiv ℝ f))
    (hm : 0<m) (hM : 0<(M:ℝ)) {x y z : E}
    (hx : f x=a) (hy : f y=a) (hgrad : m≤‖fderiv ℝ f x‖)
    (hmin : ∀ v, f v=a → dist z x≤dist z v)
    (heq : dist z x=dist z y) (hclose : dist z x<m/(2*(M:ℝ))) : x=y := by
  obtain ⟨t,ht,htdist⟩ := normal_direction_of_level_minimizer hf (hm.trans_le hgrad) hx hmin
  have hch := regularLevel_normal_chord (hf.differentiable (by simp)) hD hm hx hy hgrad
  let b := y-x
  have he : z-x=t • normal f x := by rw [ht]; abel
  have hab : (z-x)-b=z-y := by dsimp [b]; abel
  have hsquare : ‖b‖^2=2*⟪z-x,b⟫_ℝ := by
    have hh := norm_sub_sq_real (z-x) b
    rw [hab,← dist_eq_norm,← dist_eq_norm,← heq] at hh
    nlinarith
  have hpair : ⟪z-x,b⟫_ℝ ≤ |t| *((M:ℝ)/m*‖b‖^2) := by
    rw [he,real_inner_smul_left]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hch (abs_nonneg _))
  have hfactor : 2*|t| *((M:ℝ)/m)<1 := by
    rw [htdist]
    have hc := (lt_div_iff₀ (by positivity : 0<2*(M:ℝ))).mp hclose
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hm).mpr
    nlinarith
  have hzero : ‖b‖^2=0 := by
    by_contra hh
    have hp : 0<‖b‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hh)
    have hh' := mul_pos (sub_pos.mpr hfactor) hp
    nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm

/-- Genuine reach of the compact literal level set. The constant is m/(2M),
where m bounds the gradient below and M>0 bounds its Lipschitz variation. -/
theorem regularLevel_unique_nearest {f : E → ℝ} {M : ℝ≥0} {m a : ℝ}
    (hf : ContDiff ℝ ∞ f) (hD : LipschitzWith M (fderiv ℝ f))
    (hm : 0<m) (hM : 0<(M:ℝ)) (hK : IsCompact {x | f x=a})
    (hgrad : ∀ x, f x=a → m≤‖fderiv ℝ f x‖) :
    ∀ z ∈ thickening (m/(2*(M:ℝ))) {x | f x=a},
      ∃! y, f y=a ∧ dist z y=infDist z {x | f x=a} := by
  intro z hz
  obtain ⟨v,hv,_⟩ := mem_thickening_iff.mp hz
  have hne : {x | f x=a}.Nonempty := ⟨v,hv⟩
  obtain ⟨x,hx,hd⟩ := hK.exists_infDist_eq_dist hne z
  refine ⟨x,⟨hx,hd.symm⟩,?_⟩
  rintro y ⟨hy,hyD⟩
  apply (regularLevel_minimizers_eq hf hD hm hM (z:=z) hx hy (hgrad x hx) _ _ _).symm
  · intro v hv
    rw [← hd]
    exact infDist_le_dist_of_mem hv
  · exact hd.symm.trans hyD.symm
  · rw [← hd]
    exact (mem_thickening_iff_infDist_lt hne).mp hz
end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothLevel.regularLevel_normal_chord,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regularLevel_minimizers_eq,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regularLevel_unique_nearest] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
