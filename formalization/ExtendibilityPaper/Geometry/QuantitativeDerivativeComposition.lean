import ExtendibilityPaper.Geometry.SmoothMaximum
import Mathlib.Analysis.Calculus.MeanValue

/-! # Quantitative chain rule on an actual domain

The derivative of the composition is derived by the chain rule. Bounds on
input maps suffice; no derivative certificate for the composite is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric ContinuousLinearMap
open scoped NNReal
namespace ExtendibilityPaper.Geometry
variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A quantitative chain rule. The outer derivative is controlled only on
 the actual image, and convexity is unnecessary when input Lipschitz control
 is already supplied. -/
theorem fderiv_comp_lipschitzOn {F : E → G} {H : G → V} {S : Set E}
    {K L M B N : ℝ≥0} (hF : Differentiable ℝ F) (hH : Differentiable ℝ H)
    (hFLip : LipschitzOnWith K F S) (hFD : ∀ x∈S, ‖fderiv ℝ F x‖≤(L:ℝ))
    (hFDLip : LipschitzOnWith M (fderiv ℝ F) S)
    (hHD : ∀ x∈F '' S, ‖fderiv ℝ H x‖≤(B:ℝ))
    (hHDLip : LipschitzOnWith N (fderiv ℝ H) (F '' S)) :
    LipschitzOnWith (N*K*L+B*M) (fderiv ℝ (H ∘ F)) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [fderiv_comp x (hH (F x)) (hF x),fderiv_comp y (hH (F y)) (hF y),dist_eq_norm]
  let Ax := fderiv ℝ H (F x)
  let Ay := fderiv ℝ H (F y)
  let Dx := fderiv ℝ F x
  let Dy := fderiv ℝ F y
  have he : Ax.comp Dx-Ay.comp Dy=(Ax-Ay).comp Dx+Ay.comp (Dx-Dy) := by
    ext v
    simp only [comp_apply,sub_apply,add_apply,map_sub]
    abel
  have hA : ‖Ax-Ay‖≤(N:ℝ)*((K:ℝ)*dist x y) := by
    simpa only [dist_eq_norm] using (hHDLip.dist_le_mul (F x) ⟨x,hx,rfl⟩ (F y) ⟨y,hy,rfl⟩).trans
      (mul_le_mul_of_nonneg_left (hFLip.dist_le_mul x hx y hy) N.coe_nonneg)
  have hD : ‖Dx-Dy‖≤(M:ℝ)*dist x y := by simpa only [dist_eq_norm] using hFDLip.dist_le_mul x hx y hy
  have h1 : ‖(Ax-Ay).comp Dx‖≤((N:ℝ)*((K:ℝ)*dist x y))*(L:ℝ) :=
    (opNorm_comp_le _ _).trans (mul_le_mul hA (hFD x hx) (norm_nonneg _) (by positivity))
  have h2 : ‖Ay.comp (Dx-Dy)‖≤(B:ℝ)*((M:ℝ)*dist x y) :=
    (opNorm_comp_le _ _).trans
      (mul_le_mul (hHD (F y) ⟨y,hy,rfl⟩) hD (norm_nonneg _) B.coe_nonneg)
  change ‖Ax.comp Dx-Ay.comp Dy‖≤_
  rw [he]
  have hh := (norm_add_le _ _).trans (add_le_add h1 h2)
  convert hh using 1
  push_cast
  ring

/-- Convex-domain version deriving input Lipschitz control from its actual derivative. -/
theorem fderiv_comp_lipschitzOn_convex {F : E → G} {H : G → V} {S : Set E}
    {L M B N : ℝ≥0} (hF : Differentiable ℝ F) (hH : Differentiable ℝ H)
    (hS : Convex ℝ S) (hFD : ∀ x∈S, ‖fderiv ℝ F x‖≤(L:ℝ))
    (hFDLip : LipschitzOnWith M (fderiv ℝ F) S)
    (hHD : ∀ x∈F '' S, ‖fderiv ℝ H x‖≤(B:ℝ))
    (hHDLip : LipschitzOnWith N (fderiv ℝ H) (F '' S)) :
    LipschitzOnWith (N*L*L+B*M) (fderiv ℝ (H ∘ F)) S :=
  fderiv_comp_lipschitzOn hF hH
    (hS.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => hF x) hFD)
    hFD hFDLip hHD hHDLip

/-- Actual smooth-maximum derivatives have norm at most one in the maximum norm. -/
theorem smoothMaximum_derivative_norm_le_one {η : ℝ} (hη : 0<η) (p : ℝ×ℝ) :
    ‖fderiv ℝ (fun q : ℝ×ℝ => smoothMaximum η q.1 q.2) p‖≤1 := by
  apply opNorm_le_bound _ (by norm_num)
  intro v
  rw [smoothMaximum_fderiv_apply,Real.norm_eq_abs,one_mul]
  obtain ⟨hL,_hL1,hR,_hR1,hSum⟩ := smoothMaximum_weights hη p.1 p.2
  have h1 : |v.1|≤‖v‖ := norm_fst_le v
  have h2 : |v.2|≤‖v‖ := norm_snd_le v
  calc
    _ ≤ |smoothMaximumLeftWeight η p.1 p.2*v.1|+
        |smoothMaximumRightWeight η p.1 p.2*v.2| := abs_add_le _ _
    _ = smoothMaximumLeftWeight η p.1 p.2*|v.1|+
        smoothMaximumRightWeight η p.1 p.2*|v.2| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hL,abs_of_nonneg hR]
    _ ≤ (smoothMaximumLeftWeight η p.1 p.2+smoothMaximumRightWeight η p.1 p.2)*‖v‖ := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hL,mul_le_mul_of_nonneg_left h2 hR]
    _ = _ := by rw [hSum,one_mul]

/-- Smooth-maximum specialization for any genuine pair-valued inner function. -/
theorem smoothMaximum_comp_fderiv_lipschitz {F : E → ℝ×ℝ} {S : Set E}
    {L M : ℝ≥0} {η : ℝ} (hη : 0<η) (hF : Differentiable ℝ F)
    (hS : Convex ℝ S) (hFD : ∀ x∈S, ‖fderiv ℝ F x‖≤(L:ℝ))
    (hFDLip : LipschitzOnWith M (fderiv ℝ F) S) :
    LipschitzOnWith ((2*smoothMaximumDerivativeConstant/⟨η,hη.le⟩)*L*L+M)
      (fderiv ℝ (fun x => smoothMaximum η (F x).1 (F x).2)) S := by
  simpa only [one_mul,Function.comp_def] using
    fderiv_comp_lipschitzOn_convex (B:=1) hF
      (fun p => (smoothMaximum_hasFDerivAt η p).differentiableAt) hS hFD hFDLip
      (fun p _ => smoothMaximum_derivative_norm_le_one hη p)
      (smoothMaximum_fderiv_lipschitz hη).lipschitzOnWith
/-- Pairing two scalar inputs retains their common derivative bounds in the
ordinary maximum norm; the full smooth-maximum chain rule is then automatic. -/
theorem smoothMaximum_scalar_comp_fderiv_lipschitz {f g : E → ℝ} {S : Set E}
    {L M : ℝ≥0} {η : ℝ} (hη : 0<η)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hS : Convex ℝ S)
    (hfD : ∀ x∈S, ‖fderiv ℝ f x‖≤(L:ℝ))
    (hgD : ∀ x∈S, ‖fderiv ℝ g x‖≤(L:ℝ))
    (hfLip : LipschitzOnWith M (fderiv ℝ f) S)
    (hgLip : LipschitzOnWith M (fderiv ℝ g) S) :
    LipschitzOnWith ((2*smoothMaximumDerivativeConstant/⟨η,hη.le⟩)*L*L+M)
      (fderiv ℝ (fun x => smoothMaximum η (f x) (g x))) S := by
  have hp (x : E) : fderiv ℝ (fun y => (f y,g y)) x=
      (fderiv ℝ f x).prod (fderiv ℝ g x) := ((hf x).hasFDerivAt.prodMk (hg x).hasFDerivAt).fderiv
  apply smoothMaximum_comp_fderiv_lipschitz hη (hf.prodMk hg) hS
  · intro x hx
    rw [hp]
    apply opNorm_le_bound _ L.coe_nonneg
    intro v
    rw [prod_apply,Prod.norm_def]
    apply max_le
    · exact ((fderiv ℝ f x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hfD x hx) (norm_nonneg _))
    · exact ((fderiv ℝ g x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hgD x hx) (norm_nonneg _))
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,hp,hp]
    apply opNorm_le_bound _ (by positivity)
    intro v
    change ‖((fderiv ℝ f x) v-(fderiv ℝ f y) v,
      (fderiv ℝ g x) v-(fderiv ℝ g y) v)‖≤_
    rw [Prod.norm_def]
    apply max_le
    · have hb : ‖fderiv ℝ f x-fderiv ℝ f y‖≤(M:ℝ)*dist x y := by
        simpa only [dist_eq_norm] using hfLip.dist_le_mul x hx y hy
      exact ((fderiv ℝ f x-fderiv ℝ f y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    · have hb : ‖fderiv ℝ g x-fderiv ℝ g y‖≤(M:ℝ)*dist x y := by
        simpa only [dist_eq_norm] using hgLip.dist_le_mul x hx y hy
      exact ((fderiv ℝ g x-fderiv ℝ g y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.fderiv_comp_lipschitzOn,
      ``ExtendibilityPaper.Geometry.fderiv_comp_lipschitzOn_convex,
      ``ExtendibilityPaper.Geometry.smoothMaximum_derivative_norm_le_one,
      ``ExtendibilityPaper.Geometry.smoothMaximum_comp_fderiv_lipschitz,
      ``ExtendibilityPaper.Geometry.smoothMaximum_scalar_comp_fderiv_lipschitz] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
