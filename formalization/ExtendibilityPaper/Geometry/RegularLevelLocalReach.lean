import ExtendibilityPaper.Geometry.RegularLevelReach
import ExtendibilityPaper.Geometry.SmoothDistanceTube
import ExtendibilityPaper.Geometry.SmoothLevelNearestPoint

/-! # Reach from derivative control on a convex domain

Lipschitz control of the actual derivative on a convex domain containing the
whole level gives a quadratic normal chord estimate. Nearest-point normality is derived by the existing implicit
function theorem, and compactness supplies existence. No reach or normality
certificate is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped InnerProductSpace ContDiff NNReal
namespace ExtendibilityPaper.Geometry.SmoothLevel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The actual Taylor remainder only uses derivative control on the segment. -/
theorem convex_taylor_remainder {f : E → ℝ} {M : ℝ≥0} {S : Set E}
    (hf : Differentiable ℝ f) (hD : LipschitzOnWith M (fderiv ℝ f) S)
    (hS : Convex ℝ S) {x y : E} (hx : x∈S) (hy : y∈S) :
    ‖f y-f x-(fderiv ℝ f x) (y-x)‖ ≤ (M:ℝ)*‖y-x‖^2 := by
  have hseg : segment ℝ x y ⊆ S := hS.segment_subset hx hy
  have hd (z : E) (_hz : z ∈ segment ℝ x y) :
      HasFDerivWithinAt (fun u => f u-(fderiv ℝ f x) u)
        (fderiv ℝ f z-fderiv ℝ f x) (segment ℝ x y) z :=
    ((hf z).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt
  have hb (z : E) (hz : z∈segment ℝ x y) :
      ‖fderiv ℝ f z-fderiv ℝ f x‖ ≤ (M:ℝ)*‖y-x‖ := by
    have hh := hD.dist_le_mul z (hseg hz) x hx
    simp only [dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) M.coe_nonneg)
  have hh := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hd hb (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  convert hh using 1
  · congr 1
    rw [map_sub]
    abel
  · ring

/-- The constructed normalized gradient has a global quadratic normal chord bound. -/
theorem regularLevelLocal_normal_chord {f : E → ℝ} {M : ℝ≥0} {m a : ℝ} {S : Set E}
    (hf : Differentiable ℝ f) (hD : LipschitzOnWith M (fderiv ℝ f) S)
    (hS : Convex ℝ S) (hlevel : {x | f x=a} ⊆ S) (hm : 0<m)
    {x y : E} (hx : f x=a) (hy : f y=a) (hgrad : m≤‖fderiv ℝ f x‖) :
    |⟪normal f x,y-x⟫_ℝ| ≤ (M:ℝ)/m*‖y-x‖^2 := by
  have hrem := convex_taylor_remainder hf hD hS (hlevel hx) (hlevel hy)
  rw [hx,hy,sub_self,zero_sub,norm_neg,Real.norm_eq_abs] at hrem
  rw [normal,real_inner_smul_left,abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    norm_scalarGradient,inner_scalarGradient]
  have hgpos : 0<‖fderiv ℝ f x‖ := hm.trans_le hgrad
  have hinv : ‖fderiv ℝ f x‖⁻¹ ≤ m⁻¹ := inv_anti₀ hm hgrad
  calc
    _ ≤ m⁻¹*((M:ℝ)*‖y-x‖^2) := mul_le_mul hinv hrem (abs_nonneg _) (inv_nonneg.mpr hm.le)
    _ = _ := by ring

/-- Two literal distance minimizers on a regular level coincide within m/(2M). -/
theorem regularLevelLocal_minimizers_eq {f : E → ℝ} {M : ℝ≥0} {m a : ℝ} {S : Set E}
    (hf : ContDiff ℝ ∞ f) (hD : LipschitzOnWith M (fderiv ℝ f) S)
    (hS : Convex ℝ S) (hlevel : {x | f x=a} ⊆ S)
    (hm : 0<m) (hM : 0<(M:ℝ)) {x y z : E}
    (hx : f x=a) (hy : f y=a) (hgrad : m≤‖fderiv ℝ f x‖)
    (hmin : ∀ v, f v=a → dist z x≤dist z v)
    (heq : dist z x=dist z y) (hclose : dist z x<m/(2*(M:ℝ))) : x=y := by
  obtain ⟨t,ht,htdist⟩ := normal_direction_of_level_minimizer hf (hm.trans_le hgrad) hx hmin
  have hch := regularLevelLocal_normal_chord (hf.differentiable (by simp)) hD hS hlevel hm hx hy hgrad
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
theorem regularLevelLocal_unique_nearest {f : E → ℝ} {M : ℝ≥0} {m a : ℝ} {S : Set E}
    (hf : ContDiff ℝ ∞ f) (hD : LipschitzOnWith M (fderiv ℝ f) S)
    (hS : Convex ℝ S) (hlevel : {x | f x=a} ⊆ S)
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
  apply (regularLevelLocal_minimizers_eq hf hD hS hlevel hm hM (z:=z) hx hy (hgrad x hx) _ _ _).symm
  · intro v hv
    rw [← hd]
    exact infDist_le_dist_of_mem hv
  · exact hd.symm.trans hyD.symm
  · rw [← hd]
    exact (mem_thickening_iff_infDist_lt hne).mp hz
/-- The actual normalized-gradient normal offsets are injective on the
whole open strip of depth m/(4M); no strip certificate is assumed. -/
theorem regularLevelLocal_normalOffset_injOn {f : E → ℝ} {M : ℝ≥0}
    {m a : ℝ} {S : Set E}
    (hf : Differentiable ℝ f) (hD : LipschitzOnWith M (fderiv ℝ f) S)
    (hS : Convex ℝ S) (hlevel : {x | f x=a} ⊆ S)
    (hm : 0<m) (hM : 0<(M:ℝ))
    (hgrad : ∀ x, f x=a → m≤‖fderiv ℝ f x‖) :
    InjOn (fun p : E×ℝ => p.1+p.2 • normal f p.1)
      ({x | f x=a} ×ˢ Ioo (-(m/(4*(M:ℝ)))) (m/(4*(M:ℝ)))) := by
  apply normalOffset_injOn_of_short_chord_bound (C := (M:ℝ)/m) (normal f)
    (by positivity)
  · have he : 2*(m/(4*(M:ℝ)))*((M:ℝ)/m)=(1/2:ℝ) := by
      field_simp
      ring
    rw [he]
    norm_num
  · intro x hx
    exact norm_normal f (hm.trans_le (hgrad x hx))
  · intro x hx y hy _hxy
    exact regularLevelLocal_normal_chord hf hD hS hlevel hm hx hy (hgrad x hx)

/-- Subtype form for the literal normal-tube APIs used to construct collars. -/
theorem regularLevelLocal_normalMap_injOn {f : E → ℝ} {M : ℝ≥0}
    {m a : ℝ} {S : Set E}
    (hf : Differentiable ℝ f) (hD : LipschitzOnWith M (fderiv ℝ f) S)
    (hS : Convex ℝ S) (hlevel : {x | f x=a} ⊆ S)
    (hm : 0<m) (hM : 0<(M:ℝ))
    (hgrad : ∀ x, f x=a → m≤‖fderiv ℝ f x‖) :
    InjOn (NormalTube.normalMap (Subtype.val : {x : E // f x=a} → E)
      (fun x => normal f x.val))
      (univ ×ˢ Ioo (-(m/(4*(M:ℝ)))) (m/(4*(M:ℝ)))) := by
  rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ he
  have hi := regularLevelLocal_normalOffset_injOn hf hD hS hlevel hm hM hgrad
    (show (x.val,t)∈_ from ⟨x.property,ht⟩)
    (show (y.val,s)∈_ from ⟨y.property,hs⟩) he
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun p : E×ℝ => p.1) hi
  · exact congrArg (fun p : E×ℝ => p.2) hi

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothLevel.regularLevelLocal_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothLevel.convex_taylor_remainder,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regularLevelLocal_normalOffset_injOn,``ExtendibilityPaper.Geometry.SmoothLevel.regularLevelLocal_normal_chord,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regularLevelLocal_minimizers_eq,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regularLevelLocal_unique_nearest] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
