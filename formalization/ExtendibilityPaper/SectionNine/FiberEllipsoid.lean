import ExtendibilityPaper.Geometry.SmoothRadialDiffeomorph

/-! A framed ellipsoid deforms smoothly to a round ball while staying
inside that ball. The parametrization need not preserve orientation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeDisk
open Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (A : E ≃L[ℝ] E) (K : ℝ)

private def amplitude (x : E) : ℝ := K*‖x‖/‖A x‖-1

omit [FiniteDimensional ℝ E] in
private theorem amplitude_nonneg (hK : ‖(A : E→L[ℝ]E)‖ ≤ K) {x : E} (hx : x≠0) :
    0 ≤ amplitude A K x := by
  have hy := norm_pos_iff.mpr ((A.map_ne_zero_iff).mpr hx)
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hy).mpr
  rw [one_mul]
  exact ((A : E→L[ℝ]E).le_opNorm x).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg x))

omit [FiniteDimensional ℝ E] in
private theorem amplitude_smul (u : ℝ) (hu : 0<u) (x : E) :
    amplitude A K (u • x) = amplitude A K x := by
  simp only [amplitude,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hu]
  rw [← mul_assoc, mul_comm K u,mul_assoc,mul_div_mul_left _ _ hu.ne']

omit [FiniteDimensional ℝ E] in
private theorem amplitude_smooth {x : E} (hx : x≠0) : ContDiffAt ℝ ∞ (amplitude A K) x := by
  exact ((contDiffAt_const.mul (contDiffAt_norm ℝ hx)).div
    (A.contDiff.contDiffAt.norm ℝ ((A.map_ne_zero_iff).mpr hx))
    (norm_ne_zero_iff.mpr ((A.map_ne_zero_iff).mpr hx))).sub contDiffAt_const

def roundEllipsoid (t : ℝ) (x : E) : E :=
  A (SmoothRadial.radialMap 1 (fun y => t*amplitude A K y) x)

omit [FiniteDimensional ℝ E] in
/-- A single jointly smooth formula for the moving framed disk. -/
theorem smooth_roundEllipsoid : ContDiff ℝ ∞ (fun z : ℝ×E => roundEllipsoid A K z.1 z.2) := by
  have he (t : ℝ) (x : E) : roundEllipsoid A K t x =
      A ((1+t*(SmoothRadial.coefficient 1 (amplitude A K) x-1)) • x) := by
    apply congrArg A
    apply congrArg (fun c : ℝ => c • x)
    unfold SmoothRadial.coefficient
    ring
  simp only [he]
  exact A.contDiff.comp ((contDiff_const.add (contDiff_fst.mul
    (((SmoothRadial.contDiff_coefficient _ (fun _ hx => amplitude_smooth A K hx)).comp
      contDiff_snd).sub contDiff_const))).smul contDiff_snd)

omit [FiniteDimensional ℝ E] in
theorem roundEllipsoid_bijective (hK : ‖(A : E→L[ℝ]E)‖ ≤ K) {t : ℝ} (ht : 0≤t) :
    Function.Bijective (roundEllipsoid A K t) := by
  have hnon (x : E) (hx : x≠0) := mul_nonneg ht (amplitude_nonneg A K hK hx)
  have hhom (u : ℝ) (hu : 0<u) (x : E) : t*amplitude A K (u • x)=t*amplitude A K x := by
    rw [amplitude_smul A K u hu]
  exact A.bijective.comp ⟨SmoothRadial.radialMap_injective zero_lt_one hnon hhom,
    SmoothRadial.radialMap_surjective zero_lt_one hnon hhom⟩

theorem roundEllipsoid_regular (hK : ‖(A : E→L[ℝ]E)‖ ≤ K) {t : ℝ} (ht : 0≤t) (x : E) :
    Function.Bijective (fderiv ℝ (roundEllipsoid A K t) x) := by
  have hnon (y : E) (hy : y≠0) := mul_nonneg ht (amplitude_nonneg A K hK hy)
  have hhom (u : ℝ) (hu : 0<u) (y : E) : t*amplitude A K (u • y)=t*amplitude A K y := by
    rw [amplitude_smul A K u hu]
  have hs (y : E) (hy : y≠0) : ContDiffAt ℝ ∞ (fun w => t*amplitude A K w) y :=
    contDiffAt_const.mul (amplitude_smooth A K hy)
  have hd := A.toContinuousLinearMap.hasFDerivAt.comp x
    (((SmoothRadial.contDiff_radialMap 1 hs).differentiable (by simp) x).hasFDerivAt)
  rw [show fderiv ℝ (roundEllipsoid A K t) x = _ from hd.fderiv]
  exact A.bijective.comp (SmoothRadial.radialMap_fderiv_bijective zero_lt_one hnon hhom hs x)

omit [FiniteDimensional ℝ E] in
@[simp] theorem roundEllipsoid_zero (x : E) : roundEllipsoid A K 0 x = A x := by
  simp [roundEllipsoid,SmoothRadial.radialMap,SmoothRadial.coefficient]

omit [FiniteDimensional ℝ E] in
private theorem final_norm (hk : 0≤K) {x : E} (hx : 1≤‖x‖) : ‖roundEllipsoid A K 1 x‖ = K*‖x‖ := by
  have hx₀ : x≠0 := by intro h; rw [h,norm_zero] at hx; linarith
  have hy := norm_pos_iff.mpr ((A.map_ne_zero_iff).mpr hx₀)
  rw [roundEllipsoid,SmoothRadial.radialMap,SmoothRadial.coefficient_large _ _ hx,map_smul,norm_smul]
  simp only [amplitude,one_mul,add_sub_cancel,Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  have hne : ‖A x‖≠0 := hy.ne'
  field_simp [hne]

omit [FiniteDimensional ℝ E] in
theorem roundEllipsoid_enclosed (hK : ‖(A : E→L[ℝ]E)‖ ≤ K) (t : I) :
    MapsTo (roundEllipsoid A K t) (closedBall 0 1) (closedBall 0 K) := by
  intro x hx
  have hK₀ := (norm_nonneg (A : E→L[ℝ]E)).trans hK
  have hx₁ : ‖x‖≤1 := by simpa using hx
  by_cases hx₀ : x=0
  · subst x
    simpa [roundEllipsoid] using hK₀
  have hy := norm_pos_iff.mpr ((A.map_ne_zero_iff).mpr hx₀)
  have hD := amplitude_nonneg A K hK hx₀
  have hprod := mul_le_mul (Real.smoothTransition.le_one (4*‖x‖^2-1)) t.property.2 t.property.1 (by norm_num)
  have hcoef : SmoothRadial.coefficient 1 (fun y => t.val*amplitude A K y) x ≤ K*‖x‖/‖A x‖ := by
    unfold SmoothRadial.coefficient
    rw [←mul_assoc]
    have := mul_le_mul_of_nonneg_right hprod hD
    unfold amplitude at *
    linarith
  change dist (A (SmoothRadial.coefficient 1 (fun y => t.val*amplitude A K y) x • x)) 0 ≤ K
  rw [dist_zero_right,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (SmoothRadial.coefficient_pos zero_lt_one (fun y hy => mul_nonneg t.property.1 (amplitude_nonneg A K hK hy)) x)]
  exact ((le_div_iff₀ hy).mp hcoef).trans (mul_le_of_le_one_right hK₀ hx₁)

omit [FiniteDimensional ℝ E] in
theorem roundEllipsoid_one_image {K : ℝ} (hK : ‖(A : E→L[ℝ]E)‖ ≤ K) (hK₀ : 0<K) :
    roundEllipsoid A K 1 '' closedBall 0 1 = closedBall 0 K := by
  apply Subset.antisymm
  · exact (roundEllipsoid_enclosed A K hK 1).image_subset
  · intro y hy
    obtain ⟨x,rfl⟩ := (roundEllipsoid_bijective A K hK (t:=1) (by norm_num)).surjective y
    refine ⟨x,?_,rfl⟩
    by_contra h
    have hx : 1<‖x‖ := by simpa using h
    have hb : ‖roundEllipsoid A K 1 x‖≤K := by simpa using hy
    rw [final_norm A K hK₀.le hx.le] at hb
    nlinarith

end ExtendibilityPaper.SectionNine.BridgeDisk
