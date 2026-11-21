import ExtendibilityPaper.Geometry.CompactTranslationIsotopy

/-! A compact ambient motion that is a literal translation on the entire
inner ball at every time. This retains the moving hole's full normal collar. -/
noncomputable section
open Set Metric
open scoped ContDiff Manifold NNReal
namespace ExtendibilityPaper.SectionEleven

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
open Geometry

/-- The core radius is arbitrary. The exterior support is chosen afterwards
and the displacement at every time is the smooth interpolation of q - p. -/
theorem exists_round_translation (p q : E) (core : ℝ) :
    ∃ B : ℝ, core < B ∧ ∃ I : ℝ → E ≃ₘ[ℝ] E,
      ContDiff ℝ ∞ (fun z : ℝ × E => I z.1 z.2) ∧ (∀ x, I 0 x = x) ∧
      (∀ u x, x ∈ closedBall p core → I u x = x + Real.smoothTransition u • (q-p)) ∧
      (∀ u x, x ∉ ball p B → I u x = x) := by
  let ρ:ContDiffBump (0:E):=⟨1,2,by norm_num,by norm_num⟩
  obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport
    ρ.hasCompactSupport (ρ.contDiff:ContDiff ℝ ∞ ρ) (by simp)
  let R:ℝ:=max 1 core+2*(K:ℝ)*‖q-p‖
  have hR1:1≤R:=by
    have hh:0≤2*(K:ℝ)*‖q-p‖:=by positivity
    dsimp [R]
    linarith [le_max_left (1:ℝ) core]
  have hRcore : core ≤ R := by
    dsimp [R]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  have hR:0<R:=lt_of_lt_of_le zero_lt_one hR1
  let χ:E→ℝ:=fun x=>ρ (R⁻¹ • (x-p))
  have hχ:ContDiff ℝ ∞ χ:=ρ.contDiff.comp
    (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hχlip (x y:E):dist (χ x) (χ y)≤(K:ℝ)/R*dist x y:=by
    simpa only [χ,dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
      dist_sub_right,div_eq_mul_inv,mul_assoc] using
      hK.dist_le_mul (R⁻¹ • (x-p)) (R⁻¹ • (y-p))
  have hratio:(K:ℝ)/R*‖q-p‖≤1/2:=by
    calc
      _=((K:ℝ)*‖q-p‖)/R:=by ring
      _≤1/2:=(div_le_iff₀ hR).mpr (by dsimp [R]; nlinarith [le_max_left (1:ℝ) core])
  let G:E→E:=fun x=>x+χ x • (q-p)
  have hG:ContDiff ℝ ∞ G:=contDiff_id.add (hχ.smul contDiff_const)
  have hLip:LipschitzWith (1/2) (fun x=>G x-x):=by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [G,add_sub_cancel_left,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    change dist (χ x • (q-p)) (χ y • (q-p))≤(1/2:ℝ)*dist x y
    calc
      _=dist (χ x) (χ y)*‖q-p‖:=by
        simp only [dist_eq_norm,←sub_smul,norm_smul]
      _≤((K:ℝ)/R*dist x y)*‖q-p‖:=
        mul_le_mul_of_nonneg_right (hχlip x y) (norm_nonneg _)
      _=((K:ℝ)/R*‖q-p‖)*dist x y:=by ring
      _≤(1/2)*dist x y:=mul_le_mul_of_nonneg_right hratio dist_nonneg
  let I := SmoothNearIdentityIsotopy.diffeomorph G (by norm_num : (1/2:ℝ≥0)<1) hLip hG
  refine ⟨2*R, by linarith, I, SmoothNearIdentityIsotopy.contDiff_familyMap hG,
    SmoothNearIdentityIsotopy.familyMap_zero G, ?_, ?_⟩
  · intro u x hx
    have hxR:‖x-p‖≤R:=(show ‖x-p‖≤core by simpa only [mem_closedBall,dist_eq_norm] using hx).trans hRcore
    have hχone:χ x=1:=by
      apply ρ.one_of_mem_closedBall
      change dist (R⁻¹ • (x-p)) 0≤1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
      exact (inv_mul_le_iff₀ hR).mpr (by simpa only [mul_one] using hxR)
    change x + Real.smoothTransition u • ((x+χ x • (q-p))-x) = _
    rw [hχone,one_smul,add_sub_cancel_left]
  · intro u x hx
    apply SmoothNearIdentityIsotopy.familyMap_fixed
    have hxR:2*R≤‖x-p‖:=by simpa only [mem_ball,dist_eq_norm,not_lt] using hx
    have hχzero:χ x=0:=by
      apply ρ.zero_of_le_dist
      change 2≤dist (R⁻¹ • (x-p)) 0
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
      exact (le_inv_mul_iff₀ hR).mpr (by simpa only [mul_comm R] using hxR)
    simp only [G,hχzero,zero_smul,add_zero]

end ExtendibilityPaper.SectionEleven
