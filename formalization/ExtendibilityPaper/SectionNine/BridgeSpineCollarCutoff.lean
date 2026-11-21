import ExtendibilityPaper.SectionNine.RetractionProfile
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A cutoff for extending the marked-face interpolation into a material collar.
The derivative is small after weighting by distance to the fixed face. -/
noncomputable section
open Set Real Filter Metric
open scoped ContDiff Topology
namespace ExtendibilityPaper.SectionNine.BridgeSpine

/-- The transition can be confined to an arbitrarily shallow collar while
making its extra differential, multiplied by depth, arbitrarily small. -/
theorem exists_depth_cutoff {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s, χ s ∈ Icc (0:ℝ) 1) ∧
      (χ =ᶠ[𝓝 0] fun _ => 1) ∧ (∀ s, r ≤ |s| → χ s = 0) ∧
      ∀ s, |s * deriv χ s| ≤ η := by
  obtain ⟨K,hK,bound⟩ := Retraction.step_derivative_bounds
  let L := 2*K/η
  have hL : 0 < L := by dsimp [L]; positivity
  let κ := r^2 * exp (-2*L)
  have hk : 0 < κ := by dsimp [κ]; positivity
  let a (s : ℝ) := (log (r^2) - log (s^2+κ))/L
  have den (s : ℝ) : 0 < s^2+κ := by positivity
  have ha : ContDiff ℝ ∞ a := by
    unfold a
    have hd : ContDiff ℝ ∞ (fun s : ℝ => s^2+κ) := by fun_prop
    exact (contDiff_const.sub (hd.log fun s => (den s).ne')).div_const L
  have ha₀ : a 0=2 := by
    simp only [a,zero_pow (by decide : 2≠0),zero_add,κ,log_mul (pow_ne_zero _ hr.ne')
      (exp_ne_zero _),log_exp]
    field_simp; ring
  let χ := smoothTransition ∘ a
  refine ⟨χ,smoothTransition.contDiff.comp ha,fun s =>
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,?_,?_,?_⟩
  · have near : ∀ᶠ s in 𝓝 0, 1 < a s := ha.continuous.continuousAt
      (lt_mem_nhds (by rw [ha₀]; norm_num))
    exact near.mono fun s hs => smoothTransition.one_of_one_le hs.le
  · intro s hs
    apply smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hL.le
    apply sub_nonpos.mpr
    apply log_le_log (sq_pos_of_pos hr)
    nlinarith [sq_abs s,mul_self_le_mul_self hr.le hs]
  · intro s
    have ds : HasDerivAt (fun z : ℝ => z^2+κ) (2*s) s := by
      simpa using ((hasDerivAt_id s).pow 2).add_const κ
    have da : HasDerivAt a (-((2*s)/(s^2+κ))/L) s := by
      exact ((ds.log (den s).ne').const_sub (log (r^2))).div_const L
    have dc := (((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).differentiable (by simp) (a s)).hasDerivAt.comp s da).deriv
    have val : s * deriv χ s = -(deriv smoothTransition (a s)) * (2*s^2/(s^2+κ))/L := by
      rw [show deriv χ s = _ from dc]
      ring
    have share : 2*s^2/(s^2+κ) ≤ 2 := (div_le_iff₀ (den s)).mpr (by linarith)
    rw [val,abs_div,abs_mul,abs_neg,abs_of_pos hL,abs_of_nonneg (by positivity : 0 ≤ 2*s^2/(s^2+κ))]
    apply (div_le_iff₀ hL).mpr
    calc
      _ ≤ K*2 := mul_le_mul (bound _).1 share (by positivity) hK.le
      _ = η*L := by dsimp [L]; field_simp


/-- Smoothly truncate a displacement vector. The derivative differs from
a scalar between zero and one times the identity by at most the prescribed
error in operator norm, even across the transition to zero. -/
theorem truncate_displacement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r η : ℝ} (hr : 0 < r) (he : 0 < η) :
    ∃ Φ : E → E, ContDiff ℝ ∞ Φ ∧ Φ =ᶠ[𝓝 0] id ∧ (∀ v, ‖Φ v‖ ≤ r) ∧
      ∀ v, ∃ a ∈ Icc (0:ℝ) 1, ∃ L : E →L[ℝ] E, ‖L‖ ≤ η ∧
        HasFDerivAt Φ (a • ContinuousLinearMap.id ℝ E + L) v := by
  obtain ⟨χ,hs,unit,one,off,bound⟩ := exists_depth_cutoff (sq_pos_of_pos hr) (half_pos he)
  let Φ (v : E) := χ (‖v‖^2) • v
  have smooth : ContDiff ℝ ∞ Φ := (hs.comp (contDiff_norm_sq ℝ)).smul contDiff_id
  refine ⟨Φ,smooth,?_,?_,?_⟩
  · have near : Tendsto (fun v : E => ‖v‖^2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_norm.tendsto (0:E)).pow 2)
    filter_upwards [near.eventually one] with v hv
    simp [Φ,show χ (‖v‖^2)=1 from hv]
  · intro v
    by_cases hv : ‖v‖ ≤ r
    · exact (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg v)
        (by rw [Real.norm_eq_abs,abs_of_nonneg (unit _).1]; exact (unit _).2)).trans hv)
    · have hz := off (‖v‖^2) (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg v])
      simpa [Φ,hz] using hr.le
  · intro v
    let s := ‖v‖^2
    let D : E →L[ℝ] ℝ := (deriv χ s) • (2 • innerSL ℝ v)
    let L := D.smulRight v
    have hD : HasFDerivAt (fun x : E => χ (‖x‖^2)) D v :=
      ((hs.differentiable (by simp) s).hasDerivAt.comp_hasFDerivAt v
        (hasStrictFDerivAt_norm_sq v).hasFDerivAt)
    refine ⟨χ s, unit s, L, ?_, hD.smul (hasFDerivAt_id v)⟩
    have hn : ‖2 • innerSL ℝ v‖ ≤ 2*‖v‖ := by
      rw [two_smul,← innerSL_apply_norm ℝ v]
      simpa only [two_mul] using norm_add_le (innerSL ℝ v) (innerSL ℝ v)
    have h := (norm_smul_le (deriv χ s) (2 • innerSL ℝ v)).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    calc
      ‖L‖ = ‖D‖*‖v‖ := ContinuousLinearMap.norm_smulRight_apply D v
      _ ≤ (‖deriv χ s‖*(2*‖v‖))*‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = 2*|s*deriv χ s| := by rw [abs_mul,abs_of_nonneg (sq_nonneg ‖v‖),Real.norm_eq_abs]; dsimp [s]; ring
      _ ≤ η := by linarith [bound s]
end ExtendibilityPaper.SectionNine.BridgeSpine
