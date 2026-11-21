import ExtendibilityPaper.Geometry.RoundBallTameSphere

/-! The radius-two coordinate ball in the sphere atlas is precisely a
geometric hemisphere. The factor two is part of mathlib's chart convention. -/
noncomputable section
open Set Metric
open scoped InnerProductSpace Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {m : ℕ}

theorem chart_hemisphere (pole : RoundBall.Boundary (m+1)) :
    (chartAt (Ambient m) pole).symm '' closedBall 0 2 =
      {n : RoundBall.Boundary (m+1) | 0 ≤ ⟪pole.val,n.val⟫_ℝ} := by
  let : Fact (Module.finrank ℝ (Ambient (m+1))=m+1) := ⟨by simp [Ambient]⟩
  let c := stereographic' m (-pole)
  change c.symm '' closedBall 0 2=_
  have hn := mem_sphere_zero_iff_norm.mp (-pole).property
  have criterion (x : Ambient m) : 0 ≤ ⟪pole.val,(c.symm x).val⟫_ℝ ↔ ‖x‖≤2 := by
    let U : (ℝ ∙ (-pole).val)ᗮ ≃ₗᵢ[ℝ] Ambient m := (OrthonormalBasis.fromOrthogonalSpanSingleton m (ne_zero_of_mem_unit_sphere (-pole))).repr
    have ortho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (U.symm x).property
    have size : ‖(U.symm x).val‖=‖x‖ := U.symm.norm_map x
    have opposite : ⟪(-pole).val,(c.symm x).val⟫_ℝ=(‖x‖^2+4)⁻¹*(‖x‖^2-4) := by
      rw [show (c.symm x).val=_ from stereographic'_symm_apply (-pole) x]
      change ⟪(-pole).val,(‖(U.symm x).val‖^2+4)⁻¹ • (4:ℝ) • (U.symm x).val +
        (‖(U.symm x).val‖^2+4)⁻¹ • (‖(U.symm x).val‖^2-4) • (-pole).val⟫_ℝ=_
      simp only [inner_add_right,real_inner_smul_right,ortho,mul_zero,zero_add,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,size]
    change ⟪-pole.val,(c.symm x).val⟫_ℝ=_ at opposite
    rw [inner_neg_left] at opposite
    have pos : 0<(‖x‖^2+4)⁻¹ := by positivity
    have test : (‖x‖^2+4)⁻¹*(‖x‖^2-4) ≤ 0 ↔ ‖x‖≤2 := by
      constructor
      · intro h
        by_contra! outside
        exact (not_lt_of_ge h) (mul_pos pos (by nlinarith [sq_nonneg (‖x‖-2)]))
      · intro h
        have sq := (sq_le_sq₀ (norm_nonneg x) (by norm_num : (0:ℝ)≤2)).mpr h
        exact mul_nonpos_of_nonneg_of_nonpos pos.le (by linarith)
    rw [←test,←opposite,neg_nonpos]
  ext n
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (criterion x).mpr (mem_closedBall_zero_iff.mp hx)
  · intro h
    change 0 ≤ ⟪pole.val,n.val⟫_ℝ at h
    have src : n∈c.source := by
      rw [show c.source={-pole}ᶜ from stereographic'_source _]
      intro eq
      have e := mem_singleton_iff.mp eq
      subst n
      change 0 ≤ ⟪pole.val,-pole.val⟫_ℝ at h
      rw [inner_neg_right,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp pole.property] at h
      norm_num at h
    refine ⟨c n,mem_closedBall_zero_iff.mpr ((criterion _).mp ?_),c.left_inv src⟩
    simpa only [c.left_inv src] using h
end ExtendibilityPaper.SectionNine.BridgeSpine
