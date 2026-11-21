import ExtendibilityPaper.Geometry.RoundBallTameSphere
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A smooth defining function for the unit sphere has strictly positive
inward radial derivative when it is nonnegative on the inside. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

theorem inward_radial_slope (F : Ambient d → ℝ) (n : RoundBall.Boundary d)
    (diff : DifferentiableAt ℝ F n.val)
    (wall : ∀ x : RoundBall.Boundary d, F x.val=0)
    (regular : fderiv ℝ F n.val ≠ 0)
    (inward : ∀ᶠ s in 𝓝[>] (0:ℝ), 0≤F ((1-s) • n.val)) :
    0<fderiv ℝ F n.val (-n.val) := by
  let L := fderiv ℝ F n.val
  let ray (s : ℝ) := n.val+s • (-n.val)
  have hRay : HasDerivAt ray (-n.val) 0 := by
    convert! (hasDerivAt_const (0:ℝ) n.val).add ((hasDerivAt_id (x:=(0:ℝ))).smul_const (-n.val)) using 1
    simp
  have hr0 : ray 0=n.val := by simp [ray]
  have hd := ((show HasFDerivAt F L (ray 0) from hr0.symm ▸ diff.hasFDerivAt).comp_hasDerivAt 0 hRay)
  have sign : 0≤L (-n.val) := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [inward,self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with s hh hp
    have arg : ray s=(1-s) • n.val := by unfold ray; rw [sub_smul,one_smul,smul_neg,sub_eq_add_neg]
    simp only [Function.comp_apply,zero_add,hr0,wall,sub_zero,arg,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hp.le) hh
  have tangent (v : Ambient d) (hv : ⟪v,n.val⟫_ℝ=0) : L v=0 := by
    have hmem := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hv
    rw [←range_mvfderiv_subtypeVal (n:=d-1) n] at hmem
    obtain ⟨u,hu⟩ := hmem
    have hd := diff.hasFDerivAt.hasMFDerivAt.comp n
      ((RoundBall.contMDiff_boundary_coe d).mdifferentiableAt (by simp)).hasMFDerivAt
    have hconst : F ∘ (Subtype.val : RoundBall.Boundary d → Ambient d)=fun _ => 0 := funext wall
    have eq := hd.mfderiv
    rw [hconst,mfderiv_const] at eq
    have he := congrArg (fun J : TangentSpace (𝓡 (d-1)) n →L[ℝ] ℝ => J u) eq
    change 0 = L (mvfderiv (𝓡 (d-1)) (Subtype.val : RoundBall.Boundary d → Ambient d) n u) at he
    exact hu ▸ he.symm
  apply lt_of_le_of_ne sign
  intro zero
  have lz : L n.val=0 := by rw [map_neg] at zero; linarith
  apply regular
  apply ContinuousLinearMap.ext
  intro v
  let a := ⟪v,n.val⟫_ℝ
  have vv : ⟪v-a • n.val,n.val⟫_ℝ=0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp n.property,one_pow,mul_one,sub_self]
  have zz := tangent (v-a • n.val) vv
  rw [map_sub,map_smul,lz,smul_zero,sub_zero] at zz
  exact zz

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.inward_radial_slope
