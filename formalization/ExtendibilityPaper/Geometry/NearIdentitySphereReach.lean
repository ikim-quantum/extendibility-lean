import ExtendibilityPaper.Geometry.SmoothNearIdentity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Quantitative normal–chord control for a near-identity sphere

The estimate below is an actual analytic step toward reach: no nearest-point
uniqueness or reach certificate is assumed. A Lipschitz derivative gives a
quadratic Taylor remainder, and the sphere's radial chord component is
quadratic as well.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped InnerProductSpace NNReal
namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A coarse quadratic Taylor estimate, sufficient for dimension-free reach bounds. -/
theorem norm_taylor_remainder_le_lipschitz_fderiv {g : E → E} {M : ℝ≥0}
    (hg : Differentiable ℝ g) (hD : LipschitzWith M (fderiv ℝ g)) (p q : E) :
    ‖g q-g p-(fderiv ℝ g p) (q-p)‖ ≤ (M:ℝ)*‖q-p‖^2 := by
  have hf (z : E) (_hz : z ∈ segment ℝ p q) :
      HasFDerivWithinAt (fun x => g x-(fderiv ℝ g p) x)
        (fderiv ℝ g z-fderiv ℝ g p) (segment ℝ p q) z :=
    ((hg z).hasFDerivAt.sub (fderiv ℝ g p).hasFDerivAt).hasFDerivWithinAt
  have hb (z : E) (hz : z ∈ segment ℝ p q) :
      ‖fderiv ℝ g z-fderiv ℝ g p‖ ≤ (M:ℝ)*‖q-p‖ := by
    have hh := hD.dist_le_mul z p
    simp only [dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) M.coe_nonneg)
  have hh := (convex_segment p q).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hf hb (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  convert hh using 1
  · congr 1
    rw [map_sub]
    abel
  · ring

/-- The radial component of a chord on the unit sphere is exactly quadratic. -/
theorem unit_sphere_chord_inner {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ⟪p,q-p⟫_ℝ = -(‖q-p‖^2/2) := by
  have hn := norm_sub_sq_real q p
  rw [hp,hq,real_inner_comm] at hn
  rw [inner_sub_right,real_inner_self_eq_norm_sq,hp]
  nlinarith

/-- A unit normal to the transported tangent space has quadratic chord
pairing, uniformly in ambient dimension. The explicit constant is 4(M+1). -/
theorem nearIdentity_sphere_normal_chord {g : E → E} {M : ℝ≥0}
    (hg : Differentiable ℝ g)
    (hsmall : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x))
    (hD : LipschitzWith M (fderiv ℝ g))
    {p q n : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hn : ‖n‖ = 1)
    (hnormal : ∀ v : E, ⟪p,v⟫_ℝ = 0 → ⟪n,(fderiv ℝ g p) v⟫_ℝ = 0) :
    |⟪n,g q-g p⟫_ℝ| ≤ 4*((M:ℝ)+1)*dist (g p) (g q)^2 := by
  let D := fderiv ℝ g p
  let a := ⟪p,q-p⟫_ℝ
  have ht : ⟪p,q-p-a • p⟫_ℝ = 0 := by
    simp only [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hp,a]
    ring
  have he := hnormal (q-p-a • p) ht
  have he' : ⟪n,D (q-p)⟫_ℝ = a*⟪n,D p⟫_ℝ := by
    simpa only [D,map_sub,map_smul,inner_sub_right,inner_smul_right,sub_eq_zero] using he
  have hdev := norm_fderiv_le_of_lipschitz ℝ (x₀ := p) hsmall
  change ‖fderiv ℝ (g-id) p‖ ≤ ((1/2:ℝ≥0):ℝ) at hdev
  rw [fderiv_sub (hg p) differentiableAt_id,fderiv_id] at hdev
  norm_num at hdev
  have hDp : ‖D p‖ ≤ 3/2 := by
    have hh := (D-ContinuousLinearMap.id ℝ E).le_opNorm p
    simp only [sub_apply,ContinuousLinearMap.id_apply,hp,mul_one] at hh
    have ht := norm_add_le (D p-p) p
    rw [sub_add_cancel,hp] at ht
    dsimp only [D] at hh ht ⊢
    linarith
  have hnDp : |⟪n,D p⟫_ℝ| ≤ 3/2 := by
    exact (abs_real_inner_le_norm n (D p)).trans (by simpa only [hn,one_mul] using hDp)
  have ha : |a| = ‖q-p‖^2/2 := by
    rw [show a = -(‖q-p‖^2/2) from unit_sphere_chord_inner hp hq,abs_neg,
      abs_of_nonneg (by positivity)]
  have hlinear : |⟪n,D (q-p)⟫_ℝ| ≤ (3/4:ℝ)*‖q-p‖^2 := by
    rw [he',abs_mul,ha]
    nlinarith [mul_le_mul_of_nonneg_left hnDp (show 0 ≤ ‖q-p‖^2/2 by positivity)]
  have hrem := norm_taylor_remainder_le_lipschitz_fderiv hg hD p q
  have hremInner : |⟪n,g q-g p-D (q-p)⟫_ℝ| ≤ (M:ℝ)*‖q-p‖^2 := by
    exact (abs_real_inner_le_norm n _).trans (by simpa only [hn,one_mul,D] using hrem)
  have hchord : |⟪n,g q-g p⟫_ℝ| ≤ ((M:ℝ)+1)*‖q-p‖^2 := by
    have ht := abs_add_le ⟪n,g q-g p-D (q-p)⟫_ℝ ⟪n,D (q-p)⟫_ℝ
    rw [← inner_add_right,sub_add_cancel] at ht
    nlinarith [sq_nonneg ‖q-p‖]
  have hdist := perturbation_lower_bound g hsmall q p
  norm_num at hdist
  have hnorm : ‖q-p‖ ≤ 2*dist (g p) (g q) := by
    rw [dist_comm (g q) (g p),dist_eq_norm] at hdist
    linarith
  have hsquare : ‖q-p‖^2 ≤ 4*dist (g p) (g q)^2 := by
    nlinarith [norm_nonneg (q-p),dist_nonneg (x := g p) (y := g q)]
  have hh := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ (M:ℝ)+1 by positivity)
  exact hchord.trans (by nlinarith [hh])

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.norm_taylor_remainder_le_lipschitz_fderiv,
      ``ExtendibilityPaper.Geometry.unit_sphere_chord_inner,
      ``ExtendibilityPaper.Geometry.nearIdentity_sphere_normal_chord] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
