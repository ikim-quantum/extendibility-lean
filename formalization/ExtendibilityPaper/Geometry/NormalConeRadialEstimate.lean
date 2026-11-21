import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-! # Outward pairing for a normal-cone residual

The positive rim term absorbs mixed normal/conormal first-order errors.
Only a small Taylor remainder is needed; no second derivative bound is
assumed and no smoothness of the capped distance level is asserted.
-/
noncomputable section
open scoped InnerProductSpace
namespace ExtendibilityPaper.Geometry

theorem normal_cone_radial_inner_lower
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N C u w₀ w₁ : E) (D : E →L[ℝ] E) (t s M ell : ℝ)
    (hN : ‖N‖=1) (hC : ‖C‖≤1) (hs : 0≤s) (hM : 0≤M)
    (hu : u=t • N+s • C) (hnorm : ‖u‖^2=t^2+s^2)
    (hbase : s*ell≤⟪u,w₀⟫_ℝ) (hD : ‖D‖≤M)
    (hDN : ⟪N,D N⟫_ℝ=1)
    (hsmall : (2*M+1)*‖u‖≤ell)
    (hrem : ‖w₁-w₀-D u‖≤‖u‖/4) :
    ‖u‖^2/2≤⟪u,w₁⟫_ℝ := by
  have ht : |t|≤‖u‖ := by
    nlinarith [sq_nonneg s,sq_abs t,abs_nonneg t,norm_nonneg u]
  have hsu : s≤‖u‖ := by
    nlinarith [sq_nonneg t,norm_nonneg u]
  have htn : ‖t • N‖≤‖u‖ := by simpa only [norm_smul,hN,mul_one,Real.norm_eq_abs] using ht
  have hsc : ‖s • C‖≤s := by
    rw [norm_smul,Real.norm_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left hC hs).trans_eq (mul_one s)
  have hDu : ‖D u‖≤M*‖u‖ := (D.le_opNorm u).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg u))
  have hDsc : ‖D (s • C)‖≤M*s :=
    (D.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsc hM))
  have hcross1 : |⟪s • C,D u⟫_ℝ|≤M*s*‖u‖ := by
    calc
      _≤‖s • C‖*‖D u‖ := abs_real_inner_le_norm _ _
      _≤s*(M*‖u‖) := mul_le_mul hsc hDu (norm_nonneg _) hs
      _=M*s*‖u‖ := by ring
  have hcross2 : |⟪t • N,D (s • C)⟫_ℝ|≤M*s*‖u‖ := by
    calc
      _≤‖t • N‖*‖D (s • C)‖ := abs_real_inner_le_norm _ _
      _≤‖u‖*(M*s) := mul_le_mul htn hDsc (norm_nonneg _) (norm_nonneg u)
      _=M*s*‖u‖ := by ring
  have hsplit : ⟪u,D u⟫_ℝ=t^2+⟪s • C,D u⟫_ℝ+⟪t • N,D (s • C)⟫_ℝ := by
    calc
      _=⟪t • N,D (t • N)⟫_ℝ+⟪s • C,D u⟫_ℝ+⟪t • N,D (s • C)⟫_ℝ := by
        conv_lhs => rw [hu,inner_add_left,map_add,inner_add_right]
        rw [← map_add,← hu]
        ring
      _=_ := by simp only [map_smul,real_inner_smul_left,inner_smul_right,hDN]; ring
  have hlinear : t^2-2*M*s*‖u‖≤⟪u,D u⟫_ℝ := by
    rw [hsplit]
    linarith [(abs_le.mp hcross1).1,(abs_le.mp hcross2).1]
  have herror : |⟪u,w₁-w₀-D u⟫_ℝ|≤‖u‖^2/4 := by
    calc
      _≤‖u‖*‖w₁-w₀-D u‖ := abs_real_inner_le_norm _ _
      _≤‖u‖*(‖u‖/4) := mul_le_mul_of_nonneg_left hrem (norm_nonneg u)
      _=_ := by ring
  have herrlo := (abs_le.mp herror).1
  rw [inner_sub_right,inner_sub_right] at herrlo
  have hsbudget := mul_le_mul_of_nonneg_left hsmall hs
  have hsquad := mul_le_mul_of_nonneg_left hsu hs
  nlinarith [sq_nonneg ‖u‖]

end ExtendibilityPaper.Geometry
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.normal_cone_radial_inner_lower
  unless (← getEnv).contains decl do
    throwError "Missing declaration: {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{decl} depends on forbidden axiom {ax}"
