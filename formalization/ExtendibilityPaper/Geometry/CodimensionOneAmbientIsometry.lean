import ExtendibilityPaper.Geometry.CodimensionOneNormalFrame
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! # An ambient Euclidean isometry extending an arbitrary horizontal embedding

A unit normal is obtained from the proved codimension-one complement theorem.
The resulting frame preserves the Euclidean product norm exactly, including
horizontal dimension zero. Its maximum-norm coordinates are also retained,
with a proved contractive inverse for the normalized graph constructions.
-/
noncomputable section
namespace ExtendibilityPaper.Geometry
variable {n : ℕ}

/-- Complete the specified horizontal isometry using an actual orthogonal
unit normal. Pythagoras proves preservation of the L² product norm. -/
def codimensionOneAmbientIsometryOfNormal
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n+1)) {q : Ambient (n+1)}
    (hqunit : ‖q‖ = 1) (hq : q ∈ v.toLinearMap.rangeᗮ) :
    WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1) where
  toLinearEquiv := (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient n) ℝ).toLinearEquiv.trans
    (((linearIsometryNormalEquiv v hqunit hq).toLinearEquiv.prodCongr
      (LinearEquiv.refl ℝ ℝ)).trans (normalFrame q hqunit).toLinearEquiv)
  norm_map' z := by
    change ‖v z.fst + z.snd • q‖ = ‖z‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have horth : inner ℝ (v z.fst) q = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_left_of_mem_orthogonal
        (show v z.fst ∈ v.toLinearMap.range from ⟨z.fst,rfl⟩) hq
    rw [norm_add_sq_real,inner_smul_right,horth,mul_zero,mul_zero,add_zero,
      norm_smul,hqunit,mul_one,v.norm_map,WithLp.prod_norm_sq_eq_of_L2]

@[simp] theorem codimensionOneAmbientIsometryOfNormal_apply
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n+1)) {q : Ambient (n+1)}
    (hqunit : ‖q‖ = 1) (hq : q ∈ v.toLinearMap.rangeᗮ)
    (z : WithLp 2 (Ambient n × ℝ)) :
    codimensionOneAmbientIsometryOfNormal v hqunit hq z = v z.fst + z.snd • q := rfl

/-- A chosen ambient isometry; existence of its normal was proved, not assumed. -/
def codimensionOneAmbientIsometry (v : Ambient n →ₗᵢ[ℝ] Ambient (n+1)) :
    WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1) :=
  codimensionOneAmbientIsometryOfNormal v
    (exists_unit_normal_of_linearIsometry v).choose_spec.1
    (exists_unit_normal_of_linearIsometry v).choose_spec.2

/-- The prescribed horizontal embedding is extended literally. -/
@[simp] theorem codimensionOneAmbientIsometry_horizontal
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n+1)) (x : Ambient n) :
    codimensionOneAmbientIsometry v (WithLp.toLp 2 (x,0)) = v x := by
  simp [codimensionOneAmbientIsometry]

/-- Retain the compatible maximum-norm frame of any Euclidean product isometry.
This also applies after an orientation change such as a vertical reflection. -/
def maxFrameOfIsometry (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1)) :
    (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient n) ℝ).symm.trans
    J.toContinuousLinearEquiv

@[simp] theorem maxFrameOfIsometry_apply
    (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1)) (z : Ambient n × ℝ) :
    maxFrameOfIsometry J z = J (WithLp.toLp 2 z) := rfl

@[simp] theorem maxFrameOfIsometry_symm_apply
    (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1)) (y : Ambient (n+1)) :
    (maxFrameOfIsometry J).symm y = (J.symm y).ofLp := rfl

/-- Forgetting from the Euclidean product norm to the maximum product norm
is contractive, so the inverse coordinate map has no extra distortion factor. -/
theorem maxFrameOfIsometry_symm_dist_le
    (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1)) (x y : Ambient (n+1)) :
    dist ((maxFrameOfIsometry J).symm x) ((maxFrameOfIsometry J).symm y) ≤ dist x y := by
  rw [dist_eq_norm,← map_sub,dist_eq_norm,maxFrameOfIsometry_symm_apply]
  calc
    ‖(J.symm (x-y)).ofLp‖ ≤ ‖J.symm (x-y)‖ :=
      norm_prod_le_iff.mpr
        ⟨WithLp.norm_fst_le (Ambient n) _,WithLp.norm_snd_le (Ambient n) _⟩
    _ = ‖x-y‖ := J.symm.norm_map _

def codimensionOneMaxFrame (v : Ambient n →ₗᵢ[ℝ] Ambient (n+1)) :
    (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1) :=
  maxFrameOfIsometry (codimensionOneAmbientIsometry v)

@[simp] theorem codimensionOneMaxFrame_apply
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n+1)) (z : Ambient n × ℝ) :
    codimensionOneMaxFrame v z = codimensionOneAmbientIsometry v (WithLp.toLp 2 z) := rfl

@[simp] theorem codimensionOneMaxFrame_symm_apply
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n+1)) (y : Ambient (n+1)) :
    (codimensionOneMaxFrame v).symm y = ((codimensionOneAmbientIsometry v).symm y).ofLp := rfl

@[simp] theorem codimensionOneMaxFrame_horizontal
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n+1)) (x : Ambient n) :
    codimensionOneMaxFrame v (x,0) = v x := codimensionOneAmbientIsometry_horizontal v x

theorem codimensionOneMaxFrame_symm_dist_le
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n+1)) (x y : Ambient (n+1)) :
    dist ((codimensionOneMaxFrame v).symm x) ((codimensionOneMaxFrame v).symm y) ≤ dist x y :=
  maxFrameOfIsometry_symm_dist_le (codimensionOneAmbientIsometry v) x y

/-- The raw-recipe coordinate frame retains its actual ambient Euclidean
isometry as part of the conclusion, before any marked orientation is chosen. -/
theorem exists_isometric_recipe_coordinate_frame
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n+1)) :
    ∃ J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1),
    ∃ e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1),
      (∀ z, e z = J (WithLp.toLp 2 z)) ∧
      (∀ x, e (x,0) = v x) ∧
      ∀ x y, dist (e.symm x) (e.symm y) ≤ dist x y :=
  ⟨codimensionOneAmbientIsometry v,codimensionOneMaxFrame v,
    codimensionOneMaxFrame_apply v,codimensionOneMaxFrame_horizontal v,
    codimensionOneMaxFrame_symm_dist_le v⟩

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.codimensionOneAmbientIsometryOfNormal,
      ``ExtendibilityPaper.Geometry.codimensionOneAmbientIsometryOfNormal_apply,
      ``ExtendibilityPaper.Geometry.codimensionOneAmbientIsometry,
      ``ExtendibilityPaper.Geometry.codimensionOneAmbientIsometry_horizontal,
      ``ExtendibilityPaper.Geometry.maxFrameOfIsometry_apply,
      ``ExtendibilityPaper.Geometry.maxFrameOfIsometry_symm_apply,
      ``ExtendibilityPaper.Geometry.maxFrameOfIsometry_symm_dist_le,
      ``ExtendibilityPaper.Geometry.codimensionOneMaxFrame_apply,
      ``ExtendibilityPaper.Geometry.codimensionOneMaxFrame_symm_apply,
      ``ExtendibilityPaper.Geometry.codimensionOneMaxFrame_horizontal,
      ``ExtendibilityPaper.Geometry.codimensionOneMaxFrame_symm_dist_le,
      ``ExtendibilityPaper.Geometry.exists_isometric_recipe_coordinate_frame] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
