import ExtendibilityPaper.Geometry.NearIdentityInverseDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A smooth defining function for the actual deformed disk

The function uses the proved global inverse of the near-identity map. Its
derivative has a quantitative lower bound near the side boundary and a
Lipschitz bound on a convex physical ball containing the deformed disk.
No global bound for the derivative of this unbounded quadratic is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NNReal ContDiff
open Set Metric
namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The literal disk inequality in the coordinates of the actual inverse. -/
def nearIdentityDiskDefiningFunction (g : E → E)
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) (z : E) : ℝ :=
  ‖nearIdentityInverse g h z‖ ^ 2 - 1

theorem nearIdentityDiskDefiningFunction_contDiff {g : E → E}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x))
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (nearIdentityDiskDefiningFunction g h) :=
  ((contDiff_norm_sq ℝ).comp (nearIdentityInverse_contDiff h hg)).sub contDiff_const

omit [InnerProductSpace ℝ E] in
theorem nearIdentityDiskDefiningFunction_nonpos_iff {g : E → E}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) (z : E) :
    nearIdentityDiskDefiningFunction g h z ≤ 0 ↔ z ∈ g '' closedBall 0 1 := by
  constructor
  · intro hz
    refine ⟨nearIdentityInverse g h z, ?_, nearIdentityInverse_right h z⟩
    rw [mem_closedBall, dist_zero_right]
    unfold nearIdentityDiskDefiningFunction at hz
    nlinarith [norm_nonneg (nearIdentityInverse g h z)]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hx
    simp only [nearIdentityDiskDefiningFunction, nearIdentityInverse_left]
    nlinarith [norm_nonneg x]

omit [InnerProductSpace ℝ E] in
theorem nearIdentityDiskDefiningFunction_neg_iff {g : E → E}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) (z : E) :
    nearIdentityDiskDefiningFunction g h z < 0 ↔ z ∈ g '' ball 0 1 := by
  constructor
  · intro hz
    refine ⟨nearIdentityInverse g h z, ?_, nearIdentityInverse_right h z⟩
    rw [mem_ball, dist_zero_right]
    unfold nearIdentityDiskDefiningFunction at hz
    nlinarith [norm_nonneg (nearIdentityInverse g h z)]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball, dist_zero_right] at hx
    simp only [nearIdentityDiskDefiningFunction, nearIdentityInverse_left]
    nlinarith [norm_nonneg x]

omit [InnerProductSpace ℝ E] in
theorem nearIdentityDiskDefiningFunction_zero_iff {g : E → E}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) (z : E) :
    nearIdentityDiskDefiningFunction g h z = 0 ↔ z ∈ g '' sphere 0 1 := by
  constructor
  · intro hz
    refine ⟨nearIdentityInverse g h z, ?_, nearIdentityInverse_right h z⟩
    rw [mem_sphere, dist_zero_right]
    unfold nearIdentityDiskDefiningFunction at hz
    nlinarith [norm_nonneg (nearIdentityInverse g h z)]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_sphere, dist_zero_right] at hx
    simp only [nearIdentityDiskDefiningFunction, nearIdentityInverse_left, hx]
    norm_num

theorem nearIdentityDiskDefiningFunction_fderiv {g : E → E}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x))
    (hg : ContDiff ℝ ∞ g) (z : E) :
    fderiv ℝ (nearIdentityDiskDefiningFunction g h) z =
      (2 : ℝ) • (innerSL ℝ (nearIdentityInverse g h z)).comp
        (fderiv ℝ (nearIdentityInverse g h) z) := by
  unfold nearIdentityDiskDefiningFunction
  simpa only [two_smul] using
    (((nearIdentityInverse_contDiff h hg).differentiable (by simp) z).hasFDerivAt.norm_sq.sub_const 1).fderiv

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem nearIdentity_map_lipschitz {g : E → E}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) : LipschitzWith (3/2) g := by
  have hh := h.add (LipschitzWith.id (α := E))
  convert hh using 1 <;> norm_num

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- A convex physical ball contains the whole deformed closed unit disk. -/
theorem nearIdentity_image_closedBall_subset {g : E → E}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x)) :
    g '' closedBall 0 1 ⊆ closedBall (g 0) (3/2) := by
  rintro z ⟨x, hx, rfl⟩
  have hh := (nearIdentity_map_lipschitz h).dist_le_mul x 0
  rw [mem_closedBall] at hx ⊢
  norm_num only [NNReal.coe_div, NNReal.coe_ofNat] at hh
  nlinarith

omit [InnerProductSpace ℝ E] in
theorem nearIdentityInverse_norm_le_three {g : E → E}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x))
    {z : E} (hz : z ∈ closedBall (g 0) (3/2)) :
    ‖nearIdentityInverse g h z‖ ≤ 3 := by
  have hh := (nearIdentityInverse_lipschitz h).dist_le_mul z (g 0)
  simp only [nearIdentityInverse_left, dist_zero_right, NNReal.coe_ofNat] at hh
  rw [mem_closedBall] at hz
  linarith

/-- The side derivative is nonzero throughout the quantitative active band.
Only the lower bound on the defining function is needed. -/
theorem nearIdentityDiskDefiningFunction_derivative_bound_below {g : E → E}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x))
    (hg : ContDiff ℝ ∞ g) {η : ℝ} (hη : η ≤ 1/8) {z : E}
    (hz : -2*η ≤ nearIdentityDiskDefiningFunction g h z) :
    (1/2 : ℝ) ≤ ‖fderiv ℝ (nearIdentityDiskDefiningFunction g h) z‖ := by
  let v := nearIdentityInverse g h z
  let A := fderiv ℝ g v
  let B := fderiv ℝ (nearIdentityInverse g h) z
  have hA : ‖A‖ ≤ 3/2 := by
    exact norm_fderiv_le_of_lipschitz ℝ (x₀ := v) (nearIdentity_map_lipschitz h)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E :=
    nearIdentityInverse_derivative_left h hg z
  have hc : (fderiv ℝ (nearIdentityDiskDefiningFunction g h) z).comp A =
      (2 : ℝ) • innerSL ℝ v := by
    rw [nearIdentityDiskDefiningFunction_fderiv h hg]
    ext w
    have hw := congrArg (fun T : E →L[ℝ] E => T w) hBA
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hw
    change 2 * inner ℝ v (B (A w)) = 2 * inner ℝ v w
    rw [hw]
  have hn := ContinuousLinearMap.opNorm_comp_le
    (fderiv ℝ (nearIdentityDiskDefiningFunction g h) z) A
  rw [hc] at hn
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2),
    innerSL_apply_norm] at hn
  have hn' := hn.trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
  have hv : 1/2 ≤ ‖v‖ := by
    change -2*η ≤ ‖v‖^2-1 at hz
    nlinarith [norm_nonneg v]
  linarith

/-- The derivative is Lipschitz on a convex physical ball containing every
chord of the deformed disk. Its constant does not depend on the dimension. -/
theorem nearIdentityDiskDefiningFunction_derivative_lipschitzOn {g : E → E} {M : ℝ≥0}
    (h : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x))
    (hg : ContDiff ℝ ∞ g) (hD : LipschitzWith M (fderiv ℝ g)) :
    LipschitzOnWith (8+48*M) (fderiv ℝ (nearIdentityDiskDefiningFunction g h))
      (closedBall (g 0) (3/2)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let vx := nearIdentityInverse g h x
  let vy := nearIdentityInverse g h y
  let Bx := fderiv ℝ (nearIdentityInverse g h) x
  let By := fderiv ℝ (nearIdentityInverse g h) y
  have hvx : ‖vx‖ ≤ 3 := nearIdentityInverse_norm_le_three h hx
  have hv : ‖vx-vy‖ ≤ 2*dist x y := by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using
      (nearIdentityInverse_lipschitz h).dist_le_mul x y
  have hBy : ‖By‖ ≤ 2 := nearIdentityInverse_derivative_bound h y
  have hB : ‖Bx-By‖ ≤ (8*(M:ℝ))*dist x y := by
    simpa only [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat] using
      (nearIdentityInverse_derivative_lipschitz h hg hD).dist_le_mul x y
  have he : fderiv ℝ (nearIdentityDiskDefiningFunction g h) x -
      fderiv ℝ (nearIdentityDiskDefiningFunction g h) y =
      (2 : ℝ) • ((innerSL ℝ vx).comp (Bx-By) + (innerSL ℝ (vx-vy)).comp By) := by
    rw [nearIdentityDiskDefiningFunction_fderiv h hg,
      nearIdentityDiskDefiningFunction_fderiv h hg]
    ext w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, add_apply, sub_apply]
    change 2 * inner ℝ vx (Bx w) - 2 * inner ℝ vy (By w) =
      2 * (inner ℝ vx (Bx w - By w) + inner ℝ (vx - vy) (By w))
    rw [inner_sub_right, inner_sub_left]
    ring
  have hfirst : ‖(innerSL ℝ vx).comp (Bx-By)‖ ≤ 3*((8*(M:ℝ))*dist x y) := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    simpa only [innerSL_apply_norm] using
      mul_le_mul hvx hB (norm_nonneg _) (by norm_num : (0:ℝ)≤3)
  have hsecond : ‖(innerSL ℝ (vx-vy)).comp By‖ ≤ (2*dist x y)*2 := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    simpa only [innerSL_apply_norm] using
      mul_le_mul hv hBy (norm_nonneg _) (by positivity : (0:ℝ)≤2*dist x y)
  rw [dist_eq_norm, he, norm_smul]
  norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2),
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  have hh := (norm_add_le ((innerSL ℝ vx).comp (Bx-By))
    ((innerSL ℝ (vx-vy)).comp By)).trans (add_le_add hfirst hsecond)
  nlinarith

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.nearIdentityDiskDefiningFunction_contDiff,
      ``ExtendibilityPaper.Geometry.nearIdentityDiskDefiningFunction_nonpos_iff,
      ``ExtendibilityPaper.Geometry.nearIdentityDiskDefiningFunction_neg_iff,
      ``ExtendibilityPaper.Geometry.nearIdentityDiskDefiningFunction_zero_iff,
      ``ExtendibilityPaper.Geometry.nearIdentityDiskDefiningFunction_fderiv,
      ``ExtendibilityPaper.Geometry.nearIdentity_image_closedBall_subset,
      ``ExtendibilityPaper.Geometry.nearIdentityInverse_norm_le_three,
      ``ExtendibilityPaper.Geometry.nearIdentityDiskDefiningFunction_derivative_bound_below,
      ``ExtendibilityPaper.Geometry.nearIdentityDiskDefiningFunction_derivative_lipschitzOn] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
