import ExtendibilityPaper.SectionNine.ReverseCompletedArmTamenessShape
import ExtendibilityPaper.Geometry.RegularLevelLocalReach
import ExtendibilityPaper.Geometry.SmoothRegularLevelCurvature
import ExtendibilityPaper.Geometry.SmoothDiskRegularLevelTameness

/-! # Reach of a smooth-maximum rounding

The fillet of a completed arm hole is the zero level of the smooth maximum
of two functions, one cutting the cap and one cutting the slab of normal
heights. This file gives the reach of such a level from data of the two
functions alone. If both are `L`-Lipschitz with `M`-Lipschitz derivatives,
and at every point of the level some direction of norm at most one
increases both at rate at least `m`, then the derivative of the rounding is
Lipschitz with constant `K = M + 2*C*L^2/η`, its gradient on the level is at
least `m`, and the level has the global normal tube of radius `m/(4*K)`.
A smooth disk whose boundary is this level is tame at that radius. No
derivative of a shape operator enters.

For a fillet at scale `a` one has `L ≍ η/a`, `M ≍ η/a^2` and `m ≍ η/a`, so
the radius is proportional to `a`. In the height-one recipe the slab
function has rate `1/a` and the cap function has rate of order `η/a`, so
`L ≍ 1/a` and `m ≍ η/a`, and the same formula gives a radius proportional
to `η^2*a`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness
open ExtendibilityPaper.Geometry

section Rounding
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The smooth maximum of two functions. -/
def roundedMax (η : ℝ) (U V : E → ℝ) (x : E) : ℝ := smoothMaximum η (U x) (V x)

/-- The Lipschitz constant of the derivative of the rounding. -/
def roundingConstant (η : ℝ) (L M : ℝ≥0) : ℝ≥0 :=
  M + 2*smoothMaximumDerivativeConstant*L^2/Real.toNNReal η

theorem roundingConstant_coe {η : ℝ} (hη : 0 < η) (L M : ℝ≥0) :
    (roundingConstant η L M : ℝ) = M + 2*(smoothMaximumDerivativeConstant : ℝ)*(L:ℝ)^2/η := by
  simp [roundingConstant, Real.coe_toNNReal η hη.le]

variable {η : ℝ} {U V : E → ℝ} {L M : ℝ≥0}

theorem roundedMax_contDiff (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (roundedMax η U V) :=
  (smoothMaximum_contDiff η).comp (hU.prodMk hV)

theorem roundedMax_hasFDerivAt (hU : Differentiable ℝ U) (hV : Differentiable ℝ V) (x : E) :
    HasFDerivAt (roundedMax η U V)
      (smoothMaximumLeftWeight η (U x) (V x) • fderiv ℝ U x +
        smoothMaximumRightWeight η (U x) (V x) • fderiv ℝ V x) x := by
  have h := (smoothMaximum_hasFDerivAt η (U x,V x)).comp x
    ((hU x).hasFDerivAt.prodMk (hV x).hasFDerivAt)
  exact h

theorem roundedMax_fderiv (hU : Differentiable ℝ U) (hV : Differentiable ℝ V) (x : E) :
    fderiv ℝ (roundedMax η U V) x =
      smoothMaximumLeftWeight η (U x) (V x) • fderiv ℝ U x +
        smoothMaximumRightWeight η (U x) (V x) • fderiv ℝ V x :=
  (roundedMax_hasFDerivAt hU hV x).fderiv

/-- The derivative of the rounding is Lipschitz with the rounding constant. -/
theorem roundedMax_fderiv_lipschitz (hη : 0 < η) (hU : Differentiable ℝ U)
    (hV : Differentiable ℝ V) (LU : LipschitzWith L U) (LV : LipschitzWith L V)
    (MU : LipschitzWith M (fderiv ℝ U)) (MV : LipschitzWith M (fderiv ℝ V)) :
    LipschitzWith (roundingConstant η L M) (fderiv ℝ (roundedMax η U V)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [roundingConstant_coe hη, roundedMax_fderiv hU hV, roundedMax_fderiv hU hV, dist_eq_norm]
  set d := dist x y with hd
  have hd0 : 0 ≤ d := dist_nonneg
  set wx := smoothMaximumLeftWeight η (U x) (V x) with hwx
  set wy := smoothMaximumLeftWeight η (U y) (V y) with hwy
  set vx := smoothMaximumRightWeight η (U x) (V x) with hvx
  set vy := smoothMaximumRightWeight η (U y) (V y) with hvy
  obtain ⟨hw0,_,hv0,_,hsum⟩ := smoothMaximum_weights hη (U x) (V x)
  have hA := MU.dist_le_mul x y
  have hB := MV.dist_le_mul x y
  rw [dist_eq_norm] at hA hB
  have hAy : ‖fderiv ℝ U y‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ LU
  have hBy : ‖fderiv ℝ V y‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ LV
  have hUd := LU.dist_le_mul x y
  have hVd := LV.dist_le_mul x y
  rw [Real.dist_eq] at hUd hVd
  have hC0 : 0 ≤ (smoothMaximumDerivativeConstant : ℝ) := NNReal.coe_nonneg _
  have hs := (smoothAbs_deriv_lipschitz hη).dist_le_mul (U x - V x) (U y - V y)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_div] at hs
  change _ ≤ (smoothMaximumDerivativeConstant : ℝ)/η * _ at hs
  have hdiff : |(U x - V x) - (U y - V y)| ≤ 2*(L:ℝ)*d := by
    have h := abs_sub (U x - U y) (V x - V y)
    rw [show U x - V x - (U y - V y) = (U x - U y) - (V x - V y) by ring]
    linarith
  have hw : |wx - wy| ≤ (smoothMaximumDerivativeConstant : ℝ)/η*((L:ℝ)*d) := by
    have he : wx - wy = (deriv (smoothAbs η) (U x - V x) - deriv (smoothAbs η) (U y - V y))/2 := by
      rw [hwx, hwy]
      unfold smoothMaximumLeftWeight
      ring
    rw [he, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h2 := hs.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
    have e : (smoothMaximumDerivativeConstant : ℝ)/η*(2*(L:ℝ)*d)/2 =
        (smoothMaximumDerivativeConstant : ℝ)/η*((L:ℝ)*d) := by ring
    rw [← e]
    exact div_le_div_of_nonneg_right h2 (by norm_num)
  have hv : vx - vy = -(wx - wy) := by
    rw [hwx, hwy, hvx, hvy]
    unfold smoothMaximumLeftWeight smoothMaximumRightWeight
    ring
  have hsplit : wx • fderiv ℝ U x + vx • fderiv ℝ V x - (wy • fderiv ℝ U y + vy • fderiv ℝ V y) =
      wx • (fderiv ℝ U x - fderiv ℝ U y) + vx • (fderiv ℝ V x - fderiv ℝ V y) +
        ((wx - wy) • fderiv ℝ U y + (vx - vy) • fderiv ℝ V y) := by
    module
  rw [hsplit]
  have h1 : ‖wx • (fderiv ℝ U x - fderiv ℝ U y)‖ ≤ wx*((M:ℝ)*d) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_left hA hw0
  have h2 : ‖vx • (fderiv ℝ V x - fderiv ℝ V y)‖ ≤ vx*((M:ℝ)*d) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv0]
    exact mul_le_mul_of_nonneg_left hB hv0
  have hQ0 : 0 ≤ (smoothMaximumDerivativeConstant : ℝ)/η*((L:ℝ)*d) := by positivity
  have h3 : ‖(wx - wy) • fderiv ℝ U y‖ ≤
      (smoothMaximumDerivativeConstant : ℝ)/η*((L:ℝ)*d)*(L:ℝ) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hw hAy (norm_nonneg _) hQ0
  have h4 : ‖(vx - vy) • fderiv ℝ V y‖ ≤
      (smoothMaximumDerivativeConstant : ℝ)/η*((L:ℝ)*d)*(L:ℝ) := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul hw hBy (norm_nonneg _) hQ0
  have t0 := norm_add_le
    (wx • (fderiv ℝ U x - fderiv ℝ U y) + vx • (fderiv ℝ V x - fderiv ℝ V y))
    ((wx - wy) • fderiv ℝ U y + (vx - vy) • fderiv ℝ V y)
  have t1 := norm_add_le (wx • (fderiv ℝ U x - fderiv ℝ U y))
    (vx • (fderiv ℝ V x - fderiv ℝ V y))
  have t2 := norm_add_le ((wx - wy) • fderiv ℝ U y) ((vx - vy) • fderiv ℝ V y)
  have hMd : wx*((M:ℝ)*d) + vx*((M:ℝ)*d) = (M:ℝ)*d := by
    rw [← add_mul, hsum, one_mul]
  have e : ((M:ℝ) + 2*(smoothMaximumDerivativeConstant : ℝ)*(L:ℝ)^2/η)*d =
      (M:ℝ)*d + ((smoothMaximumDerivativeConstant : ℝ)/η*((L:ℝ)*d)*(L:ℝ) +
        (smoothMaximumDerivativeConstant : ℝ)/η*((L:ℝ)*d)*(L:ℝ)) := by
    field_simp
    ring
  rw [e]
  linarith

/-- A common ascent direction bounds the gradient of the rounding from
below on its level. -/
theorem roundedMax_gradient_lower (hη : 0 < η) (hU : Differentiable ℝ U)
    (hV : Differentiable ℝ V) {m : ℝ} {x : E} {u : E} (hu : ‖u‖ ≤ 1)
    (hUu : m ≤ fderiv ℝ U x u) (hVu : m ≤ fderiv ℝ V x u) :
    m ≤ ‖fderiv ℝ (roundedMax η U V) x‖ := by
  obtain ⟨hw0,_,hv0,_,hsum⟩ := smoothMaximum_weights hη (U x) (V x)
  have hval : m ≤ fderiv ℝ (roundedMax η U V) x u := by
    rw [roundedMax_fderiv hU hV]
    change m ≤ smoothMaximumLeftWeight η (U x) (V x) * fderiv ℝ U x u +
      smoothMaximumRightWeight η (U x) (V x) * fderiv ℝ V x u
    have h1 := mul_le_mul_of_nonneg_left hUu hw0
    have h2 := mul_le_mul_of_nonneg_left hVu hv0
    have h3 : smoothMaximumLeftWeight η (U x) (V x) * m +
        smoothMaximumRightWeight η (U x) (V x) * m = m := by rw [← add_mul, hsum, one_mul]
    linarith
  have hop := (fderiv ℝ (roundedMax η U V) x).le_opNorm u
  rw [Real.norm_eq_abs] at hop
  have h1 : fderiv ℝ (roundedMax η U V) x u ≤ ‖fderiv ℝ (roundedMax η U V) x‖ * ‖u‖ :=
    (le_abs_self _).trans hop
  have h2 : ‖fderiv ℝ (roundedMax η U V) x‖ * ‖u‖ ≤ ‖fderiv ℝ (roundedMax η U V) x‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hu
  linarith

end Rounding

section Disk
variable {d : ℕ} [NeZero d] (G : SmoothDiskEmbedding d)
variable {η : ℝ} {U V : Ambient d → ℝ} {L M : ℝ≥0}

/-- A smooth disk whose boundary is the zero level of a smooth-maximum
rounding is tame at the radius `m/(4*K)` of the rounding. -/
theorem isTameBoundary_of_roundedMax (hη : 0 < η) (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (LU : LipschitzWith L U) (LV : LipschitzWith L V)
    (MU : LipschitzWith M (fderiv ℝ U)) (MV : LipschitzWith M (fderiv ℝ V))
    (hL : 0 < (L:ℝ)) {m : ℝ} (hm : 0 < m)
    (hdir : ∀ x, roundedMax η U V x = 0 → ∃ u : Ambient d, ‖u‖ ≤ 1 ∧
      m ≤ fderiv ℝ U x u ∧ m ≤ fderiv ℝ V x u)
    (heq : range G.boundaryMap = {x | roundedMax η U V x = 0}) :
    G.IsTameBoundary (m/(4*(roundingConstant η L M : ℝ))) := by
  have hUd := hU.differentiable (by simp)
  have hVd := hV.differentiable (by simp)
  have hΦ := roundedMax_contDiff (η := η) hU hV
  have hLip := roundedMax_fderiv_lipschitz hη hUd hVd LU LV MU MV
  have hK : 0 < (roundingConstant η L M : ℝ) := by
    rw [roundingConstant_coe hη]
    have hC := smoothMaximumDerivativeConstant.coe_nonneg
    have hM := M.coe_nonneg
    have hpos : 0 < kernelDerivativeMass smoothMaximumKernel := by
      by_contra hcon
      -- a vanishing constant would make the derivative of the smooth absolute value constant
      have hz : (smoothMaximumDerivativeConstant : ℝ) = 0 :=
        le_antisymm (not_lt.mp (fun h => hcon (by exact_mod_cast h))) hC
      have hl := (smoothAbs_deriv_lipschitz hη).dist_le_mul η (-η)
      rw [NNReal.coe_div, hz, zero_div, zero_mul, Real.dist_eq,
        smoothAbs_deriv_eq_one hη le_rfl, smoothAbs_deriv_eq_neg_one hη (by linarith)] at hl
      norm_num at hl
    have hCpos : 0 < (smoothMaximumDerivativeConstant : ℝ) := by exact_mod_cast hpos
    positivity
  have hgrad : ∀ x, roundedMax η U V x = 0 → m ≤ ‖fderiv ℝ (roundedMax η U V) x‖ := by
    intro x hx
    obtain ⟨u,hu,h1,h2⟩ := hdir x hx
    exact roundedMax_gradient_lower hη hUd hVd hu h1 h2
  have hκ : 0 < m/(4*(roundingConstant η L M : ℝ)) := by positivity
  apply G.isTameBoundary_of_boundary_eq_level hΦ (fun x hx => hm.trans_le (hgrad x hx)) heq hκ
  · intro x hx v
    have hn := SmoothLevel.norm_fderiv_normal_le_of_lipschitz_fderiv hLip hm (hgrad x hx)
    have hop := (fderiv ℝ (SmoothLevel.normal (roundedMax η U V)) x).le_opNorm v
    have h1 := hop.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg v))
    have h2 := mul_le_mul_of_nonneg_left h1 hκ.le
    have e : m/(4*(roundingConstant η L M : ℝ))*(4*(roundingConstant η L M : ℝ)/m*‖v‖) = ‖v‖ := by
      field_simp
    rw [e] at h2
    exact h2
  · exact SmoothLevel.regularLevelLocal_normalMap_injOn (hΦ.differentiable (by simp))
      hLip.lipschitzOnWith convex_univ (subset_univ _) hm hK hgrad

end Disk

end ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness.roundedMax_fderiv_lipschitz,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness.roundedMax_gradient_lower,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness.isTameBoundary_of_roundedMax] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness.isTameBoundary_of_roundedMax
