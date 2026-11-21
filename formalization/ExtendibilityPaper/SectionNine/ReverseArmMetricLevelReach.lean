import ExtendibilityPaper.SectionNine.ReverseArmWallAscentPhysical
import ExtendibilityPaper.SectionNine.ReverseArmHeightWallMetric

/-! # Local reach of a level and of a smooth-maximum rounding

The reach of a level set needs derivative control only near the level. If a
function is differentiable on the closed ball of radius `r₀` about every
point of its level, its derivative is `M`-Lipschitz on each such ball, and
its gradient on the level is at least `m`, then the normal offsets of the
level are injective up to every radius `r` with `2*r ≤ r₀` and `2*r*M < m`.
No global smoothness, no convex set containing the level and no
parametrization of the level is used.

For the smooth maximum of two functions the hypotheses are the same local
bounds for the two functions, and the gradient bound comes from a direction
that increases the active branches. The Lipschitz constant of the derivative
is `M + 2*C*L^2/η`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricLevel
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothLevel
  ReverseCompletedArmTameness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section Level

/-- The quadratic Taylor remainder on a convex set where the function is
differentiable and its derivative is Lipschitz. -/
theorem local_taylor_remainder {f : E → ℝ} {M : ℝ} {S : Set E}
    (hf : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hD : ∀ z ∈ S, ∀ w ∈ S, ‖fderiv ℝ f z - fderiv ℝ f w‖ ≤ M*‖z - w‖) (hM : 0 ≤ M)
    (hS : Convex ℝ S) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ M*‖y - x‖^2 := by
  have hseg : segment ℝ x y ⊆ S := hS.segment_subset hx hy
  have hd (z : E) (hz : z ∈ segment ℝ x y) :
      HasFDerivWithinAt (fun u => f u - (fderiv ℝ f x) u)
        (fderiv ℝ f z - fderiv ℝ f x) (segment ℝ x y) z :=
    ((hf z (hseg hz)).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt
  have hb (z : E) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M*‖y - x‖ :=
    (hD z (hseg hz) x hx).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hM)
  have hh := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hd hb (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  convert hh using 1
  · congr 1
    rw [map_sub]
    abel
  · ring

/-- Injectivity of the normal offsets of a level from derivative control on
balls about its points. -/
theorem level_normalOffset_injOn_local {f : E → ℝ} {a₀ r₀ M m r : ℝ} (hr₀ : 0 < r₀)
    (hM : 0 ≤ M) (hm : 0 < m) (hr : 0 < r) (hr2 : 2*r ≤ r₀) (hrM : 2*r*M < m)
    (hf : ∀ x, f x = a₀ → ∀ z ∈ closedBall x r₀, DifferentiableAt ℝ f z)
    (hD : ∀ x, f x = a₀ → ∀ z ∈ closedBall x r₀, ∀ w ∈ closedBall x r₀,
      ‖fderiv ℝ f z - fderiv ℝ f w‖ ≤ M*‖z - w‖)
    (hgrad : ∀ x, f x = a₀ → m ≤ ‖fderiv ℝ f x‖) :
    InjOn (fun p : E × ℝ => p.1 + p.2 • normal f p.1) ({x | f x = a₀} ×ˢ Ioo (-r) r) := by
  apply normalOffset_injOn_of_short_chord_bound (C := M/m) (normal f) (by positivity)
  · rw [← mul_div_assoc, div_lt_one hm]
    exact hrM
  · intro x hx
    exact norm_normal f (hm.trans_le (hgrad x hx))
  · intro x hx y hy hxy
    have hx' : f x = a₀ := hx
    have hy' : f y = a₀ := hy
    have hyB : y ∈ closedBall x r₀ := by
      rw [mem_closedBall, dist_comm]
      linarith
    have hrem := local_taylor_remainder (hf x hx') (hD x hx') hM (convex_closedBall x r₀)
      (mem_closedBall_self hr₀.le) hyB
    rw [hy', hx', sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at hrem
    rw [normal, real_inner_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      norm_scalarGradient, inner_scalarGradient]
    have hinv : ‖fderiv ℝ f x‖⁻¹ ≤ m⁻¹ := inv_anti₀ hm (hgrad x hx')
    calc ‖fderiv ℝ f x‖⁻¹ * |fderiv ℝ f x (y - x)|
        ≤ m⁻¹ * (M*‖y - x‖^2) := mul_le_mul hinv hrem (abs_nonneg _) (inv_nonneg.mpr hm.le)
      _ = M/m*‖y - x‖^2 := by field_simp

end Level

section Rounding
variable {η : ℝ} {U V : E → ℝ}

theorem roundedMax_hasFDerivAt_at {x : E} (dU : DifferentiableAt ℝ U x)
    (dV : DifferentiableAt ℝ V x) :
    HasFDerivAt (roundedMax η U V)
      (smoothMaximumLeftWeight η (U x) (V x) • fderiv ℝ U x +
        smoothMaximumRightWeight η (U x) (V x) • fderiv ℝ V x) x := by
  have h := (smoothMaximum_hasFDerivAt η (U x,V x)).comp x
    (dU.hasFDerivAt.prodMk dV.hasFDerivAt)
  exact h

/-- The two-point estimate for the derivative of the rounding. -/
theorem roundedMax_fderiv_norm_sub_le (hη : 0 < η) {x y : E}
    (dUx : DifferentiableAt ℝ U x) (dVx : DifferentiableAt ℝ V x)
    (dUy : DifferentiableAt ℝ U y) (dVy : DifferentiableAt ℝ V y) {L M d : ℝ}
    (hd0 : 0 ≤ d) (hUd : |U x - U y| ≤ L*d) (hVd : |V x - V y| ≤ L*d)
    (hA : ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ M*d) (hB : ‖fderiv ℝ V x - fderiv ℝ V y‖ ≤ M*d)
    (hAy : ‖fderiv ℝ U y‖ ≤ L) (hBy : ‖fderiv ℝ V y‖ ≤ L) :
    ‖fderiv ℝ (roundedMax η U V) x - fderiv ℝ (roundedMax η U V) y‖ ≤
      (M + 2*(smoothMaximumDerivativeConstant : ℝ)*L^2/η)*d := by
  rw [(roundedMax_hasFDerivAt_at dUx dVx).fderiv, (roundedMax_hasFDerivAt_at dUy dVy).fderiv]
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hAy
  set wx := smoothMaximumLeftWeight η (U x) (V x) with hwx
  set wy := smoothMaximumLeftWeight η (U y) (V y) with hwy
  set vx := smoothMaximumRightWeight η (U x) (V x) with hvx
  set vy := smoothMaximumRightWeight η (U y) (V y) with hvy
  obtain ⟨hw0,_,hv0,_,hsum⟩ := smoothMaximum_weights hη (U x) (V x)
  have hC0 : 0 ≤ (smoothMaximumDerivativeConstant : ℝ) := NNReal.coe_nonneg _
  have hs := (smoothAbs_deriv_lipschitz hη).dist_le_mul (U x - V x) (U y - V y)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_div] at hs
  change _ ≤ (smoothMaximumDerivativeConstant : ℝ)/η * _ at hs
  have hdiff : |(U x - V x) - (U y - V y)| ≤ 2*L*d := by
    have h := abs_sub (U x - U y) (V x - V y)
    rw [show U x - V x - (U y - V y) = (U x - U y) - (V x - V y) by ring]
    linarith
  have hw : |wx - wy| ≤ (smoothMaximumDerivativeConstant : ℝ)/η*(L*d) := by
    have he : wx - wy =
        (deriv (smoothAbs η) (U x - V x) - deriv (smoothAbs η) (U y - V y))/2 := by
      rw [hwx, hwy]
      unfold smoothMaximumLeftWeight
      ring
    rw [he, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h2 := hs.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
    have e : (smoothMaximumDerivativeConstant : ℝ)/η*(2*L*d)/2 =
        (smoothMaximumDerivativeConstant : ℝ)/η*(L*d) := by ring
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
  have h1 : ‖wx • (fderiv ℝ U x - fderiv ℝ U y)‖ ≤ wx*(M*d) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_left hA hw0
  have h2 : ‖vx • (fderiv ℝ V x - fderiv ℝ V y)‖ ≤ vx*(M*d) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv0]
    exact mul_le_mul_of_nonneg_left hB hv0
  have hQ0 : 0 ≤ (smoothMaximumDerivativeConstant : ℝ)/η*(L*d) := by positivity
  have h3 : ‖(wx - wy) • fderiv ℝ U y‖ ≤ (smoothMaximumDerivativeConstant : ℝ)/η*(L*d)*L := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hw hAy (norm_nonneg _) hQ0
  have h4 : ‖(vx - vy) • fderiv ℝ V y‖ ≤ (smoothMaximumDerivativeConstant : ℝ)/η*(L*d)*L := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul hw hBy (norm_nonneg _) hQ0
  have t0 := norm_add_le
    (wx • (fderiv ℝ U x - fderiv ℝ U y) + vx • (fderiv ℝ V x - fderiv ℝ V y))
    ((wx - wy) • fderiv ℝ U y + (vx - vy) • fderiv ℝ V y)
  have t1 := norm_add_le (wx • (fderiv ℝ U x - fderiv ℝ U y))
    (vx • (fderiv ℝ V x - fderiv ℝ V y))
  have t2 := norm_add_le ((wx - wy) • fderiv ℝ U y) ((vx - vy) • fderiv ℝ V y)
  have hMd : wx*(M*d) + vx*(M*d) = M*d := by rw [← add_mul, hsum, one_mul]
  have e : (M + 2*(smoothMaximumDerivativeConstant : ℝ)*L^2/η)*d =
      M*d + ((smoothMaximumDerivativeConstant : ℝ)/η*(L*d)*L +
        (smoothMaximumDerivativeConstant : ℝ)/η*(L*d)*L) := by
    field_simp
    ring
  rw [e]
  linarith

/-- The gradient of the rounding at a point is bounded below by the rate of
its active branches in one direction. -/
theorem roundedMax_gradient_lower_at (hη : 0 < η) {x u : E} (dU : DifferentiableAt ℝ U x)
    (dV : DifferentiableAt ℝ V x) {m : ℝ} (hu : ‖u‖ ≤ 1)
    (hUu : V x - U x < η → m ≤ fderiv ℝ U x u) (hVu : U x - V x < η → m ≤ fderiv ℝ V x u) :
    m ≤ ‖fderiv ℝ (roundedMax η U V) x‖ := by
  obtain ⟨hw0,_,hv0,_,hsum⟩ := smoothMaximum_weights hη (U x) (V x)
  have hval : m ≤ fderiv ℝ (roundedMax η U V) x u := by
    rw [(roundedMax_hasFDerivAt_at dU dV).fderiv]
    change m ≤ smoothMaximumLeftWeight η (U x) (V x) * fderiv ℝ U x u +
      smoothMaximumRightWeight η (U x) (V x) * fderiv ℝ V x u
    by_cases h1 : η ≤ V x - U x
    · obtain ⟨e1,e2⟩ := smoothMaximum_weights_of_right hη h1
      rw [e1, e2, zero_mul, one_mul, zero_add]
      exact hVu (by linarith)
    · by_cases h2 : η ≤ U x - V x
      · obtain ⟨e1,e2⟩ := smoothMaximum_weights_of_left hη h2
        rw [e1, e2, zero_mul, one_mul, add_zero]
        exact hUu (by linarith)
      · have a1 := mul_le_mul_of_nonneg_left (hUu (not_le.mp h1)) hw0
        have a2 := mul_le_mul_of_nonneg_left (hVu (not_le.mp h2)) hv0
        have a3 : smoothMaximumLeftWeight η (U x) (V x) * m +
            smoothMaximumRightWeight η (U x) (V x) * m = m := by rw [← add_mul, hsum, one_mul]
        linarith
  have hop := (fderiv ℝ (roundedMax η U V) x).le_opNorm u
  rw [Real.norm_eq_abs] at hop
  have h1 : fderiv ℝ (roundedMax η U V) x u ≤ ‖fderiv ℝ (roundedMax η U V) x‖ * ‖u‖ :=
    (le_abs_self _).trans hop
  have h2 : ‖fderiv ℝ (roundedMax η U V) x‖ * ‖u‖ ≤ ‖fderiv ℝ (roundedMax η U V) x‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hu
  linarith

/-- Local reach of the zero level of a smooth-maximum rounding. The two
functions are controlled only on the balls of radius `r₀` about the points
of the level, and each branch is tested only where it is active. -/
theorem roundedMax_level_reach (hη : 0 < η) {L M m r₀ r : ℝ} (hM : 0 ≤ M) (hm : 0 < m)
    (hr₀ : 0 < r₀) (hr : 0 < r) (hr2 : 2*r ≤ r₀)
    (hrK : 2*r*(M + 2*(smoothMaximumDerivativeConstant : ℝ)*L^2/η) < m)
    (hdiff : ∀ x, roundedMax η U V x = 0 → ∀ z ∈ closedBall x r₀,
      DifferentiableAt ℝ U z ∧ DifferentiableAt ℝ V z)
    (hval : ∀ x, roundedMax η U V x = 0 → ∀ z ∈ closedBall x r₀, ∀ w ∈ closedBall x r₀,
      |U z - U w| ≤ L*‖z - w‖ ∧ |V z - V w| ≤ L*‖z - w‖)
    (hder : ∀ x, roundedMax η U V x = 0 → ∀ z ∈ closedBall x r₀, ∀ w ∈ closedBall x r₀,
      ‖fderiv ℝ U z - fderiv ℝ U w‖ ≤ M*‖z - w‖ ∧ ‖fderiv ℝ V z - fderiv ℝ V w‖ ≤ M*‖z - w‖)
    (hbd : ∀ x, roundedMax η U V x = 0 → ∀ z ∈ closedBall x r₀,
      ‖fderiv ℝ U z‖ ≤ L ∧ ‖fderiv ℝ V z‖ ≤ L)
    (hdir : ∀ x, roundedMax η U V x = 0 → ∃ u : E, ‖u‖ ≤ 1 ∧
      (V x - U x < η → m ≤ fderiv ℝ U x u) ∧ (U x - V x < η → m ≤ fderiv ℝ V x u)) :
    InjOn (fun p : E × ℝ => p.1 + p.2 • normal (roundedMax η U V) p.1)
      ({x | roundedMax η U V x = 0} ×ˢ Ioo (-r) r) := by
  have hL0 : ∀ x, roundedMax η U V x = 0 → 0 ≤ L := fun x hx =>
    (norm_nonneg _).trans (hbd x hx x (mem_closedBall_self hr₀.le)).1
  have hK0 : ∀ x, roundedMax η U V x = 0 →
      0 ≤ M + 2*(smoothMaximumDerivativeConstant : ℝ)*L^2/η := fun x hx => by
    have hC := smoothMaximumDerivativeConstant.coe_nonneg
    positivity
  by_cases hne : ∃ x, roundedMax η U V x = 0
  · obtain ⟨x₀,hx₀⟩ := hne
    apply level_normalOffset_injOn_local hr₀ (hK0 x₀ hx₀) hm hr hr2 hrK
    · intro x hx z hz
      obtain ⟨dU,dV⟩ := hdiff x hx z hz
      exact (roundedMax_hasFDerivAt_at dU dV).differentiableAt
    · intro x hx z hz w hw
      obtain ⟨dUz,dVz⟩ := hdiff x hx z hz
      obtain ⟨dUw,dVw⟩ := hdiff x hx w hw
      obtain ⟨v1,v2⟩ := hval x hx z hz w hw
      obtain ⟨d1,d2⟩ := hder x hx z hz w hw
      obtain ⟨b1,b2⟩ := hbd x hx w hw
      exact roundedMax_fderiv_norm_sub_le hη dUz dVz dUw dVw (norm_nonneg _) v1 v2 d1 d2 b1 b2
    · intro x hx
      obtain ⟨u,hu,h1,h2⟩ := hdir x hx
      obtain ⟨dU,dV⟩ := hdiff x hx x (mem_closedBall_self hr₀.le)
      exact roundedMax_gradient_lower_at hη dU dV hu h1 h2
  · rintro ⟨x,t⟩ ⟨hx,_⟩
    exact absurd ⟨x,hx⟩ hne

end Rounding

end ExtendibilityPaper.SectionNine.ReverseArmMetricLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.level_normalOffset_injOn_local,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.roundedMax_fderiv_norm_sub_le,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.roundedMax_level_reach] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.roundedMax_level_reach
