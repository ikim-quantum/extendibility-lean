import ExtendibilityPaper.SectionNine.ReverseArmHeightWallMetric

/-! # The gradient of the rounded wall and slab on their common level

Below the equator the closed slab of thickness `a` is the sublevel of the
wall function of radius `a` about the lower patch, and the wall of the
upper hole is the level of the wall function of radius `c` about the upper
patch. On the zero level of their smooth maximum of width `η`, with
`3η/2 ≤ (175/256) a^2` and `a ≤ c ≤ 2a`, the gradient has norm at least
`9a/16`. Where the slab function is below `-3η/2` the smooth maximum is the
wall function and the gradient has norm `2c`. Elsewhere the point is at
distance at least `9a/16` from the lower patch and the two gradients have a
common ascent direction. Both functions are only differentiable inside the
reach tubes of the patches, so the derivative of the smooth maximum is
computed pointwise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped Manifold ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmHeightWall
open ExtendibilityPaper.Geometry RoundBall ReverseCompletedArm ReverseCompletedArmTameness

section Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {η : ℝ} {U V : E → ℝ} {x : E}

/-- The derivative of the smooth maximum at a point where both functions
are differentiable. -/
theorem roundedMax_hasFDerivAt_of_at (hU : DifferentiableAt ℝ U x)
    (hV : DifferentiableAt ℝ V x) :
    HasFDerivAt (roundedMax η U V)
      (smoothMaximumLeftWeight η (U x) (V x) • fderiv ℝ U x +
        smoothMaximumRightWeight η (U x) (V x) • fderiv ℝ V x) x := by
  have h := (smoothMaximum_hasFDerivAt η (U x,V x)).comp x
    (hU.hasFDerivAt.prodMk hV.hasFDerivAt)
  exact h

/-- A common ascent direction at a point bounds the gradient of the smooth
maximum from below there. -/
theorem roundedMax_gradient_lower_at (hη : 0 < η) (hU : DifferentiableAt ℝ U x)
    (hV : DifferentiableAt ℝ V x) {m : ℝ} {u : E} (hu : ‖u‖ ≤ 1)
    (hUu : m ≤ fderiv ℝ U x u) (hVu : m ≤ fderiv ℝ V x u) :
    m ≤ ‖fderiv ℝ (roundedMax η U V) x‖ := by
  obtain ⟨hw0,_,hv0,_,hsum⟩ := smoothMaximum_weights hη (U x) (V x)
  have hval : m ≤ fderiv ℝ (roundedMax η U V) x u := by
    rw [(roundedMax_hasFDerivAt_of_at hU hV).fderiv]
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

/-- Where the first function exceeds the second by the width, the smooth
maximum has the derivative of the first. -/
theorem roundedMax_fderiv_of_left (hη : 0 < η) (hU : DifferentiableAt ℝ U x)
    (hV : DifferentiableAt ℝ V x) (h : η ≤ U x - V x) :
    fderiv ℝ (roundedMax η U V) x = fderiv ℝ U x := by
  obtain ⟨h1,h2⟩ := smoothMaximum_weights_of_left hη h
  rw [(roundedMax_hasFDerivAt_of_at hU hV).fderiv, h1, h2, one_smul, zero_smul, add_zero]

end Pointwise

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d) {R : ℝ}

/-- On the zero level of the smooth maximum of the wall function of the
upper hole and of the slab function below the equator, the gradient has
norm at least `9a/16`. -/
theorem rounded_level_gradient_lower (htame : F.IsTameBoundary R)
    (hΓ : HasReach (F.equator i) R) {a c η : ℝ} (ha : 0 < a) (h8 : 8*a ≤ R) (hη : 0 < η)
    (hηa : 3/2*η ≤ 175/256*a^2) (hac : a ≤ c) (hc2 : c ≤ 2*a) {x : Ambient d}
    (hlu : infDist x (F.lowerPatch i) ≤ infDist x (F.upperPatch i))
    (h0 : roundedMax η (patchWall (F.upperPatch i) c) (patchWall (F.lowerPatch i) a) x = 0) :
    9/16*a ≤ ‖fderiv ℝ (roundedMax η (patchWall (F.upperPatch i) c)
      (patchWall (F.lowerPatch i) a)) x‖ := by
  have hR : 0 < R := by linarith
  have hc0 : 0 ≤ c := by linarith
  set Wf := patchWall (F.upperPatch i) c with hWf
  set Vf := patchWall (F.lowerPatch i) a with hVf
  have h0' : smoothMaximum η (Wf x) (Vf x) = 0 := h0
  have hmax := max_le_smoothMaximum hη (Wf x) (Vf x)
  rw [h0'] at hmax
  have hW0 : Wf x ≤ 0 := (le_max_left _ _).trans hmax
  have hV0 : Vf x ≤ 0 := (le_max_right _ _).trans hmax
  have hD : infDist x (F.upperPatch i) ≤ c := (patchWall_nonpos_iff hc0 x).mp hW0
  have ht : infDist x (F.lowerPatch i) ≤ a := (patchWall_nonpos_iff ha.le x).mp hV0
  have hreachL := F.lowerPatch_hasReach i htame hΓ
  have hreachU := F.upperPatch_hasReach i htame hΓ
  have hxU : x ∈ thickening R (F.upperPatch i) :=
    (mem_thickening_iff_infDist_lt (upperPatch_nonempty F i)).mpr (by linarith)
  have hxL : x ∈ thickening R (F.lowerPatch i) :=
    (mem_thickening_iff_infDist_lt (lowerPatch_nonempty F i)).mpr (by linarith)
  have hdW : DifferentiableAt ℝ Wf x :=
    (patchWall_hasFDerivAt (F.isCompact_upperPatch i) hreachU c hxU).differentiableAt
  have hdV : DifferentiableAt ℝ Vf x :=
    (patchWall_hasFDerivAt (F.isCompact_lowerPatch i) hreachL a hxL).differentiableAt
  by_cases hdeep : Vf x < -(3/2*η)
  · -- the slab function is far below: the level is the wall
    have hup := smoothMaximum_le_max_add hη (Wf x) (Vf x)
    rw [h0'] at hup
    have hWge : -(η/2) ≤ Wf x := by
      rcases le_max_iff.mp (by linarith : -(η/2) ≤ max (Wf x) (Vf x)) with h | h
      · exact h
      · linarith
    have hgap : η ≤ Wf x - Vf x := by linarith
    have hWzero : Wf x = 0 := by
      rw [← h0', smoothMaximum_eq_left hη hgap]
    rw [roundedMax_fderiv_of_left hη hdW hdV hgap,
      patchWall_norm_fderiv_level (F.isCompact_upperPatch i) hreachU hc0 hxU hWzero]
    linarith
  · -- the point is close to the lower face: common ascent
    have hVge : -(3/2*η) ≤ Vf x := not_lt.mp hdeep
    have ht2 : (9/16*a)^2 ≤ infDist x (F.lowerPatch i)^2 := by
      have hv : Vf x = infDist x (F.lowerPatch i)^2 - a^2 := rfl
      nlinarith
    have hlo : 9/16*a ≤ infDist x (F.lowerPatch i) :=
      (pow_le_pow_iff_left₀ (by positivity) infDist_nonneg two_ne_zero).mp ht2
    obtain ⟨u,hu,h1,h2⟩ := exists_common_ascent F i htame hΓ (c := c) (s := a) ha h8 hlo ht hlu
      (hD.trans hc2)
    have hm := roundedMax_gradient_lower_at hη hdW hdV hu (hlu.trans h1) h2
    linarith

end ExtendibilityPaper.SectionNine.ReverseArmHeightWall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.roundedMax_hasFDerivAt_of_at,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.roundedMax_gradient_lower_at,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.roundedMax_fderiv_of_left,
      ``ExtendibilityPaper.SectionNine.ReverseArmHeightWall.rounded_level_gradient_lower] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmHeightWall.rounded_level_gradient_lower
