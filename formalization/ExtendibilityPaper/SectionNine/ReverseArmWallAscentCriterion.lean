import ExtendibilityPaper.SectionNine.ReverseArmPhysicalDefinersWall

/-! # Active branches of a rounding and normals along straight segments

Two general statements used for the wall and the slab of a completed arm
hole. First, the gradient of a smooth-maximum rounding only involves the
branches whose weight is nonzero. A branch is tested only where it is within
`η` of the other one, so on a pure face a single branch suffices. The
tameness criterion is restated with this weaker input. Second, if the
boundary sphere of a tame disk contains a straight segment through a point,
the unit normal there is orthogonal to the segment. This follows from the
reach inequality at the point and uses no tangent space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmWallAscent
open ExtendibilityPaper.Geometry RoundBall ReverseCompletedArm ReverseCompletedArmTameness

section Criterion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {η : ℝ} {U V : E → ℝ}

/-- The gradient of the rounding is bounded below by the rate of the active
branches in one direction. A branch is active where it is less than `η`
below the other one. -/
theorem roundedMax_gradient_lower_active (hη : 0 < η) (hU : Differentiable ℝ U)
    (hV : Differentiable ℝ V) {m : ℝ} {x u : E} (hu : ‖u‖ ≤ 1)
    (hUu : V x - U x < η → m ≤ fderiv ℝ U x u) (hVu : U x - V x < η → m ≤ fderiv ℝ V x u) :
    m ≤ ‖fderiv ℝ (roundedMax η U V) x‖ := by
  obtain ⟨hw0,_,hv0,_,hsum⟩ := smoothMaximum_weights hη (U x) (V x)
  have hval : m ≤ fderiv ℝ (roundedMax η U V) x u := by
    rw [roundedMax_fderiv hU hV]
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

end Criterion

section Disk
variable {d : ℕ} [NeZero d] (G : SmoothDiskEmbedding d)
variable {η : ℝ} {U V : Ambient d → ℝ} {L M : ℝ≥0}

/-- Tameness from a gradient bound on the level of the rounding. -/
theorem isTameBoundary_of_roundedMax_gradient (hη : 0 < η) (hU : ContDiff ℝ ∞ U)
    (hV : ContDiff ℝ ∞ V) (LU : LipschitzWith L U) (LV : LipschitzWith L V)
    (MU : LipschitzWith M (fderiv ℝ U)) (MV : LipschitzWith M (fderiv ℝ V))
    (hL : 0 < (L:ℝ)) {m : ℝ} (hm : 0 < m)
    (hgrad : ∀ x, roundedMax η U V x = 0 → m ≤ ‖fderiv ℝ (roundedMax η U V) x‖)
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
      have hz : (smoothMaximumDerivativeConstant : ℝ) = 0 :=
        le_antisymm (not_lt.mp (fun h => hcon (by exact_mod_cast h))) hC
      have hl := (smoothAbs_deriv_lipschitz hη).dist_le_mul η (-η)
      rw [NNReal.coe_div, hz, zero_div, zero_mul, Real.dist_eq,
        smoothAbs_deriv_eq_one hη le_rfl, smoothAbs_deriv_eq_neg_one hη (by linarith)] at hl
      norm_num at hl
    have hCpos : 0 < (smoothMaximumDerivativeConstant : ℝ) := by exact_mod_cast hpos
    positivity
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

/-- Tameness of a disk whose boundary is the zero level of a rounding, with
a direction that increases only the active branches at each point of the
level. On a pure face one branch alone is tested. -/
theorem isTameBoundary_of_roundedMax_active (hη : 0 < η) (hU : ContDiff ℝ ∞ U)
    (hV : ContDiff ℝ ∞ V) (LU : LipschitzWith L U) (LV : LipschitzWith L V)
    (MU : LipschitzWith M (fderiv ℝ U)) (MV : LipschitzWith M (fderiv ℝ V))
    (hL : 0 < (L:ℝ)) {m : ℝ} (hm : 0 < m)
    (hdir : ∀ x, roundedMax η U V x = 0 → ∃ u : Ambient d, ‖u‖ ≤ 1 ∧
      (V x - U x < η → m ≤ fderiv ℝ U x u) ∧ (U x - V x < η → m ≤ fderiv ℝ V x u))
    (heq : range G.boundaryMap = {x | roundedMax η U V x = 0}) :
    G.IsTameBoundary (m/(4*(roundingConstant η L M : ℝ))) := by
  apply isTameBoundary_of_roundedMax_gradient G hη hU hV LU LV MU MV hL hm _ heq
  intro x hx
  obtain ⟨u,hu,h1,h2⟩ := hdir x hx
  exact roundedMax_gradient_lower_active hη (hU.differentiable (by simp))
    (hV.differentiable (by simp)) hu h1 h2

end Disk

section Segment
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

include hTube in
/-- If the boundary sphere of a tame disk contains a straight segment
through a boundary point, the unit normal at that point is orthogonal to the
direction of the segment. -/
theorem normal_orthogonal_of_segment (hR : 0 < R) (x : Boundary d) (e : Ambient d) {ε : ℝ}
    (hε : 0 < ε) (hseg : ∀ s : ℝ, |s| < ε → F.boundaryMap x + s • e ∈ range F.boundaryMap) :
    ⟪normal.map x,e⟫_ℝ = 0 := by
  by_contra hne
  have hc : 0 < |⟪e,normal.map x⟫_ℝ| := by
    rw [real_inner_comm]
    exact abs_pos.mpr hne
  set c := |⟪e,normal.map x⟫_ℝ| with hcdef
  set s := min (ε/2) (R*c/(2*(‖e‖^2+1))) with hsdef
  have hs : 0 < s := lt_min (half_pos hε) (by positivity)
  have hsε : |s| < ε := by
    rw [abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hs2 : s*(2*(‖e‖^2+1)) ≤ R*c := by
    have h := min_le_right (ε/2) (R*c/(2*(‖e‖^2+1)))
    rwa [le_div_iff₀ (by positivity)] at h
  have h := reach_inner F normal hTube hR x (hseg s hsε)
  rw [show F.boundaryMap x - (F.boundaryMap x + s • e) = -(s • e) by abel, inner_neg_left,
    real_inner_smul_left, abs_neg, abs_mul, abs_of_pos hs, norm_neg, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at h
  have h3 : s*(R*c) ≤ s*(s*‖e‖^2) := by nlinarith [h]
  have h4 : R*c ≤ s*‖e‖^2 := le_of_mul_le_mul_left h3 hs
  nlinarith [mul_pos hR hc]

end Segment

end ExtendibilityPaper.SectionNine.ReverseArmWallAscent

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmWallAscent.roundedMax_gradient_lower_active,
      ``ExtendibilityPaper.SectionNine.ReverseArmWallAscent.isTameBoundary_of_roundedMax_active,
      ``ExtendibilityPaper.SectionNine.ReverseArmWallAscent.normal_orthogonal_of_segment] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
