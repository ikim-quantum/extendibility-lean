import ExtendibilityPaper.SectionNine.ReverseArmMetricLevelReach

/-! # Reach of the rounded metric level of a completed arm hole

The hole is the zero sublevel of the smooth maximum of the wall function
`dist(x,upper patch)^2 - c^2` and the slab function `dist(x,∂F)^2 - a^2`.
For a disk of tame radius `R ≥ 8a` with equator reach `R` and a wall radius
`c ≤ 2a`, both functions are controlled on the ball of radius `a` about
every point of the level: they are differentiable there, `6a`-Lipschitz,
and their derivatives are `2`-Lipschitz. The local reach theorem then gives
the normal tube of the level at every radius `r` with `2r ≤ a` and
`2r*(2 + 72*C*a^2/η) < m`, where `m` is the rate of the active branches on
the level. With `η` a fixed fraction of `a^2` and `m` a fixed fraction of
`a` the radius is a fixed fraction of `a`. Only the reach of the upper
patch and of the boundary sphere is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricLevel
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothLevel RoundBall
  ReverseCompletedArmTameness ReverseArmHeightWall

variable {d : ℕ} [NeZero d]

/-- Control of a squared-distance wall function on a ball about a point
close to the set. -/
theorem patchWall_ball_control {S : Set (Ambient d)} (hS : IsCompact S) (hne : S.Nonempty)
    {R : ℝ} (hreach : HasReach S R) (hR : 0 < R) (c : ℝ) {x : Ambient d} {ρ₀ a : ℝ}
    (hx : infDist x S ≤ ρ₀) (hρ : ρ₀ + a ≤ R/2) {z w : Ambient d}
    (hz : z ∈ closedBall x a) (hw : w ∈ closedBall x a) :
    DifferentiableAt ℝ (patchWall S c) z ∧
      |patchWall S c z - patchWall S c w| ≤ 2*(ρ₀+a)*‖z - w‖ ∧
      ‖fderiv ℝ (patchWall S c) z - fderiv ℝ (patchWall S c) w‖ ≤ 2*‖z - w‖ ∧
      ‖fderiv ℝ (patchWall S c) z‖ ≤ 2*(ρ₀+a) := by
  have hdz : infDist z S ≤ ρ₀ + a :=
    infDist_le_infDist_add_dist.trans (add_le_add hx (mem_closedBall.mp hz))
  have hdw : infDist w S ≤ ρ₀ + a :=
    infDist_le_infDist_add_dist.trans (add_le_add hx (mem_closedBall.mp hw))
  have hρ0 : 0 ≤ ρ₀ + a := infDist_nonneg.trans hdz
  have hzt : z ∈ thickening R S := (mem_thickening_iff_infDist_lt hne).mpr (by linarith)
  have cth (v : Ambient d) (hv : infDist v S ≤ ρ₀ + a) : v ∈ cthickening (R/2) S := by
    obtain ⟨y,hy,hyd⟩ := hS.exists_infDist_eq_dist hne v
    exact mem_cthickening_of_dist_le v y (R/2) S hy (by rw [← hyd]; linarith)
  refine ⟨(patchWall_hasFDerivAt hS hreach c hzt).differentiableAt,?_,?_,?_⟩
  · have h := (patchWall_lipschitzOn (S := S) c hρ0).dist_le_mul z hdz w hdw
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h
  · have h := (patchWall_fderiv_lipschitzOn hS hreach c hR).dist_le_mul z (cth z hdz) w
      (cth w hdw)
    rw [dist_eq_norm, dist_eq_norm] at h
    simpa using h
  · rw [patchWall_norm_fderiv hS hreach c hzt]
    linarith

variable (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The rounded metric level function of the hole over the upper patch. -/
def metricLevel (η a c : ℝ) : Ambient d → ℝ :=
  roundedMax η (patchWall (F.upperPatch i) c) (patchWall (range F.boundaryMap) a)

/-- Reach of the rounded metric level. The gradient input is a direction of
norm at most one that increases the active branches at rate `m` at every
point of the level. -/
theorem metricLevel_reach {R a c η m r : ℝ} (htame : F.IsTameBoundary R)
    (hΓ : HasReach (F.equator i) R) (ha : 0 < a) (h8 : 8*a ≤ R) (hc : 0 ≤ c) (hc2 : c ≤ 2*a)
    (hη : 0 < η) (hm : 0 < m) (hr : 0 < r) (hr2 : 2*r ≤ a)
    (hrK : 2*r*(2 + 2*(smoothMaximumDerivativeConstant : ℝ)*(6*a)^2/η) < m)
    (hdir : ∀ x, metricLevel F i η a c x = 0 → ∃ u : Ambient d, ‖u‖ ≤ 1 ∧
      (patchWall (range F.boundaryMap) a x - patchWall (F.upperPatch i) c x < η →
        m ≤ fderiv ℝ (patchWall (F.upperPatch i) c) x u) ∧
      (patchWall (F.upperPatch i) c x - patchWall (range F.boundaryMap) a x < η →
        m ≤ fderiv ℝ (patchWall (range F.boundaryMap) a) x u)) :
    InjOn (fun p : Ambient d × ℝ => p.1 + p.2 • normal (metricLevel F i η a c) p.1)
      ({x | metricLevel F i η a c x = 0} ×ˢ Ioo (-r) r) := by
  have hR : 0 < R := by linarith
  have hSu := F.isCompact_upperPatch i
  have hnu := upperPatch_nonempty F i
  have hru : HasReach (F.upperPatch i) R := F.upperPatch_hasReach i htame hΓ
  have hSb := F.isCompact_boundary
  have hnb := ReverseArmPhysicalDefiners.boundary_nonempty F
  have hrb : HasReach (range F.boundaryMap) R := by
    rw [F.boundaryMap_range_eq_frontier]
    exact F.frontier_hasReach htame
  have hlevel (x : Ambient d) (hx : metricLevel F i η a c x = 0) :
      infDist x (F.upperPatch i) ≤ c ∧ infDist x (range F.boundaryMap) ≤ a := by
    have h := max_le_smoothMaximum hη (patchWall (F.upperPatch i) c x)
      (patchWall (range F.boundaryMap) a x)
    have hx' : smoothMaximum η (patchWall (F.upperPatch i) c x)
        (patchWall (range F.boundaryMap) a x) = 0 := hx
    rw [hx'] at h
    exact ⟨(patchWall_nonpos_iff hc x).mp ((le_max_left _ _).trans h),
      (patchWall_nonpos_iff ha.le x).mp ((le_max_right _ _).trans h)⟩
  have ctrlU (x : Ambient d) (hx : metricLevel F i η a c x = 0) {z w : Ambient d}
      (hz : z ∈ closedBall x a) (hw : w ∈ closedBall x a) :=
    patchWall_ball_control hSu hnu hru hR c (hlevel x hx).1 (by linarith : c + a ≤ R/2) hz hw
  have ctrlV (x : Ambient d) (hx : metricLevel F i η a c x = 0) {z w : Ambient d}
      (hz : z ∈ closedBall x a) (hw : w ∈ closedBall x a) :=
    patchWall_ball_control hSb hnb hrb hR a (hlevel x hx).2 (by linarith : a + a ≤ R/2) hz hw
  apply roundedMax_level_reach hη (L := 6*a) (M := 2) (by norm_num) hm ha hr hr2 hrK
  · intro x hx z hz
    exact ⟨(ctrlU x hx hz hz).1,(ctrlV x hx hz hz).1⟩
  · intro x hx z hz w hw
    have h1 := (ctrlU x hx hz hw).2.1
    have h2 := (ctrlV x hx hz hw).2.1
    have hn := norm_nonneg (z - w)
    constructor
    · exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hn)
    · exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  · intro x hx z hz w hw
    exact ⟨(ctrlU x hx hz hw).2.2.1,(ctrlV x hx hz hw).2.2.1⟩
  · intro x hx z hz
    exact ⟨(ctrlU x hx hz hz).2.2.2.trans (by linarith),
      (ctrlV x hx hz hz).2.2.2.trans (by linarith)⟩
  · exact hdir

end ExtendibilityPaper.SectionNine.ReverseArmMetricLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.patchWall_ball_control,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.metricLevel_reach] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.metricLevel_reach
