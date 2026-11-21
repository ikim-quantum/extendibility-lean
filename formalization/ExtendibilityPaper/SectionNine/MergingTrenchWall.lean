import ExtendibilityPaper.Geometry.SmoothDiskSignedDistanceRegularity
import ExtendibilityPaper.Geometry.NearestPointDerivative
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-! Metric estimates for cutting the merging bridge along a rim. -/
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)
variable {s : ℝ} (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- Squared distance to the physical rim, corrected by the signed height above the sphere. -/
def trenchFunction (rim : Set (Ambient d)) (a : ℝ) (x : Ambient d) : ℝ :=
  infDist x rim ^ 2 - a * F.signedNormalHeight ν tube x + a^2/4

omit [NeZero d] in
private theorem normal_shift_sq (w N : Ambient d) (t : ℝ) (hN : ‖N‖ = 1) :
    ‖w + t • N‖^2 = ‖w‖^2 + 2*t*⟪w,N⟫_ℝ + t^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hN, Real.norm_eq_abs, mul_one, sq_abs]
  ring

include tube in
private theorem boundary_chord (p : Boundary d) {y : Ambient d} (hy : y ∈ range F.boundaryMap)
    {a : ℝ} (ha : 0 < a) (hs : a ≤ s/4) :
    6*a*|⟪F.boundaryMap p-y,ν.map p⟫_ℝ| ≤ ‖F.boundaryMap p-y‖^2 := by
  obtain ⟨q,rfl⟩ := hy
  have side (t : ℝ) (ht : |t| < s) :
      0 ≤ ‖F.boundaryMap p-F.boundaryMap q‖^2 + 2*t*⟪F.boundaryMap p-F.boundaryMap q,ν.map p⟫_ℝ := by
    have near := F.toImmersedRegion.normalTube_isNearest ν tube p t ht q
    rw [F.toImmersedRegion.normalTube_dist,dist_eq_norm] at near
    change |t| ≤ ‖F.boundaryMap p + t • ν.map p - F.boundaryMap q‖ at near
    rw [add_sub_right_comm] at near
    have sq := sq_le_sq' (by linarith [abs_nonneg t, norm_nonneg (F.boundaryMap p-F.boundaryMap q+t • ν.map p)]) near
    rw [sq_abs,normal_shift_sq _ _ _ (ν.norm_one p)] at sq
    linarith
  have pos := side (3*a) (by rw [abs_of_pos (by positivity)]; linarith)
  have neg := side (-(3*a)) (by rw [abs_neg,abs_of_pos (by positivity)]; linarith)
  rcases le_total 0 ⟪F.boundaryMap p-F.boundaryMap q,ν.map p⟫_ℝ with hp|hp
  · rw [abs_of_nonneg hp]; linarith
  · rw [abs_of_nonpos hp]; linarith

/-- On the lower half of the trench wall the gradient has norm at least
`a/3`. At the top seam its normal component has magnitude at most `a/40`.
Both bounds are independent of derivatives of the curvature of the sphere. -/
theorem trench_wall_estimates {rim : Set (Ambient d)} (hcompact : IsCompact rim)
    (hrim : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {a n : ℝ} (ha : 0 < a) (hs : a ≤ s/4)
    (p : Boundary d) (hn : |n| < s) (top : n ≤ a/2)
    (wall : trenchFunction F ν tube rim a (WorkingCollar.normalTube F.toImmersedRegion ν (p,n)) = a^2/16) :
    let x := WorkingCollar.normalTube F.toImmersedRegion ν (p,n)
    a/4 ≤ n ∧ infDist x rim < 3*a/4 ∧ a/3 ≤ ‖fderiv ℝ (trenchFunction F ν tube rim a) x‖ ∧
      (n = a/2 → |fderiv ℝ (trenchFunction F ν tube rim a) x (ν.map p)| ≤ a/40) := by
  intro x
  have height := F.signedNormalHeight_normalTube ν tube p n hn
  change F.signedNormalHeight ν tube x = n at height
  change infDist x rim^2 - a * F.signedNormalHeight ν tube x + a^2/4 = a^2/16 at wall
  rw [height] at wall
  have hdist : |n| ≤ infDist x rim := by
    rw [← F.toImmersedRegion.normalTube_infDist ν tube p n hn]
    exact infDist_le_infDist_of_subset hsub hrim
  have sqdist := sq_le_sq' (by linarith [abs_nonneg n, infDist_nonneg (x:=x) (s:=rim)]) hdist
  rw [sq_abs] at sqdist
  have low : a/4 ≤ n := by nlinarith [sq_nonneg (n-a/4)]
  have close : infDist x rim < 3*a/4 := by
    by_contra! far
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr top), mul_nonneg (sub_nonneg.mpr far)
      (show 0 ≤ infDist x rim + 3*a/4 by linarith [infDist_nonneg (x:=x) (s:=rim)]), sq_pos_of_pos ha]
  have hx : x ∈ thickening s rim := (mem_thickening_iff_infDist_lt hrim).mpr (by linarith)
  let y := (NearestPoint.map hcompact s ⟨x,hx⟩).val
  let w := F.boundaryMap p-y
  let N := ν.map p
  have unit : ‖N‖ = 1 := ν.norm_one p
  have chord : 6*a*|⟪w,N⟫_ℝ| ≤ ‖w‖^2 :=
    boundary_chord F ν tube p (hsub (NearestPoint.map hcompact s ⟨x,hx⟩).property) ha hs
  have disp : x-y = w+n • N := add_sub_right_comm _ _ _
  have dst : ‖w+n • N‖ = infDist x rim := by
    rw [← disp,← dist_eq_norm]
    exact NearestPoint.map_dist hcompact s ⟨x,hx⟩
  rw [←dst,normal_shift_sq _ _ _ unit] at wall
  have lowerPair : -(a*|⟪w,N⟫_ℝ|) ≤ 2*n*⟪w,N⟫_ℝ := by
    nlinarith [mul_nonneg (show 0 ≤ 2*n by linarith) (show 0 ≤ ⟪w,N⟫_ℝ + |⟪w,N⟫_ℝ| by linarith [neg_abs_le ⟪w,N⟫_ℝ]),
      mul_nonneg (show 0 ≤ a-2*n by linarith) (abs_nonneg ⟪w,N⟫_ℝ)]
  have smallPair : a*|⟪w,N⟫_ℝ| ≤ a^2/80 := by nlinarith [sq_nonneg (n-a/2)]
  let v := (2:ℝ) • (w + (n-a/2) • N)
  have deriv : HasFDerivAt (trenchFunction F ν tube rim a) (innerSL ℝ v) x := by
    have D := ((NearestPoint.hasFDerivAt_infDist_sq hcompact s reach hx).sub
      ((F.hasFDerivAt_signedNormalHeight_normalTube ν tube curv p n hn).const_mul a)).add_const (a^2/4)
    have differential : innerSL ℝ v = (2:ℝ) • innerSL ℝ (x-y) - a • innerSL ℝ N := by
      ext z
      simp only [v, sub_apply, smul_apply, innerSL_apply_apply,
        real_inner_smul_left, inner_add_left, smul_eq_mul, disp]
      ring
    rw [differential]
    exact D
  refine ⟨low,close,?_,?_⟩
  · rw [deriv.fderiv,innerSL_apply_norm]
    have bound : a/6 ≤ ‖w + (n-a/2) • N‖ := by
      apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [normal_shift_sq _ _ _ unit]
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (le_abs_self ⟪w,N⟫_ℝ)), sq_nonneg a]
    simpa only [v,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] using
      (show a/3 ≤ 2 * ‖w+(n-a/2) • N‖ by linarith)
  · intro seam
    rw [deriv.fderiv]
    simp only [v,seam,sub_self,zero_smul,add_zero,innerSL_apply_apply,real_inner_smul_left,abs_mul]
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    by_contra! bad
    nlinarith [mul_pos ha (sub_pos.mpr bad)]
end ExtendibilityPaper.SectionNine.StandardMerging
