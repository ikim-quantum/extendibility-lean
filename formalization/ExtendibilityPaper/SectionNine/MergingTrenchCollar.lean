import ExtendibilityPaper.SectionNine.MergingTrenchWall
import ExtendibilityPaper.Geometry.NearestPointAnnulus
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistanceCurvature
import ExtendibilityPaper.Geometry.SmoothDistanceTube

/-! Uniform injectivity of the normal tube along the entire unrounded trench flank. -/
noncomputable section
open Set Metric
open scoped InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)
variable {s : ℝ} (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- The physical level is taken only on the lower half of the normal strip. -/
def trenchFlank (rim : Set (Ambient d)) (a : ℝ) : Set (Ambient d) :=
  {x | trenchFunction F ν tube rim a x = a^2/16 ∧
    ∃ (p : Boundary d) (n : ℝ), |n| < s ∧ n ≤ a/2 ∧ WorkingCollar.normalTube F.toImmersedRegion ν (p,n) = x}

private theorem trench_derivative_on_ball {rim : Set (Ambient d)} (hc : IsCompact rim)
    (reach : HasReach rim s) (curv : F.toImmersedRegion.CurvatureBound ν s)
    {a : ℝ} (ha : 0 < a) (hs : a ≤ s/4) (p : Boundary d) (hp : F.boundaryMap p ∈ rim) :
    let B := closedBall (F.boundaryMap p) (s/2)
    let f := trenchFunction F ν tube rim a
    (∀ z ∈ B, DifferentiableAt ℝ f z) ∧ LipschitzOnWith 3 (fderiv ℝ f) B := by
  intro B f
  have spos : 0 < s := by linarith
  have inRim : B ⊆ cthickening (s/2) rim := fun z hz =>
    mem_cthickening_of_dist_le z (F.boundaryMap p) (s/2) rim hp hz
  have inSphere := (F.boundary_closedBall_half_signedHeight_control ν tube spos p).1
  let h := F.signedNormalHeight ν tube
  let q (z : Ambient d) := infDist z rim ^ 2
  have pair (z) (hz : z ∈ B) : HasFDerivAt f (fderiv ℝ q z - a • fderiv ℝ h z) z := by
    have hx := cthickening_subset_thickening' spos (by linarith : s/2<s) rim (inRim hz)
    have hq := (NearestPoint.hasFDerivAt_infDist_sq hc s reach hx).differentiableAt.hasFDerivAt
    have hh := (F.hasFDerivAt_signedNormalHeight ν tube curv (inSphere hz)).differentiableAt.hasFDerivAt
    exact (hq.sub (hh.const_mul a)).add_const _
  refine ⟨fun z hz => (pair z hz).differentiableAt,?_⟩
  have Lq := NearestPoint.lipschitzOnWith_fderiv_infDist_sq hc s spos reach
  have Lh := F.lipschitzOnWith_fderiv_signedNormalHeight_boundary_ball ν tube curv spos p
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  rw [(pair z hz).fderiv,(pair w hw).fderiv,dist_eq_norm]
  have rearrange : (fderiv ℝ q z - a • fderiv ℝ h z) - (fderiv ℝ q w - a • fderiv ℝ h w) =
      (fderiv ℝ q z - fderiv ℝ q w) - a • (fderiv ℝ h z - fderiv ℝ h w) := by rw [smul_sub]; abel
  rw [rearrange]
  have qbd := Lq.dist_le_mul z (inRim hz) w (inRim hw)
  have hbd := Lh.dist_le_mul z hz w hw
  change dist (fderiv ℝ q z) (fderiv ℝ q w) ≤ 2 * dist z w at qbd
  change dist (fderiv ℝ h z) (fderiv ℝ h w) ≤ 2/s * dist z w at hbd
  rw [dist_eq_norm] at qbd hbd
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg ha.le]
  have scale : a*(2/s) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ spos]; linarith
  change _ ≤ 3 * dist z w
  nlinarith [mul_le_mul_of_nonneg_left hbd ha.le, mul_le_mul_of_nonneg_right scale (dist_nonneg (x:=z) (y:=w))]

/-- Normal lines from distinct points anywhere on the physical flank have no
collision at depth less than `a/32`. The corner where the flank meets the
top face is still unrounded. -/
theorem trench_flank_tube_injective {rim : Set (Ambient d)} (hc : IsCompact rim)
    (hne : rim.Nonempty) (hsub : rim ⊆ range F.boundaryMap) (reach : HasReach rim s)
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    {a : ℝ} (ha : 0 < a) (hs : a ≤ s/4) :
    let f := trenchFunction F ν tube rim a
    InjOn (fun v : Ambient d × ℝ => v.1 + v.2 • SmoothLevel.normal f v.1)
      (trenchFlank F ν tube rim a ×ˢ Ioo (-(a/32)) (a/32)) := by
  intro f
  have estimates {x} (hx : x ∈ trenchFlank F ν tube rim a) :
      infDist x rim < 3*a/4 ∧ a/3 ≤ ‖fderiv ℝ f x‖ := by
    obtain ⟨level,p,n,hn,top,rfl⟩ := hx
    have h := trench_wall_estimates F ν tube hc hne hsub reach curv ha hs p hn top level
    exact ⟨h.2.1,h.2.2.1⟩
  apply normalOffset_injOn_of_short_chord_bound (C:=9/a) _ (by positivity)
  · field_simp
    linarith
  · intro x hx
    exact SmoothLevel.norm_normal f (lt_of_lt_of_le (by positivity : 0<a/3) (estimates hx).2)
  intro x hx y hy short
  obtain ⟨z,hz,near⟩ := hc.exists_infDist_eq_dist hne x
  obtain ⟨p,rfl⟩ := hsub hz
  let B := closedBall (F.boundaryMap p) (s/2)
  have xm : x ∈ B := by change dist x _ ≤ s/2; linarith [(estimates hx).1]
  have ym : y ∈ B := by
    change dist y _ ≤ s/2
    linarith [dist_triangle y x (F.boundaryMap p),dist_comm x y,(estimates hx).1]
  obtain ⟨hd,L⟩ := trench_derivative_on_ball F ν tube hc reach curv ha hs p hz
  have seg : segment ℝ x y ⊆ B := (convex_closedBall (F.boundaryMap p) (s/2)).segment_subset xm ym
  let D := fderiv ℝ f
  have deriv (z) (hz : z ∈ segment ℝ x y) : HasFDerivWithinAt (fun u => f u - D x u)
      (D z - D x) (segment ℝ x y) z :=
    ((hd z (seg hz)).hasFDerivAt.sub (D x).hasFDerivAt).hasFDerivWithinAt
  have bound (z) (hz : z ∈ segment ℝ x y) : ‖D z - D x‖ ≤ 3 * ‖y-x‖ := by
    have bd := L.dist_le_mul z (seg hz) x xm
    rw [dist_eq_norm,dist_eq_norm] at bd
    exact bd.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) (by norm_num))
  have taylor := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le deriv bound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have lx : f x = a^2/16 := hx.1
  have ly : f y = a^2/16 := hy.1
  have algebra : f y - D x y - (f x - D x x) = -(D x (y-x)) := by rw [lx,ly,map_sub]; ring
  change ‖f y - D x y - (f x - D x x)‖ ≤ _ at taylor
  rw [algebra,norm_neg,Real.norm_eq_abs] at taylor
  rw [SmoothLevel.normal,real_inner_smul_left,abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    SmoothLevel.norm_scalarGradient,SmoothLevel.inner_scalarGradient]
  have inv := inv_anti₀ (by positivity : 0<a/3) (estimates hx).2
  calc
    _ ≤ (a/3)⁻¹ * (3 * ‖y-x‖ * ‖y-x‖) := mul_le_mul inv taylor (abs_nonneg _) (by positivity)
    _ = _ := by ring
end ExtendibilityPaper.SectionNine.StandardMerging
