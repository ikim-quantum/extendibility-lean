import ExtendibilityPaper.SectionNine.ReverseArmClipNormal
import ExtendibilityPaper.SectionNine.ReverseArmHeightWallMetric

/-! A whole smoothing ball shares the signed ascent direction of its centre.
The foot on the physical patch is allowed to vary throughout the ball. -/

noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseArmClip
open _root_.ExtendibilityPaper.Geometry RoundBall ReverseArmHeightWall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))
local notation "pt" => WorkingCollar.normalTube F.toImmersedRegion ν

include tube in
/-- A single signed normal at the centre tests the squared distance to any
compact patch of the boundary throughout the smoothing ball. -/
theorem patch_derivative_on_smoothing_ball (p : Boundary d) {a n : ℝ}
    (ha : 0 < a) (hR : 8*a ≤ R) (low : 3*a/4 ≤ |n|) (high : |n| ≤ 2*a)
    {S : Set (Ambient d)} (hS : IsCompact S) (sub : S ⊆ range F.boundaryMap)
    (reach : HasReach S R) (c : ℝ) {y : Ambient d}
    (close : dist (pt (p,n)) y ≤ a/16) (near : infDist y S ≤ 31*a/16)
    (nonempty : S.Nonempty) :
    3*a/8 ≤ fderiv ℝ (patchWall S c) y (if 0 ≤ n then ν.map p else -ν.map p) := by
  have hy : y ∈ thickening R S :=
    (mem_thickening_iff_infDist_lt nonempty).mpr (by linarith)
  let q := NearestPoint.map hS R ⟨y,hy⟩
  let v := if 0 ≤ n then ν.map p else -ν.map p
  have hv : ‖v‖ = 1 := by dsimp [v]; split <;> simp [ν.norm_one]
  have hq : dist y q.val = infDist y S := NearestPoint.map_dist hS R ⟨y,hy⟩
  have hxy : dist (pt (p,n)) q.val ≤ 2*a := by
    calc
      _ ≤ dist (pt (p,n)) y + dist y q.val := dist_triangle _ _ _
      _ ≤ _ := by linarith
  have central := cap_clip_normal_component F ν tube p (sub q.property) ha hR low high hxy
  change a/4 ≤ ⟪pt (p,n)-q.val,v⟫_ℝ at central
  have diff := real_inner_le_norm (pt (p,n) - y) v
  rw [hv,mul_one,← dist_eq_norm] at diff
  have add : pt (p,n)-q.val = (pt (p,n)-y)+(y-q.val) := by abel
  rw [add,inner_add_left] at central
  rw [(patchWall_hasFDerivAt hS reach c hy).fderiv]
  change 3*a/8 ≤ 2 * ⟪y-q.val,v⟫_ℝ
  linarith

end ExtendibilityPaper.SectionNine.ReverseArmClip
#print axioms ExtendibilityPaper.SectionNine.ReverseArmClip.patch_derivative_on_smoothing_ball
