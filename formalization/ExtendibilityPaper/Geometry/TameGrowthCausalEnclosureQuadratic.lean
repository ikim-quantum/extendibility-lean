import ExtendibilityPaper.Geometry.TameGrowthUniformGraph
import ExtendibilityPaper.Geometry.TameGrowthGraphNormal

/-! Curvature gives quadratic height error, rather than a fixed slope bound,
on actual local boundary graphs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff NNReal
namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}
variable (g : f.LocalBoundaryGraph normal y (R/8))

theorem normal_variation_le (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (_hs : 0 ≤ s) (hsR : s < R/8)
    {v : normalHyperplane (normal.map y)}
    (hv : dist v (f.projectedBoundary normal y y) ≤ s) :
    ‖normal.map (g.map v) - normal.map y‖ ≤ 2*s/R := by
  have hL := hc.normalGraph_lipschitzOnWith hR y (convex_ball _ _)
    Metric.isOpen_ball.uniqueDiffOn g.smooth g.projection
    (fun w hw => (g.normal_variation w hw).trans (by norm_num))
  have h := hL.dist_le_mul v (hv.trans_lt hsR) _ (Metric.mem_ball_self (by positivity : 0<R/8))
  simp only [Function.comp_apply,g.basepoint,dist_eq_norm] at h
  calc
    _ ≤ (2/R)*‖v-f.projectedBoundary normal y y‖ := h
    _ ≤ (2/R)*s := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hv) (by positivity)
    _ = _ := by ring

theorem graphHeight_quadratic_le (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (hs : 0 ≤ s) (hsR : s < R/8)
    {v : normalHyperplane (normal.map y)}
    (hv : dist v (f.projectedBoundary normal y y) ≤ s) :
    |f.graphHeight normal y g.map v| ≤ 4*s^2/R := by
  let S := Metric.ball (f.projectedBoundary normal y y) (R/8)
  let K := Metric.closedBall (f.projectedBoundary normal y y) s
  let D := f.ambientGraphDerivative normal y g.map S
  have hKS : K ⊆ S := fun w hw => hw.trans_lt hsR
  have hD (w) (hw : w ∈ K) : ‖(innerSL ℝ (normal.map y)).comp (D w)‖ ≤ 4*s/R := by
    have hn := g.normal_variation_le hc hR hs hsR hw
    have hA : ‖D w‖ ≤ 2 := f.ambientGraphDerivative_norm_le_two normal y
      Metric.isOpen_ball.uniqueDiffOn g.smooth g.projection (hKS hw)
      ((g.normal_variation w (hKS hw)).trans (by norm_num))
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    have hi := abs_inner_le_normal_variation
      (f.ambientGraphDerivative_orthogonal normal y g.map S w z) hn
    have ha := (D w).le_of_opNorm_le hA z
    change |inner ℝ (normal.map y) (D w z)| ≤ (4*s/R)*‖z‖
    calc
      _ ≤ (2*s/R)*‖D w z‖ := hi
      _ ≤ (2*s/R)*(2*‖z‖) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by ring
  have hL : LipschitzOnWith ⟨4*s/R,by positivity⟩
      (fun w => inner ℝ (normal.map y) (f.boundaryMap (g.map w))) K := by
    apply Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun w => (innerSL ℝ (normal.map y)).comp (D w)) _ _ (convex_closedBall _ _)
    · intro w hw
      exact (innerSL ℝ (normal.map y)).hasFDerivAt.comp_hasFDerivWithinAt w
        ((f.ambientGraph_hasFDerivWithinAt normal y g.smooth (hKS hw)).mono hKS)
    · intro w hw
      exact hD w hw
  have hh := hL.dist_le_mul v hv _ (Metric.mem_closedBall_self hs)
  rw [g.basepoint] at hh
  change |inner ℝ (normal.map y) (f.boundaryMap (g.map v)) -
    inner ℝ (normal.map y) (f.boundaryMap y)| ≤ (4*s/R)*dist v _ at hh
  calc
    _ ≤ (4*s/R)*dist v (f.projectedBoundary normal y y) := by
      simpa only [ImmersedRegion.graphHeight,inner_sub_right] using hh
    _ ≤ (4*s/R)*s := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

/-- The actual signed normal offset differs from its flat normal height
by the quadratic graph error plus the curvature-controlled normal rotation. -/
theorem normalOffset_height_error_le (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (hs : 0 ≤ s) (hsR : s < R/8)
    {v : normalHyperplane (normal.map y)}
    (hv : dist v (f.projectedBoundary normal y y) ≤ s) (t : ℝ) :
    |inner ℝ (normal.map y)
      (f.boundaryMap (g.map v) + t • normal.map (g.map v) - f.boundaryMap y) - t|
      ≤ (4*s^2+2 * |t| * s)/R := by
  have he : inner ℝ (normal.map y)
      (f.boundaryMap (g.map v) + t • normal.map (g.map v) - f.boundaryMap y) - t =
      f.graphHeight normal y g.map v +
        t * inner ℝ (normal.map y) (normal.map (g.map v) - normal.map y) := by
    simp only [ImmersedRegion.graphHeight,inner_sub_right,inner_add_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,normal.norm_one]
    ring
  have hi : |inner ℝ (normal.map y) (normal.map (g.map v) - normal.map y)| ≤ 2*s/R := by
    have h := abs_real_inner_le_norm (normal.map y) (normal.map (g.map v) - normal.map y)
    rw [normal.norm_one,one_mul] at h
    exact h.trans (g.normal_variation_le hc hR hs hsR hv)
  rw [he]
  calc
    _ ≤ |f.graphHeight normal y g.map v| +
        |t * inner ℝ (normal.map y) (normal.map (g.map v) - normal.map y)| := abs_add_le _ _
    _ ≤ 4*s^2/R + |t| * (2*s/R) := by
      rw [abs_mul]
      exact add_le_add (g.graphHeight_quadratic_le hc hR hs hsR hv)
        (mul_le_mul_of_nonneg_left hi (abs_nonneg t))
    _ = _ := by ring

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.normal_variation_le,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.graphHeight_quadratic_le,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.normalOffset_height_error_le] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
