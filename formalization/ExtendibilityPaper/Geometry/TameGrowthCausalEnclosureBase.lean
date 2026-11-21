import ExtendibilityPaper.Geometry.TameGrowthCausalEnclosureRound
import ExtendibilityPaper.Geometry.TameGrowthCausalEnclosureQuadratic
import ExtendibilityPaper.Geometry.TameGrowthGraphContainment

/-! Actual normal graph slabs lie in the round causal enclosure. The
estimate controls the full vector error, including normal rotation. -/
noncomputable section
open Set Metric
open scoped Manifold ContDiff RealInnerProductSpace
namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph
open TameGrowth
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}
variable (g : f.LocalBoundaryGraph normal y (R/8))

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- The actual offset differs from its tangent-plane position by a
quadratic height term and the rotation of the unit normal. -/
theorem offsetMap_sub_flat_eq {v : normalHyperplane (normal.map y)}
    (hv : v ∈ ball (f.projectedBoundary normal y y) (R/8)) (hR : 0 < R) (t : ℝ) :
    g.offsetMap (v,t) -
      (f.boundaryMap y + ((v-f.projectedBoundary normal y y :
        normalHyperplane (normal.map y)) : Ambient d) + t • normal.map y) =
      f.graphHeight normal y g.map v • normal.map y +
        t • (normal.map (g.map v)-normal.map y) := by
  have h := g.displacement_sub hv (mem_ball_self (by positivity : 0 < R/8))
  have hzero : f.graphHeight normal y g.map (f.projectedBoundary normal y y) = 0 := by
    simp only [graphHeight,g.basepoint,sub_self,inner_zero_right]
  rw [g.basepoint,hzero,sub_zero] at h
  calc
    _ = ((f.boundaryMap (g.map v)-(v : Ambient d)) -
        (f.boundaryMap y-(f.projectedBoundary normal y y : Ambient d))) +
        t • (normal.map (g.map v)-normal.map y) := by
      simp only [offsetMap,Submodule.coe_sub]
      module
    _ = _ := by rw [h]

theorem offsetMap_flat_error_le (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (hs : 0 ≤ s) (hsR : s < R/8)
    {v : normalHyperplane (normal.map y)}
    (hv : dist v (f.projectedBoundary normal y y) ≤ s) (t : ℝ) :
    ‖g.offsetMap (v,t) -
      (f.boundaryMap y + ((v-f.projectedBoundary normal y y :
        normalHyperplane (normal.map y)) : Ambient d) + t • normal.map y)‖ ≤
        (4*s^2+2*|t| * s)/R := by
  rw [g.offsetMap_sub_flat_eq (hv.trans_lt hsR) hR t]
  calc
    _ ≤ ‖f.graphHeight normal y g.map v • normal.map y‖ +
        ‖t • (normal.map (g.map v)-normal.map y)‖ := norm_add_le _ _
    _ = |f.graphHeight normal y g.map v| +
        |t| * ‖normal.map (g.map v)-normal.map y‖ := by
      simp only [norm_smul,Real.norm_eq_abs,normal.norm_one,mul_one]
    _ ≤ 4*s^2/R + |t| * (2*s/R) := add_le_add
      (g.graphHeight_quadratic_le hc hR hs hsR hv)
      (mul_le_mul_of_nonneg_left (g.normal_variation_le hc hR hs hsR hv) (abs_nonneg t))
    _ = _ := by ring

/-- A source slab below height `-2r` lies in the actual physical round
enclosure. All approximation error is derived from curvature. -/
theorem offsetMap_mem_causalRoundBall (hc : f.CurvatureBound normal R)
    {D H r : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R)
    {v : normalHyperplane (normal.map y)} {t : ℝ}
    (hv : dist v (f.projectedBoundary normal y y) ≤ D*r)
    (htlo : -H*r ≤ t) (hthi : t ≤ -2*r) :
    g.offsetMap (v,t) ∈ ball
      (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
      (causalRoundFactor D H*r) := by
  have hR := causalRound_scale_pos hr hscale
  let v' : normalHyperplane (normal.map y) := v-f.projectedBoundary normal y y
  let error := g.offsetMap (v,t) - (f.boundaryMap y + (v' : Ambient d) + t • normal.map y)
  have ht : |t| ≤ H*r := by rw [abs_of_nonpos (by linarith)]; linarith
  have he : ‖error‖ ≤ r/2 := by
    have h := g.offsetMap_flat_error_le hc hR (mul_nonneg hD hr.le)
      (causalRound_scale_graph hr hscale) hv t
    apply h.trans
    calc
      (4*(D*r)^2+2*|t| * (D*r))/R ≤ (4*(D*r)^2+2*(H*r)*(D*r))/R := by
        apply div_le_div_of_nonneg_right _ hR.le
        nlinarith [mul_le_mul_of_nonneg_right ht (mul_nonneg hD hr.le)]
      _ ≤ r/2 := causalRound_scale_flat_error hr hscale
  have horth : inner ℝ (v' : Ambient d) (normal.map y) = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v'.property
  have hv' : ‖(v' : Ambient d)‖ ≤ D*r := by
    simpa only [v',Submodule.norm_coe,← dist_eq_norm] using hv
  have h := causal_perturbed_slab_mem_round_ball (f.boundaryMap y) (normal.map y)
    (v' : Ambient d) error (normal.norm_one y) horth hD hr hv' htlo hthi he
  convert h using 1
  dsimp [error]
  abel

include g in
/-- The same enclosure, stated directly for source collar points. The
graph coordinate is obtained by intrinsic source containment. -/
theorem sourceOffsetMap_mem_causalRoundBall [T3Space N] (hc : f.CurvatureBound normal R)
    {D H r : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R)
    {p : N × ℝ}
    (hp : f.boundaryEDist y p.1 < ENNReal.ofReal (D*r))
    (htlo : -H*r ≤ p.2) (hthi : p.2 ≤ -2*r) :
    f.sourceOffsetMap normal p ∈ ball
      (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
      (causalRoundFactor D H*r) := by
  obtain ⟨v,hv,heq⟩ := g.mem_image_of_boundaryEDist_lt
    (mul_pos hD hr) (causalRound_scale_graph hr hscale) hp
  have h := g.offsetMap_mem_causalRoundBall hc hD.le hr hscale hv.le htlo hthi
  simpa only [offsetMap,heq,sourceOffsetMap] using h

theorem offsetMap_flat_error_le_half (hc : f.CurvatureBound normal R)
    {D H r : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R)
    {v : normalHyperplane (normal.map y)} {t : ℝ}
    (hv : dist v (f.projectedBoundary normal y y) ≤ D*r) (ht : |t| ≤ H*r) :
    ‖g.offsetMap (v,t) -
      (f.boundaryMap y + ((v-f.projectedBoundary normal y y :
        normalHyperplane (normal.map y)) : Ambient d) + t • normal.map y)‖ ≤ r/2 := by
  have hR := causalRound_scale_pos hr hscale
  apply (g.offsetMap_flat_error_le hc hR (mul_nonneg hD hr.le)
    (causalRound_scale_graph hr hscale) hv t).trans
  calc
    (4*(D*r)^2+2*|t| * (D*r))/R ≤ (4*(D*r)^2+2*(H*r)*(D*r))/R := by
      apply div_le_div_of_nonneg_right _ hR.le
      nlinarith [mul_le_mul_of_nonneg_right ht (mul_nonneg hD hr.le)]
    _ ≤ r/2 := causalRound_scale_flat_error hr hscale

/-- The complete source cone, including the positive-height gate strip,
fits in the larger ball around the same normal-axis center. -/
theorem offsetMap_mem_causalConeBall (hc : f.CurvatureBound normal R)
    {D H r : ℝ} (hD : 0 ≤ D) (hH : 7/2 ≤ H) (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R)
    {v : normalHyperplane (normal.map y)} {t : ℝ}
    (hv : dist v (f.projectedBoundary normal y y) ≤ D*r)
    (htlo : -H*r ≤ t) (hthi : t ≤ (7/2)*r) :
    g.offsetMap (v,t) ∈ ball
      (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
      ((causalRoundFactor D H+6)*r) := by
  let v' : normalHyperplane (normal.map y) := v-f.projectedBoundary normal y y
  let error := g.offsetMap (v,t) - (f.boundaryMap y + (v' : Ambient d) + t • normal.map y)
  have ht : |t| ≤ H*r := abs_le.mpr ⟨by linarith,
    hthi.trans (mul_le_mul_of_nonneg_right hH hr.le)⟩
  have he : ‖error‖ ≤ r/2 := g.offsetMap_flat_error_le_half hc hD hr hscale hv ht
  have horth : inner ℝ (v' : Ambient d) (normal.map y) = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v'.property
  have hv' : ‖(v' : Ambient d)‖ ≤ D*r := by
    simpa only [v',Submodule.norm_coe,← dist_eq_norm] using hv
  have h := causal_perturbed_cone_mem_round_ball (f.boundaryMap y) (normal.map y)
    (v' : Ambient d) error (normal.norm_one y) horth hD hr hv' htlo hthi he
  convert h using 1
  dsimp [error]
  abel

include g in
theorem sourceOffsetMap_mem_causalConeBall [T3Space N] (hc : f.CurvatureBound normal R)
    {D H r : ℝ} (hD : 0 < D) (hH : 7/2 ≤ H) (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor D H*r ≤ R)
    {p : N × ℝ}
    (hp : f.boundaryEDist y p.1 < ENNReal.ofReal (D*r))
    (htlo : -H*r ≤ p.2) (hthi : p.2 ≤ (7/2)*r) :
    f.sourceOffsetMap normal p ∈ ball
      (causalRoundCenter (f.boundaryMap y) (normal.map y) D H r)
      ((causalRoundFactor D H+6)*r) := by
  obtain ⟨v,hv,heq⟩ := g.mem_image_of_boundaryEDist_lt
    (mul_pos hD hr) (causalRound_scale_graph hr hscale) hp
  have h := g.offsetMap_mem_causalConeBall hc hD.le hH hr hscale hv.le htlo hthi
  simpa only [offsetMap,heq,sourceOffsetMap] using h

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameGrowth.causal_perturbed_slab_mem_round_ball,
      ``ExtendibilityPaper.Geometry.TameGrowth.enlarged_round_ball_height_lt,
      ``ExtendibilityPaper.Geometry.TameGrowth.round_ball_two_radius_enlargement,
      ``ExtendibilityPaper.Geometry.TameGrowth.causalRound_scale_box,
      ``ExtendibilityPaper.Geometry.TameGrowth.causalRound_scale_flat_error,
      ``ExtendibilityPaper.Geometry.TameGrowth.causalRound_scale_enlarged_height_error,
      ``ExtendibilityPaper.Geometry.TameGrowth.causalRound_scale_causal_box,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetMap_flat_error_le,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetMap_mem_causalRoundBall,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceOffsetMap_mem_causalRoundBall,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceOffsetMap_mem_causalConeBall] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
