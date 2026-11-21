import ExtendibilityPaper.Geometry.WorkingCollarUniformLocalDerivative

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable (p : Point b R) {n : N} {r : ℝ} (g : p.f.LocalBoundaryGraph p.normal n r)

abbrev outerGraph (q : Point b R) (z : normalHyperplane (p.normal.map n) × ℝ) : Ambient d :=
  q.f.map (p.f.boundary.inclusion (g.map z.1)) - z.2 • q.normal.map (g.map z.1)

def outerGraphA (q : Point b R) (v : normalHyperplane (p.normal.map n)) :
    normalHyperplane (p.normal.map n) →L[ℝ] Ambient d :=
  (q.differential (p.f.boundary.inclusion (g.map v))).comp
    (mfderivWithin 𝓘(ℝ, normalHyperplane (p.normal.map n)) (𝓡∂ d)
      (p.f.boundary.inclusion ∘ g.map) (Metric.ball (p.f.projectedBoundary p.normal n n) r) v)

def outerGraphB (q : Point b R) (v : normalHyperplane (p.normal.map n)) :
    normalHyperplane (p.normal.map n) →L[ℝ] Ambient d :=
  (q.normal.derivative (g.map v)).comp
    (mfderivWithin 𝓘(ℝ, normalHyperplane (p.normal.map n)) (𝓡 (d - 1))
      g.map (Metric.ball (p.f.projectedBoundary p.normal n n) r) v)

def outerGraphDerivative (qz : Point b R × (normalHyperplane (p.normal.map n) × ℝ)) :
    (normalHyperplane (p.normal.map n) × ℝ) →L[ℝ] Ambient d :=
  jointNormalDerivative (p.outerGraphA g qz.1 qz.2.1) (-p.outerGraphB g qz.1 qz.2.1)
    (-qz.1.normal.map (g.map qz.2.1)) qz.2.2

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] in
theorem hasFDerivAt_outerGraph (q : Point b R)
    {z : normalHyperplane (p.normal.map n) × ℝ}
    (hz : z.1 ∈ Metric.ball (p.f.projectedBoundary p.normal n n) r) :
    HasFDerivAt (p.outerGraph g q) (p.outerGraphDerivative g (q, z)) z := by
  have hh := p.f.boundary.inclusion.contMDiff.comp_contMDiffOn g.smooth
  have hA := ((q.f.map.contMDiff.mdifferentiableAt (x := p.f.boundary.inclusion (g.map z.1))
    (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z.1
    ((hh z.1 hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).hasFDerivWithinAt
  have hB := ((q.normal.map.contMDiff.mdifferentiableAt (x := g.map z.1)
    (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z.1
    ((g.smooth z.1 hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).hasFDerivWithinAt
  have h := hasFDerivAt_normalOffset
    (hA.hasFDerivAt (Metric.isOpen_ball.mem_nhds hz))
    (hB.hasFDerivAt (Metric.isOpen_ball.mem_nhds hz)).neg (p := z)
  simpa only [outerGraph, outerGraphDerivative, outerGraphA, outerGraphB,
    sub_eq_add_neg, smul_neg, Function.comp_def, Pi.neg_apply, differential] using! h

set_option maxHeartbeats 1000000 in
theorem continuousAt_outerGraphDerivative
    {z : normalHyperplane (p.normal.map n) × ℝ}
    (hz : z.1 ∈ Metric.ball (p.f.projectedBoundary p.normal n n) r) :
    ContinuousAt (p.outerGraphDerivative g) (p, z) := by
  let S := Metric.ball (p.f.projectedBoundary p.normal n n) r
  have hh := p.f.boundary.inclusion.contMDiff.comp_contMDiffOn g.smooth
  have hA := continuousWithinAt_composed_tangent (𝓡∂ d)
    (fun q : Point b R => q.differential)
    (continuous_differential_eval (b := b) (R := R))
    (p.f.boundary.inclusion ∘ g.map) hh Metric.isOpen_ball.uniqueDiffOn p hz
  have hB := continuousWithinAt_composed_tangent (𝓡 (d - 1))
    (fun q : Point b R => q.normal.derivative)
    (continuous_normalDifferential_eval (b := b) (R := R))
    g.map g.smooth Metric.isOpen_ball.uniqueDiffOn p hz
  have hAS : ContinuousAt (fun qv : Point b R × normalHyperplane (p.normal.map n) =>
      p.outerGraphA g qv.1 qv.2) (p, z.1) :=
    hA.continuousAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨mem_univ _, hz⟩)
  have hBS : ContinuousAt (fun qv : Point b R × normalHyperplane (p.normal.map n) =>
      p.outerGraphB g qv.1 qv.2) (p, z.1) :=
    hB.continuousAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨mem_univ _, hz⟩)
  have hproj : Continuous (fun qz : Point b R × (normalHyperplane (p.normal.map n) × ℝ) =>
      (qz.1, qz.2.1)) := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hAS' : ContinuousAt (fun qz : Point b R × (normalHyperplane (p.normal.map n) × ℝ) =>
      p.outerGraphA g qz.1 qz.2.1) (p,z) := hAS.comp_of_eq hproj.continuousAt rfl
  have hBS' : ContinuousAt (fun qz : Point b R × (normalHyperplane (p.normal.map n) × ℝ) =>
      p.outerGraphB g qz.1 qz.2.1) (p,z) := hBS.comp_of_eq hproj.continuousAt rfl
  have hn : ContinuousAt (fun qz : Point b R × (normalHyperplane (p.normal.map n) × ℝ) =>
      qz.1.normal.map (g.map qz.2.1)) (p, z) := by
    let : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (𝓡 (d - 1))
    have he : Continuous (fun qn : Point b R × N => qn.1.normalContinuous qn.2) :=
      (continuous_normalContinuous.comp continuous_fst).eval continuous_snd
    have hg : ContinuousAt (fun qz : Point b R × (normalHyperplane (p.normal.map n) × ℝ) =>
        g.map qz.2.1) (p,z) :=
      ((g.smooth.continuousOn z.1 hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)).comp_of_eq
        (continuous_fst.comp continuous_snd).continuousAt rfl
    exact he.continuousAt.comp (continuous_fst.continuousAt.prodMk hg)
  apply continuousAt_clm_apply.mpr
  intro v
  change ContinuousAt (fun qz : Point b R × (normalHyperplane (p.normal.map n) × ℝ) => p.outerGraphA g qz.1 qz.2.1 v.1 +
    qz.2.2 • (-p.outerGraphB g qz.1 qz.2.1) v.1 + v.2 • (-qz.1.normal.map (g.map qz.2.1))) (p, z)
  simpa only [Pi.smul_apply] using! ((hAS'.clm_apply continuousAt_const).add
    ((continuous_snd.comp continuous_snd).continuousAt.smul
      (hBS'.neg.clm_apply continuousAt_const))).add
    (hn.neg.const_smul v.2)

theorem outerGraphDerivative_base
    {z : normalHyperplane (p.normal.map n) × ℝ}
    (hz : z.1 ∈ Metric.ball (p.f.projectedBoundary p.normal n n) r) :
    p.outerGraphDerivative g (p, z) =
      jointNormalDerivative
        (p.f.ambientGraphDerivative p.normal n g.map (Metric.ball (p.f.projectedBoundary p.normal n n) r) z.1)
        (-p.f.normalGraphDerivative p.normal n g.map (Metric.ball (p.f.projectedBoundary p.normal n n) r) z.1)
        (-p.normal.map (g.map z.1)) z.2 := by
  have hA := (p.f.ambientGraph_hasFDerivWithinAt p.normal n g.smooth hz).hasFDerivAt
    (Metric.isOpen_ball.mem_nhds hz)
  have hB := (p.f.normalGraph_hasFDerivWithinAt p.normal n g.smooth hz).hasFDerivAt
    (Metric.isOpen_ball.mem_nhds hz)
  apply (p.hasFDerivAt_outerGraph g p hz).unique
  simpa only [outerGraph, ImmersedRegion.boundaryMap, ContMDiffMap.comp_apply,
    Function.comp_def, sub_eq_add_neg, Pi.neg_apply, smul_neg] using!
    (hasFDerivAt_normalOffset hA hB.neg (p := z))

theorem outerGraphDerivative_injective
    {z : normalHyperplane (p.normal.map n) × ℝ}
    (hz : z.1 ∈ Metric.ball (p.f.projectedBoundary p.normal n n) r) (ht : |z.2| < R) :
    Function.Injective (p.outerGraphDerivative g (p, z)) := by
  rw [p.outerGraphDerivative_base g hz]
  let S := Metric.ball (p.f.projectedBoundary p.normal n n) r
  let A := p.f.ambientGraphDerivative p.normal n g.map S z.1
  let B := p.f.normalGraphDerivative p.normal n g.map S z.1
  have hB := (p.f.normalGraph_hasFDerivWithinAt p.normal n g.smooth hz).hasFDerivAt
    (Metric.isOpen_ball.mem_nhds hz)
  have hproj := p.f.ambientGraphDerivative_projection_eq_id p.normal n
    Metric.isOpen_ball.uniqueDiffOn g.smooth g.projection hz
  have hAi : Function.Injective A := by
    intro v w hvw
    have hh := congrArg (projectionToHyperplane (p.normal.map n) (p.normal.norm_one n)) hvw
    change ((projectionToHyperplane (p.normal.map n) (p.normal.norm_one n)).comp A) v =
      ((projectionToHyperplane (p.normal.map n) (p.normal.norm_one n)).comp A) w at hh
    rw [hproj] at hh
    exact hh
  have hAtan : ∀ v, inner ℝ (p.normal.map (g.map z.1)) (A v) = 0 :=
    p.f.ambientGraphDerivative_orthogonal p.normal n g.map S z.1
  have hBtan : ∀ v, inner ℝ (p.normal.map (g.map z.1)) (B v) = 0 :=
    unit_derivative_orthogonal hB (fun v => p.normal.norm_one (g.map v))
  exact joint_normalOffset_injective A (-B) (-p.normal.map (g.map z.1)) hAi
    (by simpa only [norm_neg] using p.normal.norm_one _)
    (by intro v; simp only [inner_neg_left, hAtan, neg_zero])
    (by intro v; simp only [neg_apply, inner_neg_neg, hBtan]) ht
    (fun v => by simpa only [neg_apply, norm_neg] using! p.curvature (g.map z.1) _)

end ExtendibilityPaper.Geometry.TameParameterSpace.Point
