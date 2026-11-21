import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoverSupport

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff NNReal
namespace ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth
open TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable {b : SmoothBoundary d M N} {R r : ℝ} {n : N}
variable (p : Point b R) (u : p.f.InnerNormalCollar p.normal R)
variable (g : p.f.LocalBoundaryGraph p.normal n r)

theorem signedGraph_uniform_remainder_nonneg
    {x : normalHyperplane (p.normal.map n) × ℝ}
    (hx : x ∈ Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Ico 0 R)
    (C : ℝ≥0) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p,
      LipschitzOnWith C (fun z => signedGraphMap p u g q z - p.outerGraphDerivative g (p,x) z)
        ((Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Iio R) ∩ Metric.ball x δ) := by
  let s := Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Iio R
  let Dp := fun qz : Point b R × (normalHyperplane (p.normal.map n) × ℝ) =>
    inwardDerivative qz.1.f u g qz.2
  have hsp : s ∩ {z | 0 ≤ z.2} =
      Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Ico 0 R := by
    ext z
    simp only [s,mem_inter_iff,mem_prod,mem_Iio,mem_ofPred_eq,mem_Ico]
    tauto
  have hsm : Convex ℝ (s ∩ {z | z.2 ≤ 0}) :=
    ((convex_ball _ _).prod (convex_Iio R)).inter
      ((convex_Iic (0 : ℝ)).linear_preimage (LinearMap.snd ℝ _ _))
  have hdp : ContinuousWithinAt Dp (univ ×ˢ (s ∩ {z | 0 ≤ z.2})) (p,x) := by
    rw [hsp]
    exact continuousWithinAt_inwardDerivative (fun q : Point b R => q.f)
      Point.continuous_differential_eval u g p hx
  apply exists_uniform_two_sided_remainder (signedGraphMap p u g)
    (p.outerGraphDerivative g) Dp Prod.snd continuous_snd
    ((convex_ball _ _).prod (convex_Iio R)) hsm
    (by rw [hsp]; exact (convex_ball _ _).prod (convex_Ico 0 R))
    (p.continuousAt_outerGraphDerivative g hx.1).continuousWithinAt hdp
    ?_ ?_ (p.outerGraphDerivative g (p,x)) rfl ?_ C hC
  · filter_upwards [self_mem_nhdsWithin] with qz hqz
    exact ((p.hasFDerivAt_outerGraph g qz.1 hqz.2.1.1).hasFDerivWithinAt).congr
      (fun y hy => signedGraphMap_of_nonpos p u g qz.1 y hy.2)
      (signedGraphMap_of_nonpos p u g qz.1 qz.2 hqz.2.2)
  · rw [hsp]
    filter_upwards [self_mem_nhdsWithin] with qz hqz
    exact signedGraphMap_hasFDerivWithinAt_inward p u g qz.1 hqz.2
  · exact inwardDerivative_eq_outerGraphDerivative p u g hx

theorem signedGraph_uniform_remainder_neg
    {x : normalHyperplane (p.normal.map n) × ℝ}
    (hx : x.1 ∈ Metric.ball (p.f.projectedBoundary p.normal n n) r)
    (C : ℝ≥0) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p,
      LipschitzOnWith C (fun z => signedGraphMap p u g q z - p.outerGraphDerivative g (p,x) z)
        ((Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Iio 0) ∩ Metric.ball x δ) := by
  let s := Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Iio (0 : ℝ)
  have hd : ∀ᶠ qz in 𝓝[univ ×ˢ s] (p,x),
      HasFDerivWithinAt (signedGraphMap p u g qz.1) (p.outerGraphDerivative g qz) s qz.2 := by
    filter_upwards [self_mem_nhdsWithin] with qz hqz
    exact (p.hasFDerivAt_outerGraph g qz.1 hqz.2.1).hasFDerivWithinAt.congr
      (fun y hy => signedGraphMap_of_nonpos p u g qz.1 y hy.2.le)
      (signedGraphMap_of_nonpos p u g qz.1 qz.2 hqz.2.2.le)
  exact exists_uniform_lipschitz_remainder (signedGraphMap p u g)
    (p.outerGraphDerivative g) ((convex_ball _ _).prod (convex_Iio 0))
    (p.continuousAt_outerGraphDerivative g hx).continuousWithinAt hd
    (p.outerGraphDerivative g (p,x)) rfl C hC

theorem continuous_signedSource_parameter (z : N × ℝ) :
    Continuous (fun q : Point b R => signedSourceMap p u q z) := by
  by_cases ht : z.2 ≤ 0
  · simp_rw [signedSourceMap_of_nonpos p u _ z ht]
    exact (Point.continuous_mapContinuous.eval_const _).sub
      ((Point.continuous_normalContinuous.eval_const _).const_smul z.2)
  · simp_rw [signedSourceMap_of_nonneg p u _ z (le_of_not_ge ht)]
    exact Point.continuous_mapContinuous.eval_const _

variable [CompactSpace M] [T2Space M]

/-- Every source neighborhood at strict signed depth covers a fixed physical
neighborhood for all nearby tame parameters. -/
theorem signedSource_uniform_surjOn (n : N) (t : ℝ) (ht : |t| < R) :
    ∀ U ∈ 𝓝 (n,t), ∃ W ∈ 𝓝 (signedSourceMap p u p (n,t)),
      ∀ᶠ q in 𝓝 p, SurjOn (signedSourceMap p u q) U W := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  obtain ⟨g⟩ := p.curvature.exists_uniform_boundaryGraph p.positive n
  have hr : 0 < R/8 := by have := p.positive; positivity
  let x : normalHyperplane (p.normal.map n) × ℝ := (p.f.projectedBoundary p.normal n n,t)
  let σ : normalHyperplane (p.normal.map n) × ℝ → N × ℝ := fun z => (g.map z.1,z.2)
  have hσx : σ x = (n,t) := by simp only [σ,x,g.basepoint]
  have hσ : ContinuousAt σ x :=
    (((g.smooth.continuousOn _ (Metric.mem_ball_self hr)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).comp_of_eq
        continuous_fst.continuousAt rfl).prodMk continuous_snd.continuousAt
  let e := ((p.outerGraphDerivative g (p,x)).toLinearMap.linearEquivOfInjective
    (p.outerGraphDerivative_injective g (Metric.mem_ball_self hr) ht)
    (normalFrame (p.normal.map n) (p.normal.norm_one n)).toLinearEquiv.finrank_eq).toContinuousLinearEquiv
  have he : p.outerGraphDerivative g (p,x) = e.toContinuousLinearMap := rfl
  have hG : ContinuousAt (fun q => signedSourceMap p u q (σ x)) p :=
    (continuous_signedSource_parameter p u (σ x)).continuousAt
  have hC : 0 < ‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2 :=
    half_pos (inv_pos.mpr e.nnnorm_symm_pos)
  have hi : ∀ U ∈ 𝓝 (σ x), ∃ W ∈ 𝓝 (signedSourceMap p u p (σ x)),
      ∀ᶠ q in 𝓝 p, SurjOn (signedSourceMap p u q) U W := by
    by_cases hneg : t < 0
    · apply uniform_local_surjOn_of_remainder (signedSourceMap p u) σ (x := x)
        (s := Metric.ball (p.f.projectedBoundary p.normal n n) (R/8) ×ˢ Iio (0:ℝ))
        ((Metric.isOpen_ball.prod isOpen_Iio).mem_nhds ⟨Metric.mem_ball_self hr,hneg⟩)
        hσ e hG
      simpa only [he, signedGraphMap, signedSourceMap, inwardGraph, σ] using! signedGraph_uniform_remainder_neg p u g
        (x := x) (Metric.mem_ball_self hr) _ hC
    · apply uniform_local_surjOn_of_remainder (signedSourceMap p u) σ (x := x)
        (s := Metric.ball (p.f.projectedBoundary p.normal n n) (R/8) ×ˢ Iio R)
        ((Metric.isOpen_ball.prod isOpen_Iio).mem_nhds
          ⟨Metric.mem_ball_self hr,(le_abs_self t).trans_lt ht⟩) hσ e hG
      simpa only [he, signedGraphMap, signedSourceMap, inwardGraph, σ] using! signedGraph_uniform_remainder_nonneg p u g
        (x := x) ⟨Metric.mem_ball_self hr,le_of_not_gt hneg,(le_abs_self t).trans_lt ht⟩ _ hC
  simpa only [hσx] using hi

end ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth
