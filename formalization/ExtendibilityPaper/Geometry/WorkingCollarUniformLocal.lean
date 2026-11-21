import ExtendibilityPaper.Geometry.WorkingCollarInwardSeam
import ExtendibilityPaper.Geometry.WorkingCollarUniformLocalTransfer

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth
open TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable (p : Point b R) (u : p.f.InnerNormalCollar p.normal R)

def signedSourceMap (q : Point b R) (z : N × ℝ) : Ambient d :=
  if z.2 ≤ 0 then q.f.map (p.f.boundary.inclusion z.1) - z.2 • q.normal.map z.1
  else q.f.map (u.chart (z.1, inwardHalf z.2))

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] in
theorem signedSourceMap_of_nonpos (q : Point b R) (z : N × ℝ) (hz : z.2 ≤ 0) :
    signedSourceMap p u q z = q.f.map (p.f.boundary.inclusion z.1) - z.2 • q.normal.map z.1 :=
  ite_eq_left hz

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] in
theorem signedSourceMap_of_nonneg (q : Point b R) (z : N × ℝ) (hz : 0 ≤ z.2) :
    signedSourceMap p u q z = q.f.map (u.chart (z.1, inwardHalf z.2)) := by
  by_cases ht : z.2 ≤ 0
  · have he : z.2 = 0 := le_antisymm ht hz
    simp only [signedSourceMap, he, zero_smul, sub_zero,
      inwardHalf_eq_zero (le_refl 0), u.boundary_eq, ite_self]
  · exact ite_eq_right ht

variable [CompactSpace M] [T2Space M]

theorem exists_uniform_signedSource_seam (n : N) :
    ∃ U, IsOpen U ∧ (n,0) ∈ U ∧ ∀ᶠ q in 𝓝 p, InjOn (signedSourceMap p u q) U := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  obtain ⟨g⟩ := p.curvature.exists_uniform_boundaryGraph p.positive n
  let S := Metric.ball (p.f.projectedBoundary p.normal n n) (R/8)
  have hr : 0 < R/8 := by have := p.positive; positivity
  let v : S := ⟨p.f.projectedBoundary p.normal n n, Metric.mem_ball_self hr⟩
  let j : S × ℝ → normalHyperplane (p.normal.map n) × ℝ := fun z => (z.1.val,z.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hji : Function.Injective j := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg (fun z : normalHyperplane (p.normal.map n) × ℝ => z.1) h))
      (congrArg (fun z : normalHyperplane (p.normal.map n) × ℝ => z.2) h)
  obtain ⟨δ,hδ,hi⟩ := exists_uniform_signedGraph_injOn p u g hr
  have hg : ∃ U, IsOpen U ∧ j (v,0) ∈ U ∧ ∀ᶠ q in 𝓝 p,
      InjOn (signedGraphMap p u g q) U :=
    ⟨(S ×ˢ Iio R) ∩ Metric.ball (p.f.projectedBoundary p.normal n n,0) δ,
      (Metric.isOpen_ball.prod isOpen_Iio).inter Metric.isOpen_ball,
      ⟨⟨v.property,p.positive⟩,Metric.mem_ball_self hδ⟩,hi⟩
  have hlocal := eventually_injOn_open_preimage hj hji (x := (v,0)) hg
  let e : S × ℝ → N × ℝ := fun z => (g.map z.1.val,z.2)
  have he : IsOpenEmbedding e := g.open_embedding.prodMap IsOpenEmbedding.id
  have hout := eventually_injOn_open_image (F := signedSourceMap p u) he (x := (v,0)) hlocal
  simpa only [e,v,g.basepoint] using hout

/-- Actual C¹ proximity gives one injective source neighborhood at every
strict signed depth. At zero, the proof uses a two-sided estimate and does
not assume the nearby completed map is smooth across the seam. -/
theorem exists_uniform_signedSource_injOn (n : N) (t : ℝ) (ht : |t| < R) :
    ∃ U, IsOpen U ∧ (n,t) ∈ U ∧ ∀ᶠ q in 𝓝 p, InjOn (signedSourceMap p u q) U := by
  rcases lt_trichotomy t 0 with hneg | heq | hpos
  · obtain ⟨U,hU,hx,hi⟩ := p.outerSource_eventually_injOn_open n t ht
    refine ⟨U ∩ (univ ×ˢ Iio 0), hU.inter (isOpen_univ.prod isOpen_Iio),
      ⟨hx,mem_univ _,hneg⟩,?_⟩
    filter_upwards [hi] with q hq
    intro x hx y hy he
    apply hq hx.1 hy.1
    simpa only [signedSourceMap_of_nonpos p u q x hx.2.2.le,
      signedSourceMap_of_nonpos p u q y hy.2.2.le] using he
  · subst t
    exact exists_uniform_signedSource_seam p u n
  · obtain ⟨U,hU,hx,hi⟩ := p.inwardSource_eventually_injOn_open u n t
      ⟨hpos,(le_abs_self t).trans_lt ht⟩
    refine ⟨U ∩ (univ ×ˢ Ioi 0), hU.inter (isOpen_univ.prod isOpen_Ioi),
      ⟨hx,mem_univ _,hpos⟩,?_⟩
    filter_upwards [hi] with q hq
    intro x hx y hy he
    apply hq hx.1 hy.1
    simpa only [signedSourceMap_of_nonneg p u q x hx.2.2.le,
      signedSourceMap_of_nonneg p u q y hy.2.2.le] using he

end ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth
