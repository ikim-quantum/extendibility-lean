import ExtendibilityPaper.Geometry.WorkingCollarUniformLocalOuter

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

section Transfer
variable {P X Y Z : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
variable {p : P}

theorem eventually_injOn_open_preimage {F : P → Y → Z} {e : X → Y}
    (he : Continuous e) (hei : Function.Injective e) {x : X}
    (h : ∃ U, IsOpen U ∧ e x ∈ U ∧ ∀ᶠ q in 𝓝 p, InjOn (F q) U) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ᶠ q in 𝓝 p, InjOn (F q ∘ e) U := by
  obtain ⟨U, ho, hx, hi⟩ := h
  refine ⟨e ⁻¹' U, ho.preimage he, hx, ?_⟩
  filter_upwards [hi] with q hq
  exact fun _ hy _ hz hh => hei (hq hy hz hh)

theorem eventually_injOn_open_image {F : P → Y → Z} {e : X → Y}
    (he : IsOpenEmbedding e) {x : X}
    (h : ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ᶠ q in 𝓝 p, InjOn (F q ∘ e) U) :
    ∃ U, IsOpen U ∧ e x ∈ U ∧ ∀ᶠ q in 𝓝 p, InjOn (F q) U := by
  obtain ⟨U, ho, hx, hi⟩ := h
  refine ⟨e '' U, he.isOpenMap U ho, ⟨x, hx, rfl⟩, ?_⟩
  filter_upwards [hi] with q hq
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hh
  exact congrArg e (hq hy hz hh)

end Transfer

namespace TameParameterSpace.Point
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable (p : Point b R) {n : N} {r : ℝ} (g : p.f.LocalBoundaryGraph p.normal n r)

theorem outerGraph_eventually_injOn_open
    {z : normalHyperplane (p.normal.map n) × ℝ}
    (hz : z.1 ∈ Metric.ball (p.f.projectedBoundary p.normal n n) r) (ht : |z.2| < R) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ᶠ q in 𝓝 p, InjOn (p.outerGraph g q) U := by
  let s := Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ (univ : Set ℝ)
  have hs : Convex ℝ s := (convex_ball _ _).prod convex_univ
  have hso : IsOpen s := Metric.isOpen_ball.prod isOpen_univ
  let e := ((p.outerGraphDerivative g (p,z)).toLinearMap.linearEquivOfInjective
    (p.outerGraphDerivative_injective g hz ht)
    (normalFrame (p.normal.map n) (p.normal.norm_one n)).toLinearEquiv.finrank_eq).toContinuousLinearEquiv
  have hde : p.outerGraphDerivative g (p,z) = e.toContinuousLinearMap := by apply ContinuousLinearMap.ext; intro v; rfl
  have heq : s ∩ {z : normalHyperplane (p.normal.map n) × ℝ | (0:ℝ) ≤ 0} = s := by simp
  have hd : ∀ᶠ qz in 𝓝[univ ×ˢ s] (p,z),
      HasFDerivWithinAt (p.outerGraph g qz.1) (p.outerGraphDerivative g qz) s qz.2 := by
    filter_upwards [self_mem_nhdsWithin] with qz hqz
    exact (p.hasFDerivAt_outerGraph g qz.1 hqz.2.1).hasFDerivWithinAt
  have hDc : ContinuousWithinAt (p.outerGraphDerivative g) (univ ×ˢ s) (p,z) :=
    (p.continuousAt_outerGraphDerivative g hz).continuousWithinAt
  obtain ⟨a, ha, hi⟩ := exists_uniform_injOn_of_two_sided_derivative
    (p.outerGraph g) (p.outerGraphDerivative g) (p.outerGraphDerivative g)
    (fun _ => 0) continuous_const hs (by simpa only [heq] using hs)
    (by simpa only [heq] using hs)
    (by simpa only [heq] using hDc)
    (by simpa only [heq] using hDc)
    (by simpa only [heq] using hd) (by simpa only [heq] using hd) e hde hde
  exact ⟨s ∩ Metric.ball z a, hso.inter Metric.isOpen_ball,
    ⟨⟨hz, mem_univ _⟩, Metric.mem_ball_self ha⟩, hi⟩

/-- Positive depths use the actual fixed inward collar and the immersion's
uniform local injectivity. -/
theorem inwardSource_eventually_injOn_open (u : p.f.InnerNormalCollar p.normal R)
    (n : N) (t : ℝ) (ht : t ∈ Ioo 0 R) :
    ∃ U, IsOpen U ∧ (n,t) ∈ U ∧ ∀ᶠ q in 𝓝 p,
      InjOn (fun z : N × ℝ => q.f.map (u.chart (z.1, WorkingCollar.inwardHalf z.2))) U := by
  let h : N × ℝ → M := fun z => u.chart (z.1, WorkingCollar.inwardHalf z.2)
  let s : Set (N × ℝ) := univ ×ˢ Ioo 0 R
  have hsource {z : N × ℝ} (hz : z ∈ s) :
      (z.1, WorkingCollar.inwardHalf z.2) ∈ u.chart.source := by
    rw [u.source_eq]
    change max 0 z.2 < R
    rw [max_eq_right hz.2.1.le]
    exact hz.2.2
  have hj : Continuous (fun z : N × ℝ => (z.1, WorkingCollar.inwardHalf z.2)) :=
    continuous_fst.prodMk (WorkingCollar.continuous_inwardHalf.comp continuous_snd)
  have hh : ContinuousAt h (n,t) :=
    (u.chart.continuousOn _ (hsource (z := (n,t)) ⟨mem_univ _,ht⟩)).continuousAt
      (u.chart.open_source.mem_nhds (hsource (z := (n,t)) ⟨mem_univ _,ht⟩)) |>.comp_of_eq hj.continuousAt rfl
  obtain ⟨U, hUo, hxU, hUi⟩ := p.exists_uniform_local_injective (h (n,t))
  have hs : IsOpen s := isOpen_univ.prod isOpen_Ioo
  have hnb : h ⁻¹' U ∩ s ∈ 𝓝 (n,t) :=
    inter_mem (hh.preimage_mem_nhds (hUo.mem_nhds hxU)) (hs.mem_nhds ⟨mem_univ _,ht⟩)
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hnb
  refine ⟨V,hVo,hxV,?_⟩
  filter_upwards [hUi] with q hq
  intro x hx y hy he
  have hhxy := hq (hVU hx).1 (hVU hy).1 he
  have hxy := u.chart.injOn (hsource (hVU hx).2) (hsource (hVU hy).2) hhxy
  apply Prod.ext
  · exact congrArg (fun z : N × EuclideanHalfSpace 1 => z.1) hxy
  have hdepth := congrArg (fun z : N × EuclideanHalfSpace 1 => z.2.val 0) hxy
  simpa only [WorkingCollar.inwardHalf_coord, max_eq_right (hVU hx).2.2.1.le,
    max_eq_right (hVU hy).2.2.1.le] using hdepth

variable [CompactSpace M] [T2Space M]

theorem outerSource_eventually_injOn_open (n : N) (t : ℝ) (ht : |t| < R) :
    ∃ U, IsOpen U ∧ (n,t) ∈ U ∧ ∀ᶠ q in 𝓝 p,
      InjOn (fun z : N × ℝ => q.f.map (p.f.boundary.inclusion z.1) -
        z.2 • q.normal.map z.1) U := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  obtain ⟨g⟩ := p.curvature.exists_uniform_boundaryGraph p.positive n
  let S := Metric.ball (p.f.projectedBoundary p.normal n n) (R/8)
  let v : S := ⟨p.f.projectedBoundary p.normal n n, Metric.mem_ball_self (by have := p.positive; positivity)⟩
  let j : S × ℝ → normalHyperplane (p.normal.map n) × ℝ := fun z => (z.1.val,z.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hji : Function.Injective j := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg (fun z : normalHyperplane (p.normal.map n) × ℝ => z.1) h))
      (congrArg (fun z : normalHyperplane (p.normal.map n) × ℝ => z.2) h)
  have hlocal := eventually_injOn_open_preimage hj hji (x := (v,t))
    (p.outerGraph_eventually_injOn_open g v.property ht)
  let e : S × ℝ → N × ℝ := fun z => (g.map z.1.val,z.2)
  have he : IsOpenEmbedding e := g.open_embedding.prodMap IsOpenEmbedding.id
  have hout := eventually_injOn_open_image
    (F := fun q : Point b R => fun z : N × ℝ => q.f.map (p.f.boundary.inclusion z.1) -
      z.2 • q.normal.map z.1) he (x := (v,t)) hlocal
  simpa only [e, v, g.basepoint] using hout

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry
