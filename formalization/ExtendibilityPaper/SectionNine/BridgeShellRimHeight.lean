import ExtendibilityPaper.SectionNine.BridgeShellRimContact
import ExtendibilityPaper.SectionNine.BridgeRimImplicitHeight

/-! # The annulus–tube contact as an actual smooth thickness graph

At a point where the boundary of the whole bridge meets the inner sphere
of a material annulus, use the normal coordinates of the whole bridge.
The inner sphere is a smooth graph of nonpositive height with zero first
derivative at the contact. Points between this graph and the boundary
belong to the inner filling. A nearby material point on the graph belongs
to the closed annulus. -/
noncomputable section
open Set Metric Filter Function Topology
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace StandardMerging.MaterialCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)

/-- The height is measured along the actual normal lines of the bridge.
Positive depth points outward. The statement applies to any graph chart
of the bridge boundary at the contact. -/
theorem exists_inner_filling_height_at_rim {A : Set M} (hA : IsCompact A)
    (inj : InjOn p.f.map A) {F : Set (Ambient d)} (G : SmoothDiskEmbedding d)
    (shell : p.f.map '' A = F \ interior G.image) {n : N}
    (onA : b.inclusion n∈A) (inF : p.f.map (b.inclusion n)∈interior F)
    {s : ℝ} (tame : G.IsTameBoundary s) (q : RoundBall.Boundary d)
    (touch : p.f.map (b.inclusion n)=G.boundaryMap q)
    {r : ℝ} (hr : 0 < r) (g : p.f.LocalBoundaryGraph p.normal n r) :
    let v := p.f.projectedBoundary p.normal n n
    ∃ h : normalHyperplane (p.normal.map n) → ℝ, h v=0 ∧ ContDiffAt ℝ ∞ h v ∧
      HasFDerivAt (𝕜:=ℝ) h 0 v ∧ (∀ᶠ y in 𝓝 v, ContDiffAt ℝ ∞ h y) ∧ (∀ᶠ y in 𝓝 v, h y≤0) ∧
      (∀ᶠ z in 𝓝 (v,(0:ℝ)), (g.offsetMap z∈G.image ↔ h z.1≤z.2) ∧
        (g.offsetMap z∈interior G.image ↔ h z.1<z.2) ∧
        (g.offsetMap z∈frontier G.image ↔ h z.1=z.2)) := by
  dsimp only
  let v := p.f.projectedBoundary p.normal n n
  let z := (v,(0:ℝ))
  obtain ⟨hs,ν,curv,tube⟩ := tame
  let u := (G.outwardNormal ν hs tube).map q
  have normEq : p.normal.map n = -u :=
    outer_normal_at_shell_contact p hA inj shell onA inF (touch.symm ▸ disk_isOutwardNormal G ν hs tube curv q)
  let φ := G.outwardSignedDistance ν hs tube
  have base : g.offsetMap z=G.boundaryMap q := by
    rw [show g.offsetMap z=p.f.boundaryMap n from g.offsetMap_center]
    simpa [ImmersedRegion.boundaryMap,p.boundary_eq] using touch
  have zero : φ (g.offsetMap z)=0 := base ▸ outwardSignedDistance_boundary G ν hs tube q
  have hit : G.boundaryMap q∈thickening s (range G.boundaryMap) := boundary_mem_tube G hs q
  have graph : ContDiffAt ℝ ∞ g.offsetMap z :=
    (g.offsetMap_contDiffOn univ z ⟨mem_ball_self hr,mem_univ _⟩).contDiffAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_self hr,mem_univ _⟩)
  have smooth : ContDiffAt ℝ ∞ φ (g.offsetMap z) := by
    rw [base]
    exact G.contDiffAt_signedNormalHeight _ _ (G.outwardNormal_curvatureBound ν hs tube curv) hit
  have dφ : HasFDerivAt φ (innerSL ℝ u) (g.offsetMap z) :=
    base.symm ▸ hasFDerivAt_outwardSignedDistance_boundary G ν hs tube curv q
  have df := dφ.comp z (hasFDerivAt_rim_frame p hr g)
  have grad : (innerSL ℝ u).comp (normalFrame _ (p.normal.norm_one n)).toContinuousLinearMap =
      -(ContinuousLinearMap.snd ℝ (normalHyperplane (p.normal.map n)) ℝ) := by
    apply ContinuousLinearMap.ext
    intro w
    change ⟪u, normalFrame _ (p.normal.norm_one n) w⟫_ℝ = -w.2
    rw [show u= -(p.normal.map n) by rw [normEq,neg_neg],inner_neg_left,inner_normalFrame]
  rw [grad] at df
  obtain ⟨h,h0,hSmooth,dh,sign⟩ := exists_rim_sublevel_height (smooth.comp z graph) zero df
  have neighborhood := graph.continuousAt.eventually (base.symm ▸ isOpen_thickening.mem_nhds hit)
  have smoothOn : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (φ ∘ g.offsetMap) w := by
    filter_upwards [neighborhood, (continuous_fst.tendsto z).eventually (ball_mem_nhds v hr)] with w ht hw
    have sg := (g.offsetMap_contDiffOn univ w ⟨hw,mem_univ _⟩).contDiffAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hw,mem_univ _⟩)
    exact (G.contDiffAt_signedNormalHeight _ _ (G.outwardNormal_curvatureBound ν hs tube curv) ht).comp w sg
  have nearSmooth := eventually_smooth_rim_height smoothOn df h0 hSmooth.continuousAt (sign.mono fun _ h => h.2)
  have characterized : ∀ᶠ w in 𝓝 z, (g.offsetMap w∈G.image ↔ h w.1≤w.2) ∧
      (g.offsetMap w∈interior G.image ↔ h w.1<w.2) ∧
      (g.offsetMap w∈frontier G.image ↔ h w.1=w.2) := by
    filter_upwards [sign,neighborhood] with w hw ht
    have nonpos := (G.mem_image_iff_outwardSignedDistance_nonpos ν hs tube ht).trans hw.1
    have inside := G.mem_interior_iff_outwardSignedDistance_neg ν hs tube ht
    have strict : g.offsetMap w∈interior G.image ↔ h w.1<w.2 := by
      rw [inside]
      change φ (g.offsetMap w)<0 ↔ h w.1<w.2
      simpa only [lt_iff_le_and_ne, Function.comp_apply, ne_eq] using hw.1.and (not_congr hw.2)
    refine ⟨nonpos,strict,?_⟩
    rw [frontier,G.isClosed_image.closure_eq,Set.mem_sdiff,nonpos,strict]
    exact ⟨fun e => le_antisymm e.1 (le_of_not_gt e.2), fun e => ⟨e.le,not_lt_of_ge e.ge⟩⟩
  refine ⟨h,h0,hSmooth,dh,nearSmooth,?_,characterized⟩
  obtain ⟨U,op,inc,inG⟩ := exists_boundary_neighborhood_inside_filling p hA inj G.isClosed_image shell
    (isCompact_singleton (x:=n)) (by simpa using onA) (by simpa using inF)
  have foot : ContinuousAt g.map v :=
    (g.smooth.continuousOn v (mem_ball_self hr)).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have footU := foot.eventually (g.basepoint.symm ▸ op.mem_nhds (inc (mem_singleton n)))
  have lift : Tendsto (fun y : normalHyperplane (p.normal.map n) => (y,(0:ℝ))) (𝓝 v) (𝓝 z) :=
    (continuous_id.prodMk continuous_const).tendsto v
  filter_upwards [footU,lift.eventually characterized] with y hy hc
  apply hc.1.mp
  simpa [ImmersedRegion.LocalBoundaryGraph.offsetMap,ImmersedRegion.boundaryMap,p.boundary_eq]
    using inG hy

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.exists_inner_filling_height_at_rim
