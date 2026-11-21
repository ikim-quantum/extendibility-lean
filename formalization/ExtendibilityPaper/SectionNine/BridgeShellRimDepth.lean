import ExtendibilityPaper.SectionNine.BridgeShellRimHeight

/-! # One material normal height for the whole annulus rim

Take the negative distance from depth zero to the first contact with the
inner sphere on the physical normal line. Near a material rim point the
closest contact is unique and on the inward side, so this single function
agrees locally with the smooth heights from the graph charts. -/
noncomputable section
open Set Metric Filter Function Topology
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)

/-- Physical point on the normal line of the specified material sheet. -/
def rimOffset (n : N) (t : ℝ) := p.f.boundaryMap n+t • p.normal.map n

/-- Signed inward distance to the closest intersection of the normal line
with the inner sphere. Only its germ near the rim is used. -/
def rimHeight (G : SmoothDiskEmbedding d) (n : N) : ℝ :=
  -infDist 0 {t : ℝ | rimOffset p n t ∈ frontier G.image}

private theorem first_height {C : Set ℝ} {a h : ℝ} (ha : |h|<a) (hh : h≤0)
    (root : ∀ t, |t|<a → (t∈C ↔ h=t)) : -infDist 0 C=h := by
  have mem := (root h ha).mpr rfl
  have low : |h| ≤ infDist 0 C := (le_infDist ⟨h,mem⟩).mpr (by
    intro t ht
    rw [Real.dist_eq,zero_sub,abs_neg]
    by_cases near : |t|<a
    · rw [(root t near).mp ht]
    · linarith)
  have high : infDist 0 C≤|h| := by simpa [Real.dist_eq] using infDist_le_dist_of_mem (x:=0) mem
  rw [le_antisymm high low,abs_of_nonpos hh,neg_neg]

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]

/-- On the actual material boundary the first intersection is smooth at
the contact, and on a full signed-depth neighborhood it classifies both
sides of the inner sphere. -/
theorem rimHeight_germ {A : Set M} (hA : IsCompact A) (inj : InjOn p.f.map A)
    {F : Set (Ambient d)} (G : SmoothDiskEmbedding d)
    (shell : p.f.map '' A = F \ interior G.image) {n : N}
    (onA : b.inclusion n∈A) (inF : p.f.map (b.inclusion n)∈interior F)
    {s : ℝ} (tame : G.IsTameBoundary s) (touch : p.f.map (b.inclusion n)∈frontier G.image) :
    rimHeight p G n=0 ∧ (∀ᶠ y in 𝓝 n, ContMDiffAt (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p G) y) ∧
      ∀ᶠ z in 𝓝 (n,(0:ℝ)), (rimOffset p z.1 z.2∈G.image ↔ rimHeight p G z.1≤z.2) ∧
        (rimOffset p z.1 z.2∈interior G.image ↔ rimHeight p G z.1<z.2) ∧
        (rimOffset p z.1 z.2∈frontier G.image ↔ rimHeight p G z.1=z.2) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  obtain ⟨q,hq⟩ := G.boundaryMap_range_eq_frontier.symm ▸ touch
  obtain ⟨g⟩ := p.curvature.exists_uniform_boundaryGraph p.positive n
  have hr : 0 < R/8 := by linarith [p.positive]
  let π := p.f.projectedBoundary p.normal n
  let v := π n
  have πs := p.f.projectedBoundary_contMDiff p.normal n
  have πc : Continuous π := πs.continuous
  obtain ⟨h,h0,hs,-,smoothNear,nonpos,desc⟩ := exists_inner_filling_height_at_rim p hA inj G shell onA inF
    tame q hq.symm hr g
  have recover : ∀ᶠ y in 𝓝 n, g.map (π y)=y := by
    let T := ball v (R/8)
    have hn : n∈range (T.domRestrict g.map) := ⟨⟨v,mem_ball_self hr⟩,g.basepoint⟩
    filter_upwards [g.open_embedding.isOpen_range.mem_nhds hn] with y hy
    obtain ⟨w,rfl⟩ := hy
    exact congrArg g.map (g.projection w.val w.property)
  let H := h ∘ π
  have smooth : ContMDiffAt (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ H n := hs.contMDiffAt.comp n (πs n)
  have hzero : H n=0 := h0
  have germ := ((πc.prodMap continuous_id).tendsto (n,(0:ℝ))).eventually desc
  have material : ∀ᶠ z in 𝓝 (n,(0:ℝ)), (rimOffset p z.1 z.2∈G.image ↔ H z.1≤z.2) ∧
      (rimOffset p z.1 z.2∈interior G.image ↔ H z.1<z.2) ∧
      (rimOffset p z.1 z.2∈frontier G.image ↔ H z.1=z.2) := by
    filter_upwards [germ,(continuous_fst.tendsto (n,(0:ℝ))).eventually recover] with z hz eq
    change (g.offsetMap (π z.1,z.2) ∈ G.image ↔ H z.1 ≤ z.2) ∧
      (g.offsetMap (π z.1,z.2) ∈ interior G.image ↔ H z.1 < z.2) ∧
      (g.offsetMap (π z.1,z.2) ∈ frontier G.image ↔ H z.1 = z.2) at hz
    simpa only [ImmersedRegion.LocalBoundaryGraph.offsetMap,eq,rimOffset] using hz
  obtain ⟨U,hU,J,hJ,box⟩ := mem_nhds_prod_iff.mp material
  obtain ⟨a,ha,band⟩ := Metric.mem_nhds_iff.mp hJ
  have Hsmall : ∀ᶠ y in 𝓝 n, |H y|<a := smooth.continuousAt.abs.eventually
    (Iio_mem_nhds (by simpa [hzero] using ha : |H n|<a))
  have Hnonpos : ∀ᶠ y in 𝓝 n, H y≤0 := (πc.tendsto n).eventually nonpos
  have eq : rimHeight p G =ᶠ[𝓝 n] H := by
    filter_upwards [hU,Hsmall,Hnonpos] with y hy hb hsign
    apply first_height hb hsign
    intro t ht
    apply (box (Set.mk_mem_prod hy (band (show t∈ball (0:ℝ) a by simpa [Real.dist_eq] using ht)))).2.2
  have nearSmooth : ∀ᶠ y in 𝓝 n, ContMDiffAt (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p G) y := by
    filter_upwards [(πc.tendsto n).eventually smoothNear,eq.eventually_nhds] with y sy same
    exact (sy.contMDiffAt.comp y (πs y)).congr_of_eventuallyEq same
  refine ⟨eq.self_of_nhds.trans hzero,nearSmooth,?_⟩
  filter_upwards [material,(continuous_fst.tendsto (n,(0:ℝ))).eventually eq] with z hz he
  simpa only [he] using hz

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.rimHeight_germ
