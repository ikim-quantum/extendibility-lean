import ExtendibilityPaper.SectionNine.BridgeFrameStandard

/-! The zero-gap case permits both endpoints to have overlapping filled
balls. Follow their given material standard deformations to separated
constructed representatives and reverse the second deformation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  {f : ImmersedRegion d M N} {f' : ImmersedRegion d M' N'} {profile : MaterialTubeProfile}

private def TrackedMaterialPath.weaken {U W : Set M} {F D : Set (Ambient d)} {δ η : ℝ}
    (L : TrackedMaterialPath f U W F D δ) (le : η≤δ) : TrackedMaterialPath f U W F D η :=
  { L with gap := fun t ht x hx y hy => le.trans (L.gap t ht x hx y hy) }

private def MatchedPathPair.weaken {U W : Set M} {U' W' : Set M'} {F D F' D' : Set (Ambient d)} {δ η : ℝ}
    (L : MatchedPathPair f f' U W U' W' F D F' D' δ) (le : η≤δ) :
    MatchedPathPair f f' U W U' W' F D F' D' η :=
  { L with left := L.left.weaken le, right := L.right.weaken le }

theorem smooth_disk_gap (F D : SmoothDiskEmbedding d) (dis : Disjoint F.image D.image) :
    ∃ η>0, ∀ x∈F.image, ∀ y∈D.image, η≤dist x y := by
  let q (u : RoundBall.Source d × RoundBall.Source d) := dist (F.map u.1) (D.map u.2)
  have hq : Continuous q := (F.map.contMDiff.continuous.comp continuous_fst).dist (D.map.contMDiff.continuous.comp continuous_snd)
  obtain ⟨u,_,h⟩ := (isCompact_univ : IsCompact (univ : Set (RoundBall.Source d × RoundBall.Source d))).exists_isMinOn
    univ_nonempty hq.continuousOn
  refine ⟨q u,dist_pos.mpr (fun eq => disjoint_left.mp dis (mem_range_self u.1) (eq ▸ mem_range_self u.2)),?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact (isMinOn_iff.mp h) (x,y) (mem_univ _)

structure ConstructedPresentation (a b : MarkedAnnularEnd f) (profile : MaterialTubeProfile)
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] where
  path : TrackedMaterialPath f a.source b.source a.outer.image b.outer.image 0
  near : MarkedAnnularEnd (path.region 1)
  far : MarkedAnnularEnd (path.region 1)
  near_source : near.source=a.source
  far_source : far.source=b.source
  near_fill : path.first 1 '' a.outer.image=near.outer.image
  far_fill : path.last 1 '' b.outer.image=far.outer.image
  disjoint : Disjoint near.outer.image far.outer.image
  chart : MaterialBridgeChart near far profile V

variable [CompactSpace M] [CompactSpace M'] [T2Space M] [T2Space M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']

theorem compare_standard_presentations (hd : 2≤d) (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd f')
    (L : ConstructedPresentation a b profile V) (Z : ConstructedPresentation c e profile V) :
    Nonempty (MatchedPathPair f f' a.source b.source c.source e.source a.outer.image b.outer.image
      c.outer.image e.outer.image 0) := by
  obtain ⟨δ,hδ,gap⟩ := smooth_disk_gap L.near.outer L.far.outer L.disjoint
  obtain ⟨ε,hε,gap'⟩ := smooth_disk_gap Z.near.outer Z.far.outer Z.disjoint
  obtain ⟨A⟩ := compare_constructed_bridges hd L.near L.far Z.near Z.far L.chart Z.chart (lt_min hδ hε)
    (fun x hx y hy => (min_le_left ..).trans (gap x hx y hy))
    (fun x hx y hy => (min_le_right ..).trans (gap' x hx y hy))
  have B : MatchedPathPair (L.path.region 1) (Z.path.region 1) a.source b.source c.source e.source
      L.near.outer.image L.far.outer.image Z.near.outer.image Z.far.outer.image 0 := by
    simpa only [L.near_source,L.far_source,Z.near_source,Z.far_source] using A.weaken (le_min hδ.le hε.le)
  exact ⟨B.prepend L.path Z.path (L.path.boundary 1) (Z.path.boundary 1) (fun _ => rfl) (fun _ => rfl)
    L.near_fill L.far_fill Z.near_fill Z.far_fill⟩

theorem standard_bridge_deformation_zero [IsManifold (𝓡 (d-1)) ∞ N] (hd : 2≤d)
    (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd f')
    (L : ConstructedPresentation a b profile V) (Z : ConstructedPresentation c e profile V) :
    ∃ A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, (∀ x, A x∈c.source ↔ x∈a.source) ∧
      (∀ x, A x∈e.source ↔ x∈b.source) ∧ ∀ {bd : SmoothBoundary d M N} {R : ℝ}
      (p q : TameParameterSpace.Point bd R) (_ : ∀ x, f.map x=p.f.map x) (_ : ∀ x, f'.map (A x)=q.f.map x),
      ∃ Γ : Path p q, ∀ t, ∃ N F : MarkedAnnularEnd (Γ t).f, N.mark=a.mark ∧ F.mark=b.mark := by
  obtain ⟨K⟩ := compare_standard_presentations hd a b c e L Z
  obtain ⟨T,hT⟩ := K.connect
  refine ⟨K.alignment,K.near_mark,K.far_mark,fun p q hp hq => ?_⟩
  obtain ⟨Γ,hΓ⟩ := T.fixed_scale a b p q hp (fun x => (hT x).trans (hq x)) le_rfl
  exact ⟨Γ,fun t => by obtain ⟨N,F,hn,hf,_⟩ := hΓ t; exact ⟨N,F,hn,hf⟩⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
