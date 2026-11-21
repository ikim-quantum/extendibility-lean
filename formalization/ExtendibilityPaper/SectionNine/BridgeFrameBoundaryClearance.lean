import ExtendibilityPaper.SectionNine.BridgeFrameUntrackedMarks

/-! Disjoint filled outer disks have the same minimum distance as their
boundaries. A marked regular family therefore supplies enough continuous
data on its fixed outer spheres for exact clearance, even when its
choices of disk parametrizations vary arbitrarily. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

theorem filled_clearance_of_frontiers {F D : Set (Ambient d)} (hc : IsClosed F) (dis : Disjoint F D) {δ : ℝ}
    (gap : ∀ x∈frontier F, ∀ y∈frontier D, δ≤dist x y) : ∀ x∈F, ∀ y∈D, δ≤dist x y := by
  intro x hx y hy
  obtain ⟨u,hu,eu⟩ := exists_mem_frontier_infDist_compl_eq_dist (s:=Fᶜ) (x:=y)
    (fun h => disjoint_left.mp dis h hy) (by simpa using (Set.nonempty_of_mem hx).ne_empty)
  rw [frontier_compl] at hu
  rw [compl_compl] at eu
  have huf : u∈F := hc.closure_eq ▸ frontier_subset_closure hu
  obtain ⟨v,hv,ev⟩ := exists_mem_frontier_infDist_compl_eq_dist (s:=Dᶜ) (x:=u)
    (disjoint_left.mp dis huf) (by simpa using (Set.nonempty_of_mem hy).ne_empty)
  rw [frontier_compl] at hv
  rw [compl_compl] at ev
  calc δ ≤ dist u v := gap u hu v hv
       _ = infDist u D := ev.symm
       _ ≤ dist u y := infDist_le_dist_of_mem hy
       _ = infDist y F := (dist_comm u y).trans eu.symm
       _ ≤ dist y x := infDist_le_dist_of_mem hx
       _ = dist x y := dist_comm _ _

private theorem outer_range (a : MarkedAnnularEnd f) :
    range (fun n => f.map (a.mark (n,1)))=frontier a.outer.image := by
  simp_rw [a.physical]
  rw [←a.outer_face,a.outer.boundaryMap_range_eq_frontier]

variable [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
  {bd : SmoothBoundary d M N} {R δ : ℝ}

theorem fixed_scale_with_marked_boundaries (p q : TameParameterSpace.Point bd R) (G : unitInterval → ImmersedRegion d M N)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (G z.1).map z.2))
    (h₀ : ∀ x, (G 0).map x=p.f.map x) (h₁ : ∀ x, (G 1).map x=q.f.map x)
    (l r : C(RoundAnnulus.Source d,M)) (a b : ∀ t, MarkedAnnularEnd (G t))
    (hl : ∀ t, (a t).mark=l) (hr : ∀ t, (b t).mark=r) (hδ : 0<δ)
    (dis : ∀ t, Disjoint (a t).outer.image (b t).outer.image)
    (left : ∀ u v, δ≤dist ((G 0).map (l (u,1))) ((G 0).map (r (v,1))))
    (right : ∀ u v, δ≤dist ((G 1).map (l (u,1))) ((G 1).map (r (v,1)))) :
    ∃ Γ : Path p q, ∀ t, ∃ U W : MarkedAnnularEnd (Γ t).f, U.mark=l ∧ W.mark=r ∧
      ∀ x∈U.outer.image, ∀ y∈W.outer.image, δ≤dist x y := by
  obtain ⟨ε,hε,hεR,γ,hγ⟩ := SectionSeven.RegularHomotopy.path_lift p q G hs h₀ h₁
  let outer (m : C(RoundAnnulus.Source d,M)) : C(unitInterval,C(RoundBall.Boundary d,Ambient d)) :=
    ContinuousMap.curry ⟨fun z => (G z.1).map (m (z.2,1)),hs.continuous.comp
      (continuous_fst.prodMk (m.continuous.comp (continuous_snd.prodMk continuous_const)))⟩
  let L : BridgeSeparation.Placed bd R (RoundBall.Boundary d) := (p,outer l 0,outer r 0)
  let D : BridgeSeparation.Placed bd R (RoundBall.Boundary d) := (q,outer l 1,outer r 1)
  let pair : Path (L.1.restrictScale hε hεR,L.2) (D.1.restrictScale hε hεR,D.2) :=
    ⟨⟨fun t => (γ t,outer l t,outer r t),γ.continuous.prodMk ((outer l).continuous.prodMk (outer r).continuous)⟩,
      Prod.ext γ.source rfl,Prod.ext γ.target rfl⟩
  have leftIm (t : unitInterval) : range (outer l t)=frontier (a t).outer.image := by
    change range (fun n => (G t).map (l (n,1)))=_
    simpa only [hl] using outer_range (a t)
  have rightIm (t : unitInterval) : range (outer r t)=frontier (b t).outer.image := by
    change range (fun n => (G t).map (r (n,1)))=_
    simpa only [hr] using outer_range (b t)
  have hlmem (t : unitInterval) (x : RoundBall.Boundary d) : outer l t x∈(a t).outer.image :=
    (a t).outer.isCompact_image.isClosed.closure_eq ▸ frontier_subset_closure ((leftIm t) ▸ mem_range_self x)
  have hrmem (t : unitInterval) (x : RoundBall.Boundary d) : outer r t x∈(b t).outer.image :=
    (b t).outer.isCompact_image.isClosed.closure_eq ▸ frontier_subset_closure ((rightIm t) ▸ mem_range_self x)
  letI : Nonempty (RoundBall.Boundary d) := ⟨⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩⟩
  obtain ⟨Γ,hgap,htrack⟩ := BridgeSeparation.preserve_clearance L D hε hεR pair
    (fun _ t x y eq => disjoint_left.mp (dis t) (hlmem t x) (eq ▸ hrmem t y))
    hδ.le left right
  refine ⟨Γ.map continuous_fst,fun t => ?_⟩
  obtain ⟨s,k,hk,h⟩ := htrack t
  let Φ := ambientSimilarity (0 : Ambient d) k (zero_lt_one.trans_le hk) (LinearIsometryEquiv.refl ℝ _)
  have hΦ (x : Ambient d) : Φ x=k • x := zero_add _
  have hm (x : M) : (Γ t).1.f.map x=Φ ((G s).map x) := (h.1 x).trans ((congrArg (k • ·) (hγ s x)).trans (hΦ _).symm)
  let U := BridgeSeparation.moveEnd (a s) Φ hm
  let W := BridgeSeparation.moveEnd (b s) Φ hm
  have Ueq : U.outer.image=Φ '' (a s).outer.image := SmoothDiskEmbedding.postcompose_image ..
  have Weq : W.outer.image=Φ '' (b s).outer.image := SmoothDiskEmbedding.postcompose_image ..
  refine ⟨U,W,hl s,hr s,filled_clearance_of_frontiers U.outer.isCompact_image.isClosed (by
    rw [Ueq,Weq]; apply disjoint_left.mpr; rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩; exact disjoint_left.mp (dis s) hx (Φ.injective eq ▸ hy)) ?_⟩
  intro x hx y hy
  rw [Ueq] at hx
  change x∈frontier (Φ.toHomeomorph '' (a s).outer.image) at hx
  rw [←Φ.toHomeomorph.image_frontier,←leftIm] at hx
  rw [Weq] at hy
  change y∈frontier (Φ.toHomeomorph '' (b s).outer.image) at hy
  rw [←Φ.toHomeomorph.image_frontier,←rightIm] at hy
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := hx
  obtain ⟨_,⟨v,rfl⟩,rfl⟩ := hy
  have hp := hgap t u v
  rw [h.2.1,h.2.2] at hp
  change δ≤dist (Φ (outer l s u)) (Φ (outer r s v)); rw [hΦ,hΦ]; exact hp

end ExtendibilityPaper.SectionNine.BridgeFrame
