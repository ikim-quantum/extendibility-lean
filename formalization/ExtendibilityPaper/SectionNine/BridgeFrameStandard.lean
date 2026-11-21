import ExtendibilityPaper.SectionNine.BridgeFramePlacedHandle
import ExtendibilityPaper.SectionNine.BridgeFrameMarkedPath

/-! Positive-clearance deformation of two original marked bridges
constructed with one common smooth material attachment profile. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [CompactSpace M] [CompactSpace M'] [T2Space M] [T2Space M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  {f : ImmersedRegion d M N} {f' : ImmersedRegion d M' N'} {profile : MaterialTubeProfile}

private theorem compare_placed {a b : MarkedAnnularEnd f} {c e : MarkedAnnularEnd f'} {g h : ℝ × V → Ambient d}
    {P : AffinePorts g} {Q : AffinePorts h} {p q : MaterialEndProfile d} {δ : ℝ}
    (L : PlacedMaterialHandle a b profile P p q δ) (Z : PlacedMaterialHandle c e profile Q p q δ)
    (u v : RoundMarkedEnd d) (hu : p.filling=u.filled) (hv : q.filling=v.filled)
    (gap : ∀ x∈u.filled, ∀ y∈v.filled, δ≤dist x y) (hδ : 0<δ)
    (ha : P.first=Q.first) (he : P.last=Q.last) (hw : P.width=Q.width) :
    Nonempty (MatchedPathPair f f' a.source b.source c.source e.source a.outer.image b.outer.image
      c.outer.image e.outer.image δ) := by
  have dis : Disjoint (ball u.center u.radius) (ball v.center v.radius) :=
    disjoint_left.mpr (fun x hx hy => (not_le_of_gt hδ) (by simpa using gap x (ball_subset_closedBall hx) x (ball_subset_closedBall hy)))
  obtain ⟨m⟩ := match_full_tracked_handles L.smooth Z.smooth L.regular Z.regular P Q
    (L.near_mark.trans Z.near_mark.symm) (L.far_mark.trans Z.far_mark.symm) ha he hw
    (L.path.region 1) (Z.path.region 1) L.charts Z.charts L.pieces Z.pieces u.positive v.positive hδ.le dis gap
    (by simpa only [hu,hv,RoundMarkedEnd.filled] using L.full) (by simpa only [hu,hv,RoundMarkedEnd.filled] using Z.full)
    L.near_bound L.far_bound Z.near_bound Z.far_bound (L.near_shell.trans Z.near_shell.symm) (L.far_shell.trans Z.far_shell.symm)
    (L.tube_shape.trans Z.tube_shape.symm) (L.near_shape.trans Z.near_shape.symm) (L.far_shape.trans Z.far_shape.symm)
  have m' : MatchedPathPair (L.path.region 1) (Z.path.region 1) a.source b.source c.source e.source
      u.filled v.filled u.filled v.filled δ := by simpa only [RoundMarkedEnd.filled,L.near_source,L.far_source,Z.near_source,Z.far_source] using m
  exact ⟨m'.prepend L.path Z.path (L.path.boundary 1) (Z.path.boundary 1) (fun _ => rfl) (fun _ => rfl)
    (L.first_fill.trans hu) (L.last_fill.trans hv) (Z.first_fill.trans hu) (Z.last_fill.trans hv)⟩

/-- Starting from the two original material tube charts, derive a smooth
whole-source comparison, its matching source diffeomorphism, and continuously
transported material caps and filled balls. -/
theorem compare_constructed_bridges (hd : 2≤d) (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd f')
    (B : MaterialBridgeChart a b profile V) (E : MaterialBridgeChart c e profile V)
    {δ : ℝ} (hδ : 0<δ) (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (hsep' : ∀ x∈c.outer.image, ∀ y∈e.outer.image, δ≤dist x y) :
    Nonempty (MatchedPathPair f f' a.source b.source c.source e.source a.outer.image b.outer.image
      c.outer.image e.outer.image δ) := by
  obtain ⟨K⟩ := prepare_material_port_pair hd a b c e B.nearPoint B.farPoint E.nearPoint E.farPoint
    B.germs E.germs hδ hsep hsep'
  obtain ⟨L⟩ := place_material_handle B K.source K.transverse K.source_ports rfl
  obtain ⟨Z⟩ := place_material_handle E K.target (LinearIsometryEquiv.refl ℝ V) K.target_ports
    (by funext z; rfl)
  exact compare_placed L Z K.near K.far K.first_filled K.last_filled K.gap hδ K.left_frame K.right_frame
    (by unfold AffinePorts.width; rw [K.radius])

/-- At the original tame radius, preserve both *original* material annuli
and the prescribed distance between the complete filled outer disks. The
terminal identification is a derived diffeomorphism of the bridge sources. -/
theorem standard_bridge_deformation [IsManifold (𝓡 (d-1)) ∞ N] (hd : 2≤d)
    (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd f')
    (B : MaterialBridgeChart a b profile V) (E : MaterialBridgeChart c e profile V)
    {δ : ℝ} (hδ : 0<δ) (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (hsep' : ∀ x∈c.outer.image, ∀ y∈e.outer.image, δ≤dist x y) :
    ∃ A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, (∀ x, A x∈c.source ↔ x∈a.source) ∧
      (∀ x, A x∈e.source ↔ x∈b.source) ∧ ∀ {bd : SmoothBoundary d M N} {R : ℝ}
      (p q : TameParameterSpace.Point bd R) (_ : ∀ x, f.map x=p.f.map x) (_ : ∀ x, f'.map (A x)=q.f.map x),
      ∃ Γ : Path p q, ∀ t, ∃ L Z : MarkedAnnularEnd (Γ t).f, L.mark=a.mark ∧ Z.mark=b.mark ∧
        ∀ x∈L.outer.image, ∀ y∈Z.outer.image, δ≤dist x y := by
  obtain ⟨K⟩ := compare_constructed_bridges hd a b c e B E hδ hsep hsep'
  obtain ⟨T,hT⟩ := K.connect
  exact ⟨K.alignment,K.near_mark,K.far_mark,fun p q hp hq => T.fixed_scale a b p q hp
    (fun x => (hT x).trans (hq x)) hδ.le⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
