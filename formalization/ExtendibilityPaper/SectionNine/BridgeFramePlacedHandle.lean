import ExtendibilityPaper.SectionNine.BridgeFrameRawHandle

/-! A placement transports the original material marks, every point of
both disks, and the full-width rounded tube chart to common physical ends. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  {f : ImmersedRegion d M N} {a b : MarkedAnnularEnd f} {profile : MaterialTubeProfile}

structure PlacedMaterialHandle (a b : MarkedAnnularEnd f) (profile : MaterialTubeProfile)
    {g : ℝ × V → Ambient d} (P : AffinePorts g) (near far : MaterialEndProfile d) (δ : ℝ) where
  path : TrackedMaterialPath f a.source b.source a.outer.image b.outer.image δ
  first_fill : path.first 1 '' a.outer.image=near.filling
  last_fill : path.last 1 '' b.outer.image=far.filling
  charts : HandleCharts (d:=d) M V
  pieces : HandlePieces (path.region 1) charts
  near_source : pieces.left=a.source
  far_source : pieces.right=b.source
  near_shell : (path.region 1).map '' pieces.left=near.shell
  far_shell : (path.region 1).map '' pieces.right=far.shell
  tube_shape : charts.chart '' pieces.tube=radialMaterialSet profile.crossSection
  near_shape : charts.chart '' (pieces.left∩pieces.tube)=radialMaterialSet profile.nearFace
  far_shape : charts.chart '' (pieces.right∩pieces.tube)=radialMaterialSet profile.farFace
  full : FullHandleCharts pieces g near.filling far.filling
  near_bound : ∀ x∈charts.left∩charts.neck, (charts.chart x).1≤P.width/3
  far_bound : ∀ x∈charts.right∩charts.neck, 1-P.width≤(charts.chart x).1
  smooth : ContDiff ℝ ∞ g
  regular : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible
  near_mark : g 0=near.mark
  far_mark : g (1,0)=far.mark

theorem place_material_handle [NormalSpace M] (B : MaterialBridgeChart a b profile V)
    {p q : MaterialEndProfile d} {δ : ℝ} (P : AmbientPairPlacement (a.profile B.nearPoint) (b.profile B.farPoint) p q δ)
    (R : V ≃ₗᵢ[ℝ] V) {g : ℝ × V → Ambient d} (ports : AffinePorts g)
    (heq : g=P.motion 1 ∘ B.tubeMap ∘ transverseCoordinates R) :
    Nonempty (PlacedMaterialHandle a b profile ports p q δ) := by
  subst g
  let A := P.motion 1
  let T := transverseCoordinates R
  obtain ⟨H⟩ := B.refine A R ports.width ports.width_pos
  obtain ⟨ht,hl,hr⟩ := B.shape_after_move A R _ H
  let L := TrackedMaterialPath.ambient f a.source b.source P
  have ha : A '' a.outer.image=p.filling := P.first.filling
  have hb : A '' b.outer.image=q.filling := P.last.filling
  have hs : (f.postcompose A).map '' H.pieces.left=p.shell := by
    rw [H.near_eq]
    change (A ∘ f.map) '' B.pieces.left=_
    rw [image_comp,B.near_source,marked_shell_image]; exact P.first.shell
  have hs' : (f.postcompose A).map '' H.pieces.right=q.shell := by
    rw [H.far_eq]
    change (A ∘ f.map) '' B.pieces.right=_
    rw [image_comp,B.far_source,marked_shell_image]; exact P.last.shell
  refine ⟨⟨L,ha,hb,H.charts,H.pieces,H.near_eq.trans B.near_source,H.far_eq.trans B.far_source,hs,hs',
    ht,hl,hr,?_,H.near_bound,H.far_bound,A.contDiff.comp (B.germs.smooth.comp T.contDiff),?_,?_,?_⟩⟩
  · simpa only [←ha,←hb] using H.full
  · intro s hs
    exact regular_reframed B.germs.smooth A T (s,0) (by simpa [T,transverseCoordinates,materialFrame] using B.germs.regular s hs)
  · change A (B.tubeMap (T 0))=_
    rw [map_zero,B.germs.left_mark]; exact P.first.mark
  · change A (B.tubeMap (T (1,0)))=_
    rw [show T (1,0)=(1,0) from by simp [T,transverseCoordinates],B.germs.right_mark]; exact P.last.mark

end ExtendibilityPaper.SectionNine.BridgeFrame
