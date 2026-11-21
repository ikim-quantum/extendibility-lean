import ExtendibilityPaper.SectionNine.BridgeFrameClosedSheetLift
import ExtendibilityPaper.SectionNine.BridgeFrameMarkedPath

/-! Transfer the representative bridge's full-width narrowing into a
self-immersion of its original material manifold. Both annuli and their
outer material faces are carried onto themselves. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} {a b : MarkedAnnularEnd f} {profile : MaterialTubeProfile}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

def MarkedAnnularEnd.outerSource (a : MarkedAnnularEnd f) := range fun n => a.mark (n,1)

private theorem cap_inj (a : MarkedAnnularEnd f) : InjOn f.map a.source := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  rw [a.physical,a.physical] at h
  exact congrArg a.mark (a.embedded h)

private theorem outerSource_iff (a : MarkedAnnularEnd f) {x : M} (hx : x∈a.source) :
    x∈a.outerSource ↔ f.map x∈frontier a.outer.image := by
  rw [←a.outer.boundaryMap_range_eq_frontier,a.outer_face]
  constructor
  · rintro ⟨n,rfl⟩; exact ⟨n,(a.physical _).symm⟩
  · rintro ⟨n,hn⟩; exact ⟨n,cap_inj a (mem_range_self _) hx ((a.physical _).trans hn)⟩

structure CompressionStable (B : MaterialBridgeChart a b profile V) : Prop where
  tube : ∀ k∈Icc (0:ℝ) 1, MapsTo (compress k) (B.charts.chart '' B.pieces.tube) (B.charts.chart '' B.pieces.tube)
  near : ∀ k∈Icc (0:ℝ) 1, MapsTo (compress k) (B.charts.chart '' (B.pieces.left∩B.pieces.tube))
    (B.charts.chart '' (B.pieces.left∩B.pieces.tube))
  far : ∀ k∈Icc (0:ℝ) 1, MapsTo (compress k) (B.charts.chart '' (B.pieces.right∩B.pieces.tube))
    (B.charts.chart '' (B.pieces.right∩B.pieces.tube))

structure SourceTubeNarrowing (B : MaterialBridgeChart a b profile V) (k : ℝ) where
  map : ℝ → M → M
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡∂ d) ∞ (uncurry map)
  regular : ∀ t x, Injective (mfderiv (𝓡∂ d) (𝓡∂ d) (map t) x)
  start : ∀ x, map 0 x=x
  near : ∀ t, BijOn (map t) a.source a.source
  far : ∀ t, BijOn (map t) b.source b.source
  near_outer : ∀ t, map t '' a.outerSource=a.outerSource
  far_outer : ∀ t, map t '' b.outerSource=b.outerSource
  width : ℝ → ℝ
  width_one : width 1=k
  tube : ∀ t x, x∈B.pieces.tube → map t x∈B.pieces.tube ∧ B.charts.chart (map t x)=compress (width t) (B.charts.chart x)

private theorem cap_survives (a : MarkedAnnularEnd f) (K : M → M) (G : Ambient d ≃ₘ[ℝ] Ambient d)
    (hw : ∀ x∈a.source, f.map (K x)=G (f.map x)) (h : BijOn K a.source a.source) (hG : G '' a.outer.image=a.outer.image) :
    K '' a.outerSource=a.outerSource := by
  have hfr : G.toHomeomorph '' frontier a.outer.image = frontier a.outer.image := by
    rw [G.toHomeomorph.image_frontier,show G.toHomeomorph '' a.outer.image=a.outer.image from hG]
  have hc (x : M) (hx : x∈a.source) : K x∈a.outerSource ↔ x∈a.outerSource := by
    rw [outerSource_iff a (h.1 hx),outerSource_iff a hx,hw _ hx]
    have hi : Injective (G.toHomeomorph : Ambient d → Ambient d) := G.injective
    change G.toHomeomorph (f.map x)∈frontier a.outer.image ↔ _
    calc
      _ ↔ G.toHomeomorph (f.map x)∈G.toHomeomorph '' frontier a.outer.image := by rw [hfr]
      _ ↔ _ := hi.mem_set_image
  have ho : a.outerSource⊆a.source := by rintro _ ⟨n,rfl⟩; exact mem_range_self _
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩; exact (hc y (ho hy)).2 hy
  · intro hx; obtain ⟨y,hy,rfl⟩ := h.2.2 (ho hx); exact ⟨y,(hc y hy).1 hx,rfl⟩

theorem narrow_whole_source (B : MaterialBridgeChart a b profile V) (stable : CompressionStable B)
    {k : ℝ} (hk : 0<k) (hk' : k≤1) : Nonempty (SourceTubeNarrowing B k) := by
  let C := B.charts
  let S := B.pieces
  let W := B.full
  obtain ⟨q,H,J,hb,hs,hz,hl,hr,hfix,hH,hJ,hH₀,hJ₀,hend,u,hu,hbounds,hu₀,hu₁,hn⟩ :=
    thin_material_handle_with_fixed_caps_tracked f C B.tubeMap B.germs.smooth W.material W.regular
      W.near W.far W.near_overlap W.far_overlap k hk hk'
  let G (t : ℝ) := compress (V:=V) (u t)
  have hG : ContDiff ℝ ∞ (uncurry G) := smooth_compress.comp ((hu.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨L⟩ := lift_closed_sheet S.closed_left f.map.contMDiff.continuous.continuousOn S.left_embedded
    (fun t => H t) hH.continuous (fun t => mapsTo_iff_image_subset.mpr (hfix t).2.2.1.le)
  obtain ⟨D⟩ := lift_closed_sheet S.closed_right f.map.contMDiff.continuous.continuousOn S.right_embedded
    (fun t => J t) hJ.continuous (fun t => mapsTo_iff_image_subset.mpr (hfix t).2.2.2.le)
  have hi (t : ℝ) : u t∈Icc (0:ℝ) 1 := ⟨(hbounds t).1.le,(hbounds t).2⟩
  obtain ⟨T⟩ := lift_closed_sheet S.closed_tube S.continuous_tube S.tube_chart G hG.continuous (fun t => stable.tube _ (hi t))
  have orig : EqOn f.map (B.tubeMap ∘ C.chart) S.tube :=
    (show EqOn f.map (B.tubeMap ∘ C.chart) (S.tube∩C.neck) from fun x hx => W.material x hx.2).of_subset_closure
      f.map.contMDiff.continuous.continuousOn (B.germs.smooth.continuous.comp_continuousOn S.continuous_tube)
      inter_subset_left S.dense_neck
  have moved (t : ℝ) : EqOn (q t).map (B.tubeMap ∘ G t ∘ C.chart) S.tube :=
    (show EqOn (q t).map (B.tubeMap ∘ G t ∘ C.chart) (S.tube∩C.neck) from fun x hx => hn t x hx.2).of_subset_closure
      (q t).map.contMDiff.continuous.continuousOn
      ((B.germs.smooth.continuous.comp (hG.continuous.comp (continuous_const.prodMk continuous_id))).comp_continuousOn S.continuous_tube)
      inter_subset_left S.dense_neck
  have tubePhys (t : ℝ) (x : M) (hx : x∈S.tube) : f.map (T.map t x)=(q t).map x :=
    (orig (T.stays t hx)).trans ((congrArg B.tubeMap (T.realize t x hx)).trans (moved t hx).symm)
  have face (U : Set M) (cl : ∀ k∈Icc (0:ℝ) 1, MapsTo (compress k) (C.chart '' (U∩S.tube)) (C.chart '' (U∩S.tube)))
      (t : ℝ) (x : M) (hx : x∈U∩S.tube) : T.map t x∈U := by
    obtain ⟨y,hy,he⟩ := cl (u t) (hi t) (mem_image_of_mem _ hx)
    exact S.tube_chart hy.2 (T.stays t hx.2) (he.trans (T.realize t x hx.2).symm) ▸ hy.1
  obtain ⟨K,hK,hL,hD,hT⟩ := paste_closed_sheet_lifts S.closed_left S.closed_right S.closed_tube S.disjoint_ends S.cover
    L.map D.map T.map L.continuous D.continuous T.continuous
    (fun t x hx => S.left_embedded (face _ stable.near t x hx) (L.stays t hx.1)
      ((tubePhys t x hx.2).trans ((hl t x (S.in_left hx.1)).trans (L.realize t x hx.1).symm)))
    (fun t x hx => S.right_embedded (face _ stable.far t x hx) (D.stays t hx.1)
      ((tubePhys t x hx.2).trans ((hr t x (S.in_right hx.1)).trans (D.realize t x hx.1).symm)))
  have phys (t : ℝ) (x : M) : f.map (K t x)=(q t).map x := by
    rcases S.cover x with l|r|n
    · rw [hL t l,L.realize t x l,hl t x (S.in_left l)]
    · rw [hD t r,D.realize t x r,hr t x (S.in_right r)]
    · rw [hT t n]; exact tubePhys t x n
  have sm : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡∂ d) ∞ (uncurry K) :=
    smooth_parameter_lift _ f hK (hs.congr (fun z => phys _ _))
  have bij (A : Set M) (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (X : CoordinateSheetLift A f.map (fun t => H t))
      (h : ∀ t, EqOn (K t) (X.map t) A) (inj : InjOn f.map A)
      (fix : ∀ t, H t '' (f.map '' A)=f.map '' A) (t : ℝ) : BijOn (K t) A A := by
    refine ⟨fun x hx => h t hx ▸ X.stays t hx,?_,?_⟩
    · intro x hx y hy he
      rw [h t hx,h t hy] at he
      exact inj hx hy ((H t).injective ((X.realize t x hx).symm.trans ((congrArg f.map he).trans (X.realize t y hy))))
    · intro x hx; obtain ⟨y,hy,he⟩ := X.surjOn inj t (fix t) hx; exact ⟨y,hy,(h t hy).trans he⟩
  have near (t : ℝ) : BijOn (K t) a.source a.source := by
    rw [←B.near_source]; exact bij _ H L hL S.left_embedded (fun t => (hfix t).2.2.1) t
  have far (t : ℝ) : BijOn (K t) b.source b.source := by
    rw [←B.far_source]; exact bij _ J D hD S.right_embedded (fun t => (hfix t).2.2.2) t
  refine ⟨⟨K,sm,?_,?_,near,far,?_,?_,u,hu₁,fun t x hx => by
    rw [hT t hx]; exact ⟨T.stays t hx,T.realize t x hx⟩⟩⟩
  · intro t x
    have hKt := sm.comp ((contMDiff_const (c:=t)).prodMk contMDiff_id)
    change ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (K t) at hKt
    have eq : f.map ∘ K t=(q t).map := funext (phys t)
    have deriv := mfderiv_comp x (f.map.contMDiff.mdifferentiableAt (by simp)) (hKt.mdifferentiableAt (by simp))
    rw [eq] at deriv
    intro v w h; apply (q t).differential_injective x; rw [deriv]; exact congrArg (mfderiv (𝓡∂ d) (𝓡 d) f.map _) h
  · intro x; rcases S.cover x with l|r|n
    · rw [hL 0 l]; apply S.left_embedded (L.stays _ l) l; rw [L.realize 0 _ l,hH₀]
    · rw [hD 0 r]; apply S.right_embedded (D.stays _ r) r; rw [D.realize 0 _ r,hJ₀]
    · rw [hT 0 n]; apply S.tube_chart (T.stays _ n) n; simpa [G,hu₀,compress] using T.realize 0 _ n
  · intro t; exact cap_survives a (K t) (H t) (fun x hx => (phys t x).trans (hl _ _ (S.in_left (B.near_source ▸ hx)))) (near t) (hfix t).1
  · intro t; exact cap_survives b (K t) (J t) (fun x hx => (phys t x).trans (hr _ _ (S.in_right (B.far_source ▸ hx)))) (far t) (hfix t).2.1

end ExtendibilityPaper.SectionNine.BridgeFrame
