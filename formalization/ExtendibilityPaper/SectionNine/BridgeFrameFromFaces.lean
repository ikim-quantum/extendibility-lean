import ExtendibilityPaper.SectionNine.BridgeFrameFaceSheet
import ExtendibilityPaper.SectionNine.BridgeFrameRawHandle

/-! Construct the full material marking from the compact attaching faces.
The surrounding regular embedded product collars are obtained by compactness
and the inverse-function theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  {f : ImmersedRegion d M N} {a b : MarkedAnnularEnd f} {profile : MaterialTubeProfile}

theorem material_chart_from_faces (C : HandleCharts (d:=d) M V) (S : HandlePieces f C) (Z : HandleFaces S)
    (n m : RoundBall.Boundary d) (g : ℝ × V → Ambient d) (G : MaterialTubeGerms g (a.profile n) (b.profile m))
    (hL : S.left=a.source) (hR : S.right=b.source)
    (hm : ∀ x∈C.neck, f.map x=g (C.chart x))
    (hreg : ∀ k∈Icc (0:ℝ) 1, 0<k → ∀ x∈C.neck, Injective (fderiv ℝ g (compress k (C.chart x))))
    (bound : ℝ) (hbound : ∀ x∈C.neck, (C.chart x).1∈Icc (0:ℝ) 1 ∧ ‖(C.chart x).2‖≤bound)
    (shape : C.chart '' S.tube=radialMaterialSet profile.crossSection)
    (near : C.chart '' (S.left∩S.tube)=radialMaterialSet profile.nearFace)
    (far : C.chart '' (S.right∩S.tube)=radialMaterialSet profile.farFace)
    (L : AttachingFace (g:=g) a.outer.image (f.map '' S.left) (C.chart '' (S.left∩S.tube)))
    (D : AttachingFace (g:=g) b.outer.image (f.map '' S.right) (C.chart '' (S.right∩S.tube))) :
    Nonempty (MaterialBridgeChart a b profile V) := by
  obtain ⟨P,hP⟩ := L.exists_sheet G.smooth ((S.closed_left.inter S.closed_tube).isCompact.image_of_continuousOn
    (S.continuous_tube.mono inter_subset_right))
  obtain ⟨Q,hQ⟩ := D.exists_sheet G.smooth ((S.closed_right.inter S.closed_tube).isCompact.image_of_continuousOn
    (S.continuous_tube.mono inter_subset_right))
  let O := interior (C.chart ⁻¹' interior P.sheet)
  let Y := interior (C.chart ⁻¹' interior Q.sheet)
  have hl : S.left∩S.tube⊆O := fun x hx => mem_interior_iff_mem_nhds.mpr
    ((Z.near x hx).1 (isOpen_interior.mem_nhds (hP (mem_image_of_mem _ hx))))
  have hr : S.right∩S.tube⊆Y := fun x hx => mem_interior_iff_mem_nhds.mpr
    ((Z.far x hx).1 (isOpen_interior.mem_nhds (hQ (mem_image_of_mem _ hx))))
  obtain ⟨U,B,W,hU,hB,hW,hu,hb,hw,hd,hl',hr'⟩ := open_material_cover S.closed_left S.closed_right
    S.closed_tube S.disjoint_ends isOpen_interior isOpen_interior hl hr
  let C' : HandleCharts (d:=d) M V :=
    ⟨U∩C.left,B∩C.right,W∩C.neck,hU.inter C.open_left,hB.inter C.open_right,hW.inter C.open_neck,
      hd.mono inter_subset_left inter_subset_left,fun x => by
        rcases S.cover x with h|h|h
        · exact Or.inl ⟨hu h,S.in_left h⟩
        · exact Or.inr (.inl ⟨hb h,S.in_right h⟩)
        · rcases Z.cover x h with l|v|n
          · exact Or.inl ⟨hu l,S.in_left l⟩
          · exact Or.inr (.inl ⟨hb v,S.in_right v⟩)
          · exact Or.inr (.inr ⟨hw h,n⟩),
      C.chart,C.smooth_chart.mono inter_subset_right,fun x hx => C.regular_chart x hx.2⟩
  let S' : HandlePieces f C' :=
    ⟨S.left,S.right,S.tube,S.closed_left,S.closed_right,S.closed_tube,S.cover,subset_inter hu S.in_left,
      subset_inter hb S.in_right,S.dense_neck.trans (closure_mono (fun x h => ⟨h.1,hw h.1,h.2⟩)),
      S.continuous_tube,S.left_embedded,S.right_embedded,S.tube_chart⟩
  have faces : HandleFaces S' := ⟨fun x hx => by
    rcases Z.cover x hx with h|h|h
    · exact Or.inl h
    · exact Or.inr (.inl h)
    · exact Or.inr (.inr ⟨hw hx,h⟩),Z.near,Z.far⟩
  refine ⟨⟨n,m,g,G,C',S',hL,hR,faces,⟨fun x hx => hm x hx.2,fun k hk hp x hx => hreg k hk hp x hx.2,
    bound,fun x hx => hbound x hx.2,P,Q,?_,?_⟩,shape,near,far⟩⟩
  · intro x hx
    exact interior_subset ((interior_subset (s:=C.chart ⁻¹' interior P.sheet)) (hl' ⟨subset_closure hx.1.1,subset_closure hx.2.1⟩))
  · intro x hx
    exact interior_subset ((interior_subset (s:=C.chart ⁻¹' interior Q.sheet)) (hr' ⟨subset_closure hx.1.1,subset_closure hx.2.1⟩))

end ExtendibilityPaper.SectionNine.BridgeFrame
