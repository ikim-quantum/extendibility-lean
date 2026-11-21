import ExtendibilityPaper.SectionNine.BridgeFrameTrackedWidth

/-! Obtain arbitrarily narrow axial overlaps from the closed material
attaching faces. This refinement takes place on the unchanged source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The two material faces have heights zero and one. Continuity of
the coordinate extension at either face controls the actual overlaps. -/
structure HandleFaces {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V} (S : HandlePieces f C) : Prop where
  cover : ∀ x∈S.tube, x∈S.left ∨ x∈S.right ∨ x∈C.neck
  near : ∀ x∈S.left∩S.tube, ContinuousAt C.chart x ∧ (C.chart x).1=0
  far : ∀ x∈S.right∩S.tube, ContinuousAt C.chart x ∧ (C.chart x).1=1

structure RefinedMaterialCharts {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V}
    (S : HandlePieces f C) (g : ℝ × V → Ambient d) (F D : Set (Ambient d)) (r : ℝ) where
  charts : HandleCharts (d:=d) M V
  pieces : HandlePieces f charts
  full : FullHandleCharts pieces g F D
  chart_eq : charts.chart=C.chart
  near_eq : pieces.left=S.left
  far_eq : pieces.right=S.right
  tube_eq : pieces.tube=S.tube
  near_bound : ∀ x∈charts.left∩charts.neck, (charts.chart x).1≤r/3
  far_bound : ∀ x∈charts.right∩charts.neck, 1-r≤(charts.chart x).1

theorem refine_material_charts_with_faces [NormalSpace M] {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V}
    {S : HandlePieces f C} {g : ℝ × V → Ambient d} {F D : Set (Ambient d)}
    (Z : HandleFaces S) (H : FullHandleCharts S g F D) (r : ℝ) (hr : 0<r) :
    ∃ H : RefinedMaterialCharts S g F D r, HandleFaces H.pieces := by
  let O := interior {x : M | (C.chart x).1<r/3}
  let P := interior {x : M | 1-r<(C.chart x).1}
  have hO : S.left∩S.tube⊆O := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    exact ((Z.near _ hx).1.fst) (Iio_mem_nhds (by rw [(Z.near _ hx).2]; positivity : (C.chart x).1<r/3))
  have hP : S.right∩S.tube⊆P := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    exact ((Z.far _ hx).1.fst) (Ioi_mem_nhds (by rw [(Z.far _ hx).2]; linarith : 1-r<(C.chart x).1))
  obtain ⟨U,B,W,hU,hB,hW,hu,hb,hw,hd,hl,he⟩ := open_material_cover S.closed_left S.closed_right
    S.closed_tube S.disjoint_ends isOpen_interior isOpen_interior hO hP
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
  let H' : FullHandleCharts S' g F D :=
    ⟨fun x hx => H.material x hx.2,fun k hk hp x hx => H.regular k hk hp x hx.2,H.bound,
      fun x hx => H.width x hx.2,H.near,H.far,fun x hx => H.near_overlap ⟨hx.1.2,hx.2.2⟩,
      fun x hx => H.far_overlap ⟨hx.1.2,hx.2.2⟩⟩
  refine ⟨⟨C',S',H',rfl,rfl,rfl,rfl,fun _ h => le_of_lt ((interior_subset (s:={x : M | (C.chart x).1<r/3})) (hl ⟨subset_closure h.1.1,subset_closure h.2.1⟩)),
    fun _ h => le_of_lt ((interior_subset (s:={x : M | 1-r<(C.chart x).1})) (he ⟨subset_closure h.1.1,subset_closure h.2.1⟩))⟩,?_⟩
  exact ⟨fun x hx => by
    rcases Z.cover x hx with h|h|h
    · exact Or.inl h
    · exact Or.inr (.inl h)
    · exact Or.inr (.inr ⟨hw hx,h⟩),Z.near,Z.far⟩

theorem refine_material_charts [NormalSpace M] {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V}
    {S : HandlePieces f C} {g : ℝ × V → Ambient d} {F D : Set (Ambient d)}
    (Z : HandleFaces S) (H : FullHandleCharts S g F D) (r : ℝ) (hr : 0<r) :
    Nonempty (RefinedMaterialCharts S g F D r) := by
  obtain ⟨K,_⟩ := refine_material_charts_with_faces Z H r hr
  exact ⟨K⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
