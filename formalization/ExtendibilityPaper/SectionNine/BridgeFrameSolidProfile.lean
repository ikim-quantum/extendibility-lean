import ExtendibilityPaper.SectionNine.BridgeFrameIntrinsicStandard

/-! Numerical shape conditions on the common material tube. A solid collar
of the axial segment suffices, with the body dense up to its two faces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

structure SolidProfile (P : MaterialTubeProfile) (V : Type*) [NormedAddCommGroup V] : Prop where
  radial : P.filledSections
  core : ∃ r : ℝ, 0<r ∧
    (∀ s∈Icc (0:ℝ) 1, ∀ t∈Ico (0:ℝ) r, (s,t)∈P.crossSection) ∧
    (∀ t∈Ico (0:ℝ) r, (0,t)∈P.nearFace) ∧ (∀ t∈Ico (0:ℝ) r, (1,t)∈P.farFace)
  dense : radialMaterialSet (V:=V) P.crossSection⊆closure (radialMaterialSet P.crossSection ∩ Prod.fst ⁻¹' Ioo (0:ℝ) 1)

variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} {a b : MarkedAnnularEnd f} {profile : MaterialTubeProfile}

theorem restrict_neck_to_body (B : MaterialBridgeChart a b profile V) (H : SolidProfile profile V) :
    ∃ D : MaterialBridgeChart a b profile V, D.charts.neck⊆D.pieces.tube := by
  let C := B.charts
  let S := B.pieces
  let O := C.neck ∩ (S.left ∪ S.right)ᶜ
  have ho : IsOpen O := C.open_neck.inter (S.closed_left.union S.closed_right).isOpen_compl
  have tube : O⊆S.tube := by
    intro x hx; rcases S.cover x with h|h|h
    · exact False.elim (hx.2 (.inl h))
    · exact False.elim (hx.2 (.inr h))
    · exact h
  have dense : S.tube⊆closure (S.tube∩O) := by
    let Y := C.chart '' (S.tube∩closure (S.tube∩O))
    have hc : IsClosed Y := ((S.closed_tube.inter isClosed_closure).isCompact.image_of_continuousOn
      (S.continuous_tube.mono inter_subset_left)).isClosed
    have hd : radialMaterialSet profile.crossSection ∩ Prod.fst ⁻¹' Ioo (0:ℝ) 1⊆Y := by
      rintro z ⟨hz,hs⟩
      rw [←B.tube_shape] at hz
      obtain ⟨x,hx,rfl⟩ := hz
      have nl : x∉S.left := fun hl => (ne_of_gt hs.1) (B.faces.near _ ⟨hl,hx⟩).2
      have nr : x∉S.right := fun hr => (ne_of_lt hs.2) (B.faces.far _ ⟨hr,hx⟩).2
      have neck : x∈C.neck := ((B.faces.cover x hx).resolve_left nl).resolve_left nr
      exact ⟨x,⟨hx,subset_closure ⟨hx,neck,fun h => h.elim nl nr⟩⟩,rfl⟩
    intro x hx
    obtain ⟨z,hz,he⟩ := (H.dense.trans (closure_minimal hd hc)) (B.tube_shape ▸ mem_image_of_mem C.chart hx)
    exact (S.tube_chart hz.1 hx he) ▸ hz.2
  have cov (x : M) : x∈C.left ∨ x∈C.right ∨ x∈O := by
    by_cases hl : x∈S.left
    · exact .inl (S.in_left hl)
    by_cases hr : x∈S.right
    · exact .inr (.inl (S.in_right hr))
    rcases C.cover x with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h,fun h => h.elim hl hr⟩)
  let C' : HandleCharts (d:=d) M V := ⟨C.left,C.right,O,C.open_left,C.open_right,ho,C.disjoint,cov,C.chart,
    C.smooth_chart.mono inter_subset_left,fun x hx => C.regular_chart x hx.1⟩
  let S' : HandlePieces f C' := { S with dense_neck := dense }
  let Z : HandleFaces S' := ⟨fun x hx => by
    rcases B.faces.cover x hx with hl|hr|hn
    · exact .inl hl
    · exact .inr (.inl hr)
    · by_cases h : x∈S.left∪S.right
      · exact h.elim Or.inl (fun y => .inr (.inl y))
      · exact .inr (.inr ⟨hn,h⟩),B.faces.near,B.faces.far⟩
  let W := B.full
  let W' : FullHandleCharts S' B.tubeMap a.outer.image b.outer.image :=
    ⟨fun x hx => W.material _ hx.1,fun k hk hp x hx => W.regular k hk hp x hx.1,W.bound,
      fun x hx => W.width _ hx.1,W.near,W.far,fun x hx => W.near_overlap ⟨hx.1,hx.2.1⟩,fun x hx => W.far_overlap ⟨hx.1,hx.2.1⟩⟩
  exact ⟨⟨B.nearPoint,B.farPoint,B.tubeMap,B.germs,C',S',B.near_source,B.far_source,Z,W',B.tube_shape,B.near_shape,B.far_shape⟩,tube⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
