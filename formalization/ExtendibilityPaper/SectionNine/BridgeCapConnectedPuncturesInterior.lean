import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected

/-! The interior of a connected manifold with boundary and corners is dense
and connected. The proof uses only charts: near every point the interior
points fill the convex set of interior points of a small ball in the model.
A connected source mapped continuously off the frontier of a set by its
interior points stays on one side of that set. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConnectedPunctures

/-- A subset `D` of a preconnected set `T` is preconnected and dense in `T`
if near every point of `T` it lies in one of its preconnected pieces which
accumulates at that point. -/
theorem isPreconnected_of_local {X : Type*} [TopologicalSpace X] {T D : Set X}
    (hT : IsPreconnected T) (sub : D ⊆ T)
    (loc : ∀ x∈T, ∃ C ⊆ D, IsPreconnected C ∧ x∈closure C ∧ ∃ W∈𝓝 x, W ∩ D ⊆ C) :
    IsPreconnected D ∧ T ⊆ closure D := by
  have dense : T ⊆ closure D := fun x hx => by
    obtain ⟨C,CD,_,mem,_⟩ := loc x hx
    exact closure_mono CD mem
  refine ⟨?_,dense⟩
  intro u v hu hv cover ⟨p,pD,pu⟩ ⟨q,qD,qv⟩
  have all : T ⊆ closure (D ∩ u) ∪ closure (D ∩ v) := by
    intro x hx
    rw [←closure_union,←inter_union_distrib_left,inter_eq_left.mpr cover]
    exact dense hx
  obtain ⟨x,hx,xu,xv⟩ := isPreconnected_closed_iff.mp hT _ _ isClosed_closure
    isClosed_closure all ⟨p,sub pD,subset_closure ⟨pD,pu⟩⟩ ⟨q,sub qD,subset_closure ⟨qD,qv⟩⟩
  obtain ⟨C,CD,conn,_,W,hW,WC⟩ := loc x hx
  obtain ⟨y,yW,yD,yu⟩ := mem_closure_iff_nhds.mp xu W hW
  obtain ⟨z,zW,zD,zv⟩ := mem_closure_iff_nhds.mp xv W hW
  obtain ⟨w,wC,wuv⟩ := conn u v hu hv (CD.trans cover) ⟨y,WC ⟨yW,yD⟩,yu⟩ ⟨z,WC ⟨zW,zD⟩,zv⟩
  exact ⟨w,CD wC,wuv⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞} [IsManifold I n M]

/-- The chart picture of the interior near a point. The interior points
close to `x` lie in a preconnected set of interior points with `x` in its
closure. -/
theorem local_interior (hn : n≠0) (x : M) : ∃ C ⊆ I.interior M, IsPreconnected C ∧
    x∈closure C ∧ ∃ W∈𝓝 x, W ∩ I.interior M ⊆ C := by
  let e := extChartAt I x
  obtain ⟨r,hr,ball_sub⟩ : ∃ r>0, ball (e x) r ∩ range I ⊆ e.target :=
    Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I := I) x)
  let C₀ : Set E := ball (e x) r ∩ interior (range I)
  have sub : C₀ ⊆ e.target := fun z hz => ball_sub ⟨hz.1,interior_subset hz.2⟩
  have subInt : C₀ ⊆ interior e.target :=
    interior_maximal sub (isOpen_ball.inter isOpen_interior)
  have convex : Convex ℝ C₀ := (convex_ball _ _).inter I.convex_range.interior
  have dense : e x∈closure C₀ := by
    have mem : e x∈closure (interior (range I)) := by
      rw [I.convex_range.closure_interior_eq_closure_of_nonempty_interior I.nonempty_interior]
      exact subset_closure (mem_range_self _)
    rw [mem_closure_iff_nhds] at mem ⊢
    intro t ht
    obtain ⟨z,⟨zt,zb⟩,zi⟩ := mem _ (inter_mem ht (ball_mem_nhds _ hr))
    exact ⟨z,zt,zb,zi⟩
  have cont : ContinuousOn e.symm C₀ := (continuousOn_extChartAt_symm (I := I) x).mono sub
  have inside : e.symm '' C₀ ⊆ I.interior M := by
    rintro _ ⟨z,hz,rfl⟩
    have src : e.symm z∈(chartAt H x).source := by
      have := e.map_target (sub hz)
      rwa [extChartAt_source] at this
    apply (I.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H x) src).mpr
    change e (e.symm z)∈interior e.target
    rw [e.right_inv (sub hz)]
    exact subInt hz
  refine ⟨e.symm '' C₀,inside,convex.isPreconnected.image _ cont,?_,
    e.source ∩ e ⁻¹' ball (e x) r,?_,?_⟩
  · have at_x : ContinuousWithinAt e.symm C₀ (e x) :=
      ((continuousOn_extChartAt_symm (I := I) x) (e x) (mem_extChartAt_target (I := I) x)).mono sub
    have := at_x.mem_closure_image dense
    rwa [e.left_inv (mem_extChartAt_source (I := I) x)] at this
  · exact inter_mem (extChartAt_source_mem_nhds (I := I) x)
      ((continuousAt_extChartAt (I := I) x).preimage_mem_nhds (ball_mem_nhds _ hr))
  · rintro y ⟨⟨ys,yb⟩,yi⟩
    have src : y∈(chartAt H x).source := by rwa [extChartAt_source] at ys
    have int := (I.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H x) src).mp yi
    exact ⟨e y,⟨yb,interior_mono (extChartAt_target_subset_range (I := I) x) int⟩,e.left_inv ys⟩

/-- The interior of a manifold with boundary and corners is dense. -/
theorem dense_interior (hn : n≠0) : Dense (I.interior M) := fun x => by
  obtain ⟨C,sub,_,mem,_⟩ := local_interior (I := I) hn x
  exact closure_mono sub mem

/-- In each connected component of a manifold with boundary and corners
the interior points form a preconnected set which is dense in the
component. -/
theorem component_interior (hn : n≠0) (x₀ : M) :
    IsPreconnected (connectedComponent x₀ ∩ I.interior M) ∧
      connectedComponent x₀ ⊆ closure (connectedComponent x₀ ∩ I.interior M) := by
  refine isPreconnected_of_local isPreconnected_connectedComponent inter_subset_left fun x hx => ?_
  obtain ⟨C,sub,conn,mem,W,hW,WC⟩ := local_interior (I := I) hn x
  have joined : IsPreconnected (insert x C) :=
    conn.subset_closure (subset_insert x C) (insert_subset mem subset_closure)
  have inside : C ⊆ connectedComponent x₀ := by
    rw [connectedComponent_eq hx]
    exact (subset_insert x C).trans (joined.subset_connectedComponent (mem_insert x C))
  exact ⟨C,subset_inter inside sub,conn,mem,W,hW,(inter_subset_inter_right W inter_subset_right).trans WC⟩

/-- The interior of a connected manifold with boundary and corners is
connected. -/
theorem isPreconnected_interior [PreconnectedSpace M] (hn : n≠0) :
    IsPreconnected (I.interior M) := by
  by_cases empty : IsEmpty M
  · exact (Set.subsingleton_of_subsingleton (s := I.interior M)).isPreconnected
  · obtain ⟨x⟩ := not_isEmpty_iff.mp empty
    have := (component_interior (I := I) hn x).1
    rwa [PreconnectedSpace.connectedComponent_eq_univ,univ_inter] at this

/-- Removing part of the boundary of a connected manifold keeps it
connected. -/
theorem isPreconnected_compl_of_subset_boundary [PreconnectedSpace M] (hn : n≠0) {A : Set M}
    (hA : A ⊆ I.boundary M) : IsPreconnected Aᶜ := by
  apply (isPreconnected_interior (I := I) (M := M) hn).subset_closure
  · rw [←I.compl_boundary]
    exact compl_subset_compl.mpr hA
  · rw [(dense_interior (I := I) (M := M) hn).closure_eq]
    exact subset_univ _

/-- A continuous image of a set with a dense preconnected subset whose
image misses the frontier of `K` lies on one side of `K`. -/
theorem image_subset_closure_or_compl_interior {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {T D : Set X} (dense : T ⊆ closure D) (conn : IsPreconnected D)
    {h : X → Y} (ch : Continuous h) {K : Set Y} (off : ∀ x∈D, h x∉frontier K) :
    h '' T ⊆ closure K ∨ h '' T ⊆ (interior K)ᶜ := by
  have cover : h '' D ⊆ interior K ∪ (closure K)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases c : h x∈closure K
    · exact Or.inl (by_contra fun ni => off x hx ⟨c,ni⟩)
    · exact Or.inr c
  have disj : Disjoint (interior K) (closure K)ᶜ :=
    disjoint_compl_right.mono_left interior_subset_closure
  have all : h '' T ⊆ closure (h '' D) :=
    (image_mono dense).trans (image_closure_subset_closure_image ch)
  rcases (conn.image h ch.continuousOn).subset_or_subset isOpen_interior
    isClosed_closure.isOpen_compl disj cover with left|right
  · exact Or.inl (all.trans (closure_mono (left.trans interior_subset)))
  · refine Or.inr (all.trans ?_)
    rw [←closure_compl]
    exact closure_mono (right.trans (compl_subset_compl.mpr subset_closure))

/-- An injective continuous map of a manifold whose boundary covers the
frontier of `K` sends each connected component to one side of `K`. -/
theorem component_one_side (hn : n≠0) {Y : Type*} [TopologicalSpace Y]
    {h : M → Y} (ch : Continuous h) (ih : Injective h) {K : Set Y}
    (face : frontier K ⊆ h '' I.boundary M) (x : M) :
    h '' connectedComponent x ⊆ closure K ∨ h '' connectedComponent x ⊆ (interior K)ᶜ :=
  image_subset_closure_or_compl_interior (component_interior (I := I) hn x).2
    (component_interior (I := I) hn x).1 ch fun y hy hit => by
      obtain ⟨z,hz,eq⟩ := face hit
      exact disjoint_left.mp (I.disjoint_interior_boundary (M := M)) hy.2 (ih eq ▸ hz)

/-- A point of a component mapped outside the closure of `K` forces the
whole component to avoid the interior of `K`. -/
theorem component_avoids_interior (hn : n≠0) {Y : Type*} [TopologicalSpace Y]
    {h : M → Y} (ch : Continuous h) (ih : Injective h) {K : Set Y}
    (face : frontier K ⊆ h '' I.boundary M) {x y : M} (hy : y∈connectedComponent x)
    (out : h y∉closure K) : h x∉interior K := by
  rcases component_one_side (I := I) hn ch ih face x with left|right
  · exact (out (left (mem_image_of_mem h hy))).elim
  · exact right (mem_image_of_mem h mem_connectedComponent)

/-- For a connected manifold, a point of the image outside the closure of
`K` forces the whole image to avoid the interior of `K`. -/
theorem range_avoids_interior [PreconnectedSpace M] (hn : n≠0) {Y : Type*} [TopologicalSpace Y]
    {h : M → Y} (ch : Continuous h) (ih : Injective h) {K : Set Y}
    (face : frontier K ⊆ h '' I.boundary M) {y : M} (out : h y∉closure K) (x : M) :
    h x∉interior K :=
  component_avoids_interior (I := I) hn ch ih face
    (PreconnectedSpace.connectedComponent_eq_univ x ▸ mem_univ y) out

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConnectedPunctures
