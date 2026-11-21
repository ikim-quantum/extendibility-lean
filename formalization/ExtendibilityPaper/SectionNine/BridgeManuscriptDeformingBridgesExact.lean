import ExtendibilityPaper.SectionNine.BridgePhysicalShellEnds
import ExtendibilityPaper.SectionNine.BridgeAnnularFillingTube
import ExtendibilityPaper.SectionNine.BridgeUnmarkedDeformation

/-! Lemma 9.4 (deforming bridges) as stated, with two-sided tameness of the
outer boundaries.

Section 5 of the manuscript requires of a tame embedding at radius `R` that
the two-sided normal map `(x,t) ↦ f x + t n x` of its boundary is injective
on `N × (-R,R)`. This is `IsTameEmbedding`. A standard annulus of a bridge
is one which the immersion embeds as a tame annulus, so the embedded
convention applies to it: the hypothesis on each annulus is an embedded
region `ann i` with range the shell `outer i \ interior (inner i)` which is
a tame embedding at `R`.

The outer sphere of the shell is part of the boundary of the embedded
annulus, since no neighborhood of a point of it lies in the outer disk. The
restriction of the two-sided normal map of the annulus to that sphere is
the two-sided normal map of the outer disk. So the outer disk has a
two-sided tube at `R`: `IsTameEmbedding.tameBoundary_of_shell`, by
`filling_tube_of_boundary_subset`. The curvature bound of the outer sphere
in its own parameter is taken from the tame filling.

`manuscript_deforming_bridges` is the lemma. Its conclusion is a
`StandardConnection`: at every time the immersion is tame at the radius `R`
of the endpoints, each labeled outer sphere is embedded onto the frontier of
a smooth disk with curvature bound and injective two-sided normal map at
`R`, the inward normal rays of the source enter that disk, and the two disks
are at distance at least `δ`, for any `δ ≥ 0` satisfied at the endpoints.
This is the manuscript's condition that the outer boundaries remain standard
(tame embedded hypersurfaces bounding balls which contain the image of a
neighborhood of the boundary).

`manuscript_deforming_bridges_of_decomposition` states the same with every
hypothesis explicit. The source is given with its two annular pieces and a
closed tube which cover it, the tube meeting each annular piece only in
points mapped to the inner sphere. No structure hides an input.

The variant in `BridgeManuscriptDeformingBridges` assumes only that the
outer disks are tame regions, which is an inward collar, and concludes only
the inward condition along the path. It is not the statement of the lemma.
`StandardConnection.filledOuterConnection` shows that the conclusion here
contains it. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame WorkingCollar

section Embedded
variable {d : ℕ} [NeZero d] {Ma Na : Type*} [TopologicalSpace Ma]
  [ChartedSpace (EuclideanHalfSpace d) Ma] [TopologicalSpace Na]
  [ChartedSpace (Ambient (d-1)) Na] {R : ℝ}

/-- A tame embedding at radius `R` in the sense of Section 5: the region is
embedded, its boundary has the curvature bound, and the two-sided normal map
of the boundary is injective on `N × (-R,R)`. -/
def IsTameEmbedding (a : ImmersedRegion d Ma Na) (R : ℝ) : Prop :=
  0 < R ∧ Injective a.map ∧ ∃ ν : a.UnitNormal, a.CurvatureBound ν R ∧
    InjOn (normalTube a ν) (univ ×ˢ Ioo (-R) R)

/-- The outer sphere of an embedded tame shell is a tame embedded
hypersurface at the same radius. The shell lies in the disk `F` and contains
its frontier, and `F` is a tame region. The two-sided tube is the
restriction of the tube of the shell. -/
theorem IsTameEmbedding.tameBoundary_of_shell [CompactSpace Na] {a : ImmersedRegion d Ma Na}
    (emb : IsTameEmbedding a R) {F : SmoothDiskEmbedding d}
    (tame : F.toImmersedRegion.IsTame R) (lower : frontier F.image ⊆ range a.map)
    (upper : range a.map ⊆ F.image) : F.IsTameBoundary R := by
  obtain ⟨-,-,ν,-,tube⟩ := emb
  refine filling_tube_of_boundary_subset a ν tube F tame ?_
  rintro _ ⟨n,rfl⟩
  have front : F.boundaryMap n ∈ frontier F.image := by
    rw [←F.boundaryMap_range_eq_frontier]
    exact ⟨n,rfl⟩
  obtain ⟨x,hx⟩ := lower front
  by_contra notBoundary
  have interiorPoint : x ∉ range a.boundary.inclusion := fun ⟨k,hk⟩ =>
    notBoundary ⟨k,(congrArg a.map hk).trans hx⟩
  obtain ⟨s,g,op,mem,-,sec,-⟩ := a.exists_local_section_of_interior x interiorPoint
  have inside : a.map x ∈ interior F.image :=
    mem_interior.mpr ⟨s,fun y hy => upper ⟨g y,sec y hy⟩,op,mem⟩
  rw [hx] at inside
  exact front.2 inside

end Embedded

section Deformation
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M']
variable {Ma Na : Type*} [TopologicalSpace Ma] [ChartedSpace (EuclideanHalfSpace d) Ma]
  [TopologicalSpace Na] [ChartedSpace (Ambient (d-1)) Na] [CompactSpace Na]
variable {Ma' Na' : Type*} [TopologicalSpace Ma'] [ChartedSpace (EuclideanHalfSpace d) Ma']
  [TopologicalSpace Na'] [ChartedSpace (Ambient (d-1)) Na'] [CompactSpace Na']
variable {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R δ : ℝ}

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- The frontier of the outer disk lies in the shell. -/
theorem StandardEnds.frontier_outer_subset_shell {f : ImmersedRegion d M N} (A : StandardEnds f)
    (i : Bool) :
    frontier (A.outer i).image ⊆ (A.outer i).image \ interior (A.inner i).image :=
  fun _ hy => ⟨(A.outer i).isClosed_image.frontier_subset hy,
    fun hin => hy.2 (A.nested i (interior_subset hin))⟩

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- What a standard connection asserts at each time, unfolded. The immersion
is a point of the tame parameter space at the radius `R` of the endpoints.
Each labeled outer sphere is embedded onto the frontier of a disk whose
boundary is a tame embedded hypersurface at `R`, with injective two-sided
normal map, and the inward normal rays enter the disk. The two disks are at
distance at least `δ`. -/
theorem StandardConnection.slice_spec {labels : Bool → RoundBall.Boundary d → N}
    {p r : Point b R} (h : StandardConnection labels δ p r) :
    ∃ H : ℝ → Point b R, H 0 = p ∧ H 1 = r ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
      ∀ t, (H t).f.IsTame R ∧ ∃ F : Bool → SmoothDiskEmbedding d,
        (∀ i, (0 < R ∧ ∃ μ : (F i).toImmersedRegion.UnitNormal,
            (F i).toImmersedRegion.CurvatureBound μ R ∧
            InjOn (normalTube (F i).toImmersedRegion μ) (univ ×ˢ Ioo (-R) R)) ∧
          Injective ((H t).f.boundaryMap ∘ labels i) ∧
          range ((H t).f.boundaryMap ∘ labels i) = frontier (F i).image ∧
          ∀ z, ∀ᶠ s in 𝓝[>] (0:ℝ),
            (H t).f.boundaryMap (labels i z) - s • (H t).normal.map (labels i z) ∈ (F i).image) ∧
        ∀ x ∈ (F false).image, ∀ y ∈ (F true).image, δ ≤ dist x y := by
  obtain ⟨H,h₀,h₁,smooth,slices⟩ := h
  exact ⟨H,h₀,h₁,smooth,fun t => ⟨(H t).isTame,slices t⟩⟩

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- A standard connection is in particular a connection with the inward
condition alone. -/
theorem StandardConnection.filledOuterConnection {labels : Bool → RoundBall.Boundary d → N}
    {p r : Point b R} (h : StandardConnection labels δ p r) :
    FilledOuterConnection labels δ p r := by
  obtain ⟨H,h₀,h₁,smooth,slices⟩ := h
  exact ⟨H,h₀,h₁,smooth,fun t => (slices t).filled⟩

/-- Lemma 9.4 with the two-sided tubes of the outer spheres given directly:
each outer disk is bounded by a tame embedded hypersurface at radius `R`. -/
theorem deforming_bridges_of_tame_outer_spheres (hd : 2 ≤ d) (p : Point b R) (q : Point b' R)
    (round : HasRoundChart d M) (round' : HasRoundChart d M')
    (A : StandardEnds p.f) (C : StandardEnds q.f)
    (tame : ∀ i, (A.outer i).IsTameBoundary R) (tame' : ∀ i, (C.outer i).IsTameBoundary R)
    (pos : 0 ≤ δ) (gap : ∀ x ∈ (A.outer false).image, ∀ y ∈ (A.outer true).image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (C.outer false).image, ∀ y ∈ (C.outer true).image, δ ≤ dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i) ∧
      (∀ i, e.boundary '' range (labels i) = b'.inclusion ⁻¹' C.outerSphere i) ∧
      StandardConnection labels δ p (e.point q) := by
  obtain ⟨P⟩ := round.nonempty_presentation b
  obtain ⟨Q⟩ := round'.nonempty_presentation b'
  obtain ⟨e,labels,start,finish,connection⟩ := unmarked_bridge_deformation hd p q P Q
    A.marked C.marked A.marked_apart C.marked_apart A.marked_near C.marked_near tame tame'
    pos gap gap'
  refine ⟨e,labels,fun i => ?_,fun i => ?_,connection⟩
  · rw [start i,A.marked_outerSource]
  · rw [finish i,C.marked_outerSource]

/-- **Lemma 9.4 (deforming bridges).** Two standard tame bridges at the same
radius `R`. Each source is, by an unmarked smooth chart, a closed round ball
with the interiors of two disjoint round balls removed. Each annulus is
embedded as a tame annulus in the sense of Section 5: `ann i` is an embedded
region whose range is the shell and whose two-sided normal map is injective
at radius `R`. The outer disks are tame regions at `R`. If the two outer
disks of each bridge are at distance at least `δ ≥ 0`, there is a
diffeomorphism of the sources with labels of the outer spheres of the first
source, which it maps onto the outer spheres of the same labels of the
second, and a smooth path of immersions tame at `R` from the first bridge to
the second along which the outer boundaries remain standard at `R`,
two-sided, and the two balls stay at distance at least `δ`. -/
theorem manuscript_deforming_bridges (hd : 2 ≤ d) (p : Point b R) (q : Point b' R)
    (round : HasRoundChart d M) (round' : HasRoundChart d M')
    (A : StandardEnds p.f) (C : StandardEnds q.f)
    (ann : Bool → ImmersedRegion d Ma Na) (ann' : Bool → ImmersedRegion d Ma' Na')
    (annRange : ∀ i, range (ann i).map = (A.outer i).image \ interior (A.inner i).image)
    (annRange' : ∀ i, range (ann' i).map = (C.outer i).image \ interior (C.inner i).image)
    (annTame : ∀ i, IsTameEmbedding (ann i) R) (annTame' : ∀ i, IsTameEmbedding (ann' i) R)
    (fill : ∀ i, (A.outer i).toImmersedRegion.IsTame R)
    (fill' : ∀ i, (C.outer i).toImmersedRegion.IsTame R)
    (pos : 0 ≤ δ) (gap : ∀ x ∈ (A.outer false).image, ∀ y ∈ (A.outer true).image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (C.outer false).image, ∀ y ∈ (C.outer true).image, δ ≤ dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i) ∧
      (∀ i, e.boundary '' range (labels i) = b'.inclusion ⁻¹' C.outerSphere i) ∧
      StandardConnection labels δ p (e.point q) := by
  refine deforming_bridges_of_tame_outer_spheres hd p q round round' A C (fun i => ?_)
    (fun i => ?_) pos gap gap'
  · refine (annTame i).tameBoundary_of_shell (fill i) ?_ ?_
    · rw [annRange i]
      exact A.frontier_outer_subset_shell i
    · rw [annRange i]
      exact sdiff_subset
  · refine (annTame' i).tameBoundary_of_shell (fill' i) ?_ ?_
    · rw [annRange' i]
      exact C.frontier_outer_subset_shell i
    · rw [annRange' i]
      exact sdiff_subset

/-- Lemma 9.4 with the assumption on the sources as stated: each source is
diffeomorphic, as a smooth manifold with boundary, to an actual round region
with arbitrary centers and radii. -/
theorem manuscript_deforming_bridges_of_diffeomorphs (hd : 2 ≤ d) (p : Point b R)
    (q : Point b' R) (D D' : RoundRegion d)
    (Φ : Diffeomorph (𝓡∂ d) (𝓡∂ d) M D.Source ∞)
    (Φ' : Diffeomorph (𝓡∂ d) (𝓡∂ d) M' D'.Source ∞)
    (A : StandardEnds p.f) (C : StandardEnds q.f)
    (ann : Bool → ImmersedRegion d Ma Na) (ann' : Bool → ImmersedRegion d Ma' Na')
    (annRange : ∀ i, range (ann i).map = (A.outer i).image \ interior (A.inner i).image)
    (annRange' : ∀ i, range (ann' i).map = (C.outer i).image \ interior (C.inner i).image)
    (annTame : ∀ i, IsTameEmbedding (ann i) R) (annTame' : ∀ i, IsTameEmbedding (ann' i) R)
    (fill : ∀ i, (A.outer i).toImmersedRegion.IsTame R)
    (fill' : ∀ i, (C.outer i).toImmersedRegion.IsTame R)
    (pos : 0 ≤ δ) (gap : ∀ x ∈ (A.outer false).image, ∀ y ∈ (A.outer true).image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (C.outer false).image, ∀ y ∈ (C.outer true).image, δ ≤ dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i) ∧
      (∀ i, e.boundary '' range (labels i) = b'.inclusion ⁻¹' C.outerSphere i) ∧
      StandardConnection labels δ p (e.point q) :=
  manuscript_deforming_bridges hd p q (D.hasRoundChart_of_diffeomorph Φ)
    (D'.hasRoundChart_of_diffeomorph Φ') A C ann ann' annRange annRange' annTame annTame'
    fill fill' pos gap gap'

/-- The first statement of Lemma 9.4, with no condition on the distance of
the two filled balls. They may overlap at the endpoints and along the path. -/
theorem manuscript_deforming_bridges_overlapping (hd : 2 ≤ d) (p : Point b R) (q : Point b' R)
    (round : HasRoundChart d M) (round' : HasRoundChart d M')
    (A : StandardEnds p.f) (C : StandardEnds q.f)
    (ann : Bool → ImmersedRegion d Ma Na) (ann' : Bool → ImmersedRegion d Ma' Na')
    (annRange : ∀ i, range (ann i).map = (A.outer i).image \ interior (A.inner i).image)
    (annRange' : ∀ i, range (ann' i).map = (C.outer i).image \ interior (C.inner i).image)
    (annTame : ∀ i, IsTameEmbedding (ann i) R) (annTame' : ∀ i, IsTameEmbedding (ann' i) R)
    (fill : ∀ i, (A.outer i).toImmersedRegion.IsTame R)
    (fill' : ∀ i, (C.outer i).toImmersedRegion.IsTame R) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i) ∧
      (∀ i, e.boundary '' range (labels i) = b'.inclusion ⁻¹' C.outerSphere i) ∧
      StandardConnection labels 0 p (e.point q) :=
  manuscript_deforming_bridges hd p q round round' A C ann ann' annRange annRange' annTame
    annTame' fill fill' le_rfl (fun _ _ _ _ => dist_nonneg) (fun _ _ _ _ => dist_nonneg)

/-- **Lemma 9.4 with every hypothesis explicit.** For each of the two bridges:

* `round`: the source has an unmarked round chart;
* `outer`, `inner`, `nested`: the disks `I_i ⊆ interior F_i`;
* `piece`, `compact`, `inj`, `shell`, `apart`: two disjoint compact annular
  pieces of the source, embedded by the immersion onto the shells;
* `tube`, `closed`, `cover`, `seam`: a closed tube which with the two pieces
  covers the source and meets each piece only in points mapped to the inner
  sphere;
* `ann`, `annRange`, `annTame`: each shell is the range of a tame embedding
  at `R`, two-sided;
* `fill`: each outer disk is a tame region at `R`;
* `gap`: the two outer disks are at distance at least `δ`.

The outer sphere of label `i` is `piece i ∩ f ⁻¹' frontier (outer i)`. -/
theorem manuscript_deforming_bridges_of_decomposition (hd : 2 ≤ d) (p : Point b R)
    (q : Point b' R) (round : HasRoundChart d M) (round' : HasRoundChart d M')
    (outer inner : Bool → SmoothDiskEmbedding d)
    (nested : ∀ i, (inner i).image ⊆ interior (outer i).image)
    (piece : Bool → Set M) (compact : ∀ i, IsCompact (piece i))
    (inj : ∀ i, InjOn p.f.map (piece i))
    (shell : ∀ i, p.f.map '' piece i = (outer i).image \ interior (inner i).image)
    (apart : Disjoint (piece false) (piece true)) (tube : Set M) (closed : IsClosed tube)
    (cover : ∀ x, x ∈ piece false ∪ piece true ∪ tube)
    (seam : ∀ i, MapsTo p.f.map (piece i ∩ tube) (frontier (inner i).image))
    (ann : Bool → ImmersedRegion d Ma Na)
    (annRange : ∀ i, range (ann i).map = (outer i).image \ interior (inner i).image)
    (annTame : ∀ i, IsTameEmbedding (ann i) R)
    (fill : ∀ i, (outer i).toImmersedRegion.IsTame R)
    (outer' inner' : Bool → SmoothDiskEmbedding d)
    (nested' : ∀ i, (inner' i).image ⊆ interior (outer' i).image)
    (piece' : Bool → Set M') (compact' : ∀ i, IsCompact (piece' i))
    (inj' : ∀ i, InjOn q.f.map (piece' i))
    (shell' : ∀ i, q.f.map '' piece' i = (outer' i).image \ interior (inner' i).image)
    (apart' : Disjoint (piece' false) (piece' true)) (tube' : Set M') (closed' : IsClosed tube')
    (cover' : ∀ x, x ∈ piece' false ∪ piece' true ∪ tube')
    (seam' : ∀ i, MapsTo q.f.map (piece' i ∩ tube') (frontier (inner' i).image))
    (ann' : Bool → ImmersedRegion d Ma' Na')
    (annRange' : ∀ i, range (ann' i).map = (outer' i).image \ interior (inner' i).image)
    (annTame' : ∀ i, IsTameEmbedding (ann' i) R)
    (fill' : ∀ i, (outer' i).toImmersedRegion.IsTame R)
    (pos : 0 ≤ δ) (gap : ∀ x ∈ (outer false).image, ∀ y ∈ (outer true).image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (outer' false).image, ∀ y ∈ (outer' true).image, δ ≤ dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) =
        b.inclusion ⁻¹' (piece i ∩ p.f.map ⁻¹' frontier (outer i).image)) ∧
      (∀ i, e.boundary '' range (labels i) =
        b'.inclusion ⁻¹' (piece' i ∩ q.f.map ⁻¹' frontier (outer' i).image)) ∧
      StandardConnection labels δ p (e.point q) :=
  manuscript_deforming_bridges hd p q round round'
    (StandardEnds.ofInnerAttachments outer inner nested piece compact inj shell apart tube
      closed cover seam)
    (StandardEnds.ofInnerAttachments outer' inner' nested' piece' compact' inj' shell' apart'
      tube' closed' cover' seam')
    ann ann' annRange annRange' annTame annTame' fill fill' pos gap gap'

end Deformation

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.IsTameEmbedding.tameBoundary_of_shell,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardConnection.slice_spec,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardConnection.filledOuterConnection,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.deforming_bridges_of_tame_outer_spheres,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_deforming_bridges,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_deforming_bridges_of_diffeomorphs,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_deforming_bridges_overlapping,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_deforming_bridges_of_decomposition] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_deforming_bridges
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_deforming_bridges_of_diffeomorphs
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_deforming_bridges_overlapping
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.manuscript_deforming_bridges_of_decomposition
