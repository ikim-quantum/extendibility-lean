import ExtendibilityPaper.SectionNine.BridgeManuscriptDeformingBridgesRoundRegion
import ExtendibilityPaper.SectionNine.BridgeStandardHandleEnds

/-! The standard ends of a bridge, and the inward-only variant of Lemma 9.4
from the revised definition of a bridge.

The source of a bridge is, as an unmarked smooth manifold with boundary,
diffeomorphic to a closed round ball with the interiors of two disjoint
round balls in its interior removed. This enters as `HasRoundChart`, or as
a diffeomorphism onto `RoundRegion.Source`. No boundary component of the
round region is distinguished and nothing relates the chart to the two
annuli of the bridge.

The hypotheses at an endpoint are collected in `StandardEnds`. For each of
the two labels there are smooth disks `inner i ⊆ interior (outer i)` and a
compact piece `piece i` of the source on which the immersion is injective
with image the shell `outer i \ interior (inner i)`. The two pieces are
disjoint. The immersion maps a neighborhood in the source of every point of
the piece on the outer sphere into `outer i`, which is equivalent to the
piece being a neighborhood of its outer sphere in the source
(`outerSphere_subset_interior` and `inward_of_mem_interior`). This field
follows from a decomposition of the source into the two pieces and a closed
tube meeting each piece only over its inner sphere, by
`StandardEnds.ofInnerAttachments` in `BridgePhysicalShellEnds`.

The distinguished boundary spheres are not supplied. The outer sphere of an
end is `piece i ∩ f ⁻¹' frontier (outer i)`, and the marked annular end
with its smooth parametrization, its continuous marking and its inward
collar germ is constructed by `shellPieceEnd`.

The statement of Lemma 9.4 itself, with outer boundaries which remain tame
embedded hypersurfaces with two-sided tubes at radius `R`, is
`manuscript_deforming_bridges` in `BridgeManuscriptDeformingBridgesExact`.

The theorems here are a variant with weaker hypothesis and weaker
conclusion. `inward_deforming_bridges` assumes only that the outer disks are
tame regions at `R`, which is a curvature bound and an inward collar, and
nothing about the exterior side of the outer spheres. Its conclusion is a
`FilledOuterConnection`: a diffeomorphism `e` of the sources with boundaries
and labels of the two outer spheres of the first source such that `e` maps
each onto the outer sphere of the same label of the second, and a smooth
path of immersions, tame at `R` at every time, along which each labeled
sphere is embedded onto the frontier of a smooth disk which is a tame region
at `R` and is entered by the inward normal rays of the source, the two disks
at distance at least `δ`. No two-sided tube of the outer spheres is asserted
along the path, so this is not the manuscript's condition that the outer
boundaries remain standard. The sources of the two bridges may be different
types, and `0 ≤ δ` is arbitrary. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame

/-- The two standard annular ends of a bridge, as subsets of its source. -/
structure StandardEnds {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N]
    [ChartedSpace (Ambient (d-1)) N] (f : ImmersedRegion d M N) where
  outer : Bool → SmoothDiskEmbedding d
  inner : Bool → SmoothDiskEmbedding d
  nested : ∀ i, (inner i).image ⊆ interior (outer i).image
  piece : Bool → Set M
  compact : ∀ i, IsCompact (piece i)
  injOn : ∀ i, InjOn f.map (piece i)
  shell : ∀ i, f.map '' piece i = (outer i).image \ interior (inner i).image
  disjoint : Disjoint (piece false) (piece true)
  inward : ∀ i, ∀ x ∈ piece i, f.map x ∈ frontier (outer i).image →
    ∀ᶠ y in 𝓝 x, f.map y ∈ (outer i).image

namespace StandardEnds
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N}

/-- The outer sphere of an end in the source. -/
def outerSphere (A : StandardEnds f) (i : Bool) : Set M :=
  A.piece i ∩ f.map ⁻¹' frontier (A.outer i).image

/-- Each annular piece is a neighborhood in the source of its outer sphere. -/
theorem outerSphere_subset_interior (A : StandardEnds f) (i : Bool) :
    A.outerSphere i ⊆ interior (A.piece i) := by
  rintro x ⟨hx,face⟩
  obtain ⟨U,openU,KU,injU⟩ := exists_open_injective_neighborhood f.map.contMDiff.continuous
    f.isLocallyInjective (A.compact i) (A.injOn i)
  have offInner : f.map x ∉ (A.inner i).image := fun h => face.2 (A.nested i h)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [openU.mem_nhds (KU hx),A.inward i x hx face,
    f.map.contMDiff.continuous.continuousAt.preimage_mem_nhds
      ((A.inner i).isClosed_image.isOpen_compl.mem_nhds offInner)] with y hU hF hG
  have mem : f.map y ∈ f.map '' A.piece i := by
    rw [A.shell i]
    exact ⟨hF,fun h => hG (interior_subset h)⟩
  obtain ⟨z,hz,same⟩ := mem
  exact injU (KU hz) hU same ▸ hz

/-- Conversely, at a point of which a piece filling its shell is a
neighborhood, the immersion maps a neighborhood into the outer disk. So the
clause `inward` says exactly that each piece is a neighborhood of its outer
sphere in the source. -/
theorem inward_of_mem_interior {outer inner : SmoothDiskEmbedding d} {K : Set M}
    (shell : f.map '' K = outer.image \ interior inner.image) {x : M} (hx : x ∈ interior K) :
    ∀ᶠ y in 𝓝 x, f.map y ∈ outer.image := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact (shell.subset (mem_image_of_mem _ hy)).1

/-- The marked annular end of label `i`: the round parametrization of the
shell lifted to the piece. -/
def marked (A : StandardEnds f) (i : Bool) : MarkedAnnularEnd f :=
  shellPieceEnd (A.nested i) (A.compact i) (A.injOn i) (A.shell i).ge

@[simp] theorem marked_outer (A : StandardEnds f) (i : Bool) : (A.marked i).outer = A.outer i :=
  rfl

theorem marked_source (A : StandardEnds f) (i : Bool) : (A.marked i).source = A.piece i :=
  shellPieceEnd_source (A.nested i) (A.compact i) (A.injOn i) (A.shell i).ge
    (fun _ hx => (A.shell i).subset (mem_image_of_mem _ hx))

theorem marked_outerSource (A : StandardEnds f) (i : Bool) :
    (A.marked i).outerSource = A.outerSphere i :=
  shellPieceEnd_outerSource (A.nested i) (A.compact i) (A.injOn i) (A.shell i).ge

theorem marked_apart (A : StandardEnds f) :
    Disjoint (A.marked false).source (A.marked true).source := by
  rw [A.marked_source,A.marked_source]
  exact A.disjoint

theorem marked_near (A : StandardEnds f) (i : Bool) (n : RoundBall.Boundary d) :
    (A.marked i).mark (n,1) ∈ interior (A.marked i).source := by
  rw [A.marked_source]
  apply A.outerSphere_subset_interior i
  rw [←A.marked_outerSource]
  exact ⟨n,rfl⟩

end StandardEnds

section Deformation
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M']
variable {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R δ : ℝ}

/-- The inward-only variant of Lemma 9.4 with unmarked punctured
presentations of the two sources and the standard ends of the two bridges.
No marked annular end is supplied. -/
theorem deforming_bridges_of_presentations (hd : 2 ≤ d) (p : Point b R) (q : Point b' R)
    (P : PuncturedPresentation d M N) (Q : PuncturedPresentation d M' N')
    (A : StandardEnds p.f) (C : StandardEnds q.f)
    (tame : ∀ i, (A.outer i).toImmersedRegion.IsTame R)
    (tame' : ∀ i, (C.outer i).toImmersedRegion.IsTame R)
    (pos : 0 ≤ δ) (gap : ∀ x ∈ (A.outer false).image, ∀ y ∈ (A.outer true).image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (C.outer false).image, ∀ y ∈ (C.outer true).image, δ ≤ dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i) ∧
      (∀ i, e.boundary '' range (labels i) = b'.inclusion ⁻¹' C.outerSphere i) ∧
      FilledOuterConnection labels δ p (e.point q) := by
  obtain ⟨e,labels,start,finish,connection⟩ := unmarked_filled_bridge_deformation hd p q P Q
    A.marked C.marked A.marked_apart C.marked_apart A.marked_near C.marked_near tame tame'
    pos gap gap'
  refine ⟨e,labels,fun i => ?_,fun i => ?_,connection⟩
  · rw [start i,A.marked_outerSource]
  · rw [finish i,C.marked_outerSource]

/-- The inward-only variant of Lemma 9.4. Two bridges with standard ends at
the same radius `R` whose sources are, by unmarked smooth charts, closed
round balls with the interiors of two disjoint round balls removed. If the
two filled balls of each bridge are at distance at least `δ ≥ 0`, there is a
diffeomorphism of the sources matching the labeled outer spheres and a
smooth path of immersions from the first bridge to the second, tame at
radius `R` at every time, along which each labeled outer sphere bounds a
ball which is a tame region at `R` and into which the source points inward,
and the two balls stay at distance at least `δ`. The exterior side of the
outer spheres is neither assumed nor controlled. -/
theorem inward_deforming_bridges (hd : 2 ≤ d) (p : Point b R) (q : Point b' R)
    (round : HasRoundChart d M) (round' : HasRoundChart d M')
    (A : StandardEnds p.f) (C : StandardEnds q.f)
    (tame : ∀ i, (A.outer i).toImmersedRegion.IsTame R)
    (tame' : ∀ i, (C.outer i).toImmersedRegion.IsTame R)
    (pos : 0 ≤ δ) (gap : ∀ x ∈ (A.outer false).image, ∀ y ∈ (A.outer true).image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (C.outer false).image, ∀ y ∈ (C.outer true).image, δ ≤ dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i) ∧
      (∀ i, e.boundary '' range (labels i) = b'.inclusion ⁻¹' C.outerSphere i) ∧
      FilledOuterConnection labels δ p (e.point q) := by
  obtain ⟨P⟩ := round.nonempty_presentation b
  obtain ⟨Q⟩ := round'.nonempty_presentation b'
  exact deforming_bridges_of_presentations hd p q P Q A C tame tame' pos gap gap'

/-- The inward-only variant with the assumption on the sources as stated:
each source is diffeomorphic, as a smooth manifold with boundary, to an actual round region
with arbitrary centers and radii. -/
theorem inward_deforming_bridges_of_diffeomorphs (hd : 2 ≤ d) (p : Point b R)
    (q : Point b' R) (D D' : RoundRegion d)
    (Φ : Diffeomorph (𝓡∂ d) (𝓡∂ d) M D.Source ∞)
    (Φ' : Diffeomorph (𝓡∂ d) (𝓡∂ d) M' D'.Source ∞)
    (A : StandardEnds p.f) (C : StandardEnds q.f)
    (tame : ∀ i, (A.outer i).toImmersedRegion.IsTame R)
    (tame' : ∀ i, (C.outer i).toImmersedRegion.IsTame R)
    (pos : 0 ≤ δ) (gap : ∀ x ∈ (A.outer false).image, ∀ y ∈ (A.outer true).image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (C.outer false).image, ∀ y ∈ (C.outer true).image, δ ≤ dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i) ∧
      (∀ i, e.boundary '' range (labels i) = b'.inclusion ⁻¹' C.outerSphere i) ∧
      FilledOuterConnection labels δ p (e.point q) :=
  inward_deforming_bridges hd p q (D.hasRoundChart_of_diffeomorph Φ)
    (D'.hasRoundChart_of_diffeomorph Φ') A C tame tame' pos gap gap'

/-- The inward-only variant with no condition on the distance of the filled
balls: they may overlap at the endpoints and along the path. -/
theorem inward_deforming_bridges_overlapping (hd : 2 ≤ d) (p : Point b R) (q : Point b' R)
    (round : HasRoundChart d M) (round' : HasRoundChart d M')
    (A : StandardEnds p.f) (C : StandardEnds q.f)
    (tame : ∀ i, (A.outer i).toImmersedRegion.IsTame R)
    (tame' : ∀ i, (C.outer i).toImmersedRegion.IsTame R) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i) = b.inclusion ⁻¹' A.outerSphere i) ∧
      (∀ i, e.boundary '' range (labels i) = b'.inclusion ⁻¹' C.outerSphere i) ∧
      FilledOuterConnection labels 0 p (e.point q) :=
  inward_deforming_bridges hd p q round round' A C tame tame' le_rfl
    (fun _ _ _ _ => dist_nonneg) (fun _ _ _ _ => dist_nonneg)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- What the inward-only deformation asserts at each time, unfolded: the immersion is a
point of the tame parameter space at the radius `R` of the endpoints, and
each labeled outer sphere is embedded onto the frontier of a disk tame at
`R`, entered by the inward normal rays, the two disks at distance at least
`δ`. -/
theorem FilledOuterConnection.slice_spec {labels : Bool → RoundBall.Boundary d → N}
    {p r : Point b R} (h : FilledOuterConnection labels δ p r) :
    ∃ H : ℝ → Point b R, H 0 = p ∧ H 1 = r ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
      ∀ t, (H t).f.IsTame R ∧ ∃ F : Bool → SmoothDiskEmbedding d,
        (∀ i, (F i).toImmersedRegion.IsTame R ∧ Injective ((H t).f.boundaryMap ∘ labels i) ∧
          range ((H t).f.boundaryMap ∘ labels i) = frontier (F i).image ∧
          ∀ z, ∀ᶠ s in 𝓝[>] (0:ℝ),
            (H t).f.boundaryMap (labels i z) - s • (H t).normal.map (labels i z) ∈ (F i).image) ∧
        ∀ x ∈ (F false).image, ∀ y ∈ (F true).image, δ ≤ dist x y := by
  obtain ⟨H,h₀,h₁,smooth,slices⟩ := h
  exact ⟨H,h₀,h₁,smooth,fun t => ⟨(H t).isTame,slices t⟩⟩

end Deformation

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.outerSphere_subset_interior,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.inward_of_mem_interior,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.marked,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.StandardEnds.marked_near,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.deforming_bridges_of_presentations,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.inward_deforming_bridges,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.inward_deforming_bridges_of_diffeomorphs,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.inward_deforming_bridges_overlapping,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.FilledOuterConnection.slice_spec] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.inward_deforming_bridges
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.inward_deforming_bridges_of_diffeomorphs
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.inward_deforming_bridges_overlapping
