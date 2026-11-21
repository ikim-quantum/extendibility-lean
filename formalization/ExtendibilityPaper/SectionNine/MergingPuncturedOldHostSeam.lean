import ExtendibilityPaper.SectionNine.MergingPuncturedOldHostLabels
import ExtendibilityPaper.SectionEight.GluedAtlasTameness

/-! # The seam between a bridge and the old host

The bridge side enters only through its two labeled ends: an immersed region
with open boundary labels parametrized by `(O j).boundaryMap` whose material
lies in `O j` near the labels. No model of the bridge source is used.

On matching sphere parameters the two parents have the same boundary point
and opposite normals. Their inward collars are the two halves of the normal
tube of `O j`: depth `t` on the bridge is signed height `-t`, and depth `t` on
the host is signed height `t`. The seam parameter space is two spheres, and
both marks are open embeddings. These are the inputs of the smooth gluing of
Section 8 and of the attachment theorem, and the glued region of Lemma 8.5 is
tame at the common radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost
open ExtendibilityPaper.Geometry MaterialCollar ImmersedHalfSpaceAtlas ReverseActualArmSource
  ImmersedRegion

theorem pair_injective {X Y : Type*} (g : Bool → X → Y) (inj : ∀ j, Injective (g j))
    (dis : Disjoint (range (g false)) (range (g true))) :
    Injective (fun z : Bool × X => g z.1 z.2) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ h
  have h' : g j x=g k y := h
  cases j <;> cases k
  · rw [inj false h']
  · exact (disjoint_left.mp dis ⟨x,rfl⟩ ⟨y,h'.symm⟩).elim
  · exact (disjoint_left.mp dis ⟨y,rfl⟩ ⟨x,h'⟩).elim
  · rw [inj true h']

/-- Two labels with disjoint ranges as one embedding of two copies. -/
def labelMark {X Y : Type*} (g : Bool → X → Y) (inj : ∀ j, Injective (g j))
    (dis : Disjoint (range (g false)) (range (g true))) : Bool × X ↪ Y :=
  ⟨fun z => g z.1 z.2,pair_injective g inj dis⟩

theorem labelMark_isOpenEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : Bool → X → Y) (emb : ∀ j, IsOpenEmbedding (g j))
    (dis : Disjoint (range (g false)) (range (g true))) :
    IsOpenEmbedding (labelMark g (fun j => (emb j).injective) dis) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.mpr fun j => (emb j).continuous)
    (labelMark g (fun j => (emb j).injective) dis).injective ?_
  intro U hU
  have eq : (labelMark g (fun j => (emb j).injective) dis) '' U=
      ⋃ j, g j '' (Prod.mk j ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨⟨j,x⟩,hz,rfl⟩
      exact mem_iUnion.mpr ⟨j,x,hz,rfl⟩
    · intro hy
      obtain ⟨j,x,hx,rfl⟩ := mem_iUnion.mp hy
      exact ⟨(j,x),hx,rfl⟩
  rw [eq]
  exact isOpen_iUnion fun j =>
    (emb j).isOpenMap _ (hU.preimage (continuous_const.prodMk continuous_id))

variable {d : ℕ} [NeZero d]

/-- The two labeled ends of a bridge, as seen by the host: open boundary
labels with the sphere parameters of the physical disks, the material being
inside the disk near each label. -/
structure EndLabels {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
    [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S] (f : ImmersedRegion d M S)
    (O : Bool → SmoothDiskEmbedding d) where
  lab : Bool → RoundBall.Boundary d → S
  emb : ∀ j, IsOpenEmbedding (lab j)
  mark : ∀ j x, f.boundaryMap (lab j x)=(O j).boundaryMap x
  side : ∀ j x, ∀ᶠ p in 𝓝 (f.boundary.inclusion (lab j x)), f.map p ∈ (O j).image

/-- The physical outer labels of a material quotient are end labels. -/
theorem endLabels_of_physical {X : Type*} [TopologicalSpace X] {phys : X → Ambient d}
    (AQ : AtlasData phys) {O : Bool → SmoothDiskEmbedding d} {occ : Set X}
    (labels : PhysicalOuterLabels AQ O occ) :
    letI := AQ.chartedSpace
    letI := AQ.boundaryChartedSpace
    ∃ E : EndLabels AQ.immersedRegion O, ∀ j x, (E.lab j x).val ∈ occ := by
  letI := AQ.chartedSpace
  letI := AQ.boundaryChartedSpace
  obtain ⟨label,emb,mark,onOcc,side,_⟩ := labels
  exact ⟨⟨label,fun j => (emb j).1,mark,side⟩,onOcc⟩

section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S] {f : ImmersedRegion d M S}
  {O : Bool → SmoothDiskEmbedding d} {c : Ambient d} {L R δ : ℝ}

namespace EndLabels

theorem face (E : EndLabels f O) (j : Bool) :
    range (f.boundaryMap ∘ E.lab j)=frontier (O j).image := by
  have eq : f.boundaryMap ∘ E.lab j=(O j).boundaryMap := funext (E.mark j)
  rw [eq,(O j).boundaryMap_range_eq_frontier]

theorem disjoint (E : EndLabels f O) (P : Placement O c L R δ) :
    Disjoint (range (E.lab false)) (range (E.lab true)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have eq : (O true).boundaryMap y=(O false).boundaryMap x := by
    rw [←E.mark,←E.mark,hy]
  exact P.disjoint_images ((O false).boundary_subset_image (mem_range_self x))
    (eq ▸ (O true).boundary_subset_image (mem_range_self y))

/-- The bridge mark of the seam: both labels on two spheres. -/
def seamMark (E : EndLabels f O) (P : Placement O c L R δ) : Bool × RoundBall.Boundary d ↪ S :=
  labelMark E.lab (fun j => (E.emb j).injective) (E.disjoint P)

@[simp] theorem seamMark_apply (E : EndLabels f O) (P : Placement O c L R δ)
    (z : Bool × RoundBall.Boundary d) : E.seamMark P z=E.lab z.1 z.2 := rfl

theorem seamMark_isOpenEmbedding (E : EndLabels f O) (P : Placement O c L R δ) :
    IsOpenEmbedding (E.seamMark P) := labelMark_isOpenEmbedding E.lab E.emb (E.disjoint P)

/-- **The bridge normal on an end** is the outward normal of the disk at the
same sphere parameter. -/
theorem normal_eq (E : EndLabels f O) {n : f.UnitNormal} {τ : ℝ} (u : f.InnerNormalCollar n τ)
    (hτ : 0 < τ) (j : Bool) (ν : (O j).toImmersedRegion.UnitNormal) {r : ℝ} (hr : 0 < r)
    (tube : InjOn (WorkingCollar.normalTube (O j).toImmersedRegion ν) (univ ×ˢ Ioo (-r) r))
    (x : RoundBall.Boundary d) : n.map (E.lab j x)=((O j).outwardNormal ν hr tube).map x :=
  (BridgeFrame.matched_outer_normal (O j) (E.lab j) (E.emb j).isOpen_range (E.face j) n
    (fun y => BridgeSpine.inward_ray_of_material_side u hτ (E.lab j y) (E.side j y)) ν hr tube
    x x (E.mark j x).symm).symm

/-- **The inward collar of the bridge over an end** is the inner half of the
normal tube of the disk: depth `t` is signed normal height `-t`. -/
theorem collar (E : EndLabels f O) {n : f.UnitNormal} {τ : ℝ} (u : f.InnerNormalCollar n τ)
    (hτ : 0 < τ) (j : Bool) (ν : (O j).toImmersedRegion.UnitNormal) {r : ℝ} (hr : 0 < r)
    (tube : InjOn (WorkingCollar.normalTube (O j).toImmersedRegion ν) (univ ×ˢ Ioo (-r) r))
    (x : RoundBall.Boundary d) (t : EuclideanHalfSpace 1) (ht : t.val 0 < τ) :
    f.map (u.chart (E.lab j x,t))=
      (O j).normalRay ((O j).outwardNormal ν hr tube) x (-(t.val 0)) := by
  have src : (E.lab j x,t) ∈ u.chart.source := by
    rw [u.source_eq]
    exact ht
  have h := u.normal_formula _ src
  change f.map (u.chart (E.lab j x,t))=f.boundaryMap (E.lab j x)-t.val 0 • n.map (E.lab j x) at h
  rw [h,E.mark j x,E.normal_eq u hτ j ν hr tube x]
  change _=(O j).boundaryMap x+(-(t.val 0)) • ((O j).outwardNormal ν hr tube).map x
  rw [neg_smul,sub_eq_add_neg]

end EndLabels

variable (P : Placement O c L R δ) (A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d))
  (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O c L)})

/-- The host mark of the seam: both hole labels on two spheres. -/
def hostMark : Bool × RoundBall.Boundary d ↪ A.Boundary :=
  labelMark (holeLabel P A edge) (fun j => (holeLabel_isOpenEmbedding P A edge j).1.injective)
    (disjoint_holeLabel P A edge)

@[simp] theorem hostMark_apply (z : Bool × RoundBall.Boundary d) :
    hostMark P A edge z=holeLabel P A edge z.1 z.2 := rfl

theorem hostMark_isOpenEmbedding : IsOpenEmbedding (hostMark P A edge) :=
  labelMark_isOpenEmbedding (holeLabel P A edge) (fun j => (holeLabel_isOpenEmbedding P A edge j).1)
    (disjoint_holeLabel P A edge)

/-- The outer sphere of the host is not part of the seam. -/
theorem outerLabel_notMem_hostMark (x : RoundBall.Boundary d) :
    outerLabel P A edge x ∉ range (hostMark P A edge) := by
  rintro ⟨z,hz⟩
  exact disjoint_left.mp (disjoint_outerLabel P A edge z.1) (mem_range_self x) ⟨z.2,hz⟩

/-- **Agreement on the seam.** The two marks have the same physical point at
every seam parameter. -/
theorem agree_marks (E : EndLabels f O) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ z, f.boundaryMap (E.seamMark P z)=A.immersedRegion.boundaryMap (hostMark P A edge z) :=
  fun z => E.mark z.1 z.2

/-- **Opposite normals on the seam.** For any unit normals of the two parents
which have inward collars, the host normal is minus the bridge normal at
every seam parameter. -/
theorem opposite_marks (E : EndLabels f O) {n : f.UnitNormal} {τ : ℝ}
    (u : f.InnerNormalCollar n τ) (hτ : 0 < τ) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ' : ℝ} {n' : A.immersedRegion.UnitNormal} (_ : A.immersedRegion.InnerNormalCollar n' τ')
      (_ : 0 < τ') (z : Bool × RoundBall.Boundary d),
      n'.map (hostMark P A edge z)= -n.map (E.seamMark P z) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ' n' v hτ' z
  obtain ⟨hR,ν,_,tube⟩ := P.tame z.1
  change n'.map (holeLabel P A edge z.1 z.2)= -n.map (E.lab z.1 z.2)
  rw [normal_holeLabel P A edge v hτ' z.1 ν hR tube z.2,E.normal_eq u hτ z.1 ν hR tube z.2]

/-- **The two collars are the two halves of one normal tube.** At the same
seam parameter and the same depth, the bridge point and the host point are
the reflections of each other across `∂(O j)` in normal coordinates. -/
theorem collars_reflect (E : EndLabels f O) {n : f.UnitNormal} {τ : ℝ}
    (u : f.InnerNormalCollar n τ) (hτ : 0 < τ) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ {τ' : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ')
      (_ : 0 < τ') (j : Bool) (ν : (O j).toImmersedRegion.UnitNormal) {r : ℝ} (hr : 0 < r)
      (tube : InjOn (WorkingCollar.normalTube (O j).toImmersedRegion ν) (univ ×ˢ Ioo (-r) r))
      (x : RoundBall.Boundary d) (t : EuclideanHalfSpace 1), t.val 0 < τ → t.val 0 < τ' →
      f.map (u.chart (E.lab j x,t))=
          (O j).normalRay ((O j).outwardNormal ν hr tube) x (-(t.val 0)) ∧
        (v.chart (holeLabel P A edge j x,t)).val=
          (O j).normalRay ((O j).outwardNormal ν hr tube) x (t.val 0) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  intro τ' n' v hτ' j ν r hr tube x t ht ht'
  exact ⟨E.collar u hτ j ν hr tube x t ht,collar_holeLabel P A edge v hτ' j ν hr tube x t ht'⟩

end

section Gluing
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [CompactSpace M] [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S] [CompactSpace S]
  [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S] {f : ImmersedRegion d M S}
  {O : Bool → SmoothDiskEmbedding d} {c : Ambient d} {L R δ : ℝ}

/-- **Lemma 8.5 for the bridge and the old host.** Any bridge with labeled
ends, a curvature bound and an inward collar at radius `τ`, glued to the old
host along the two spheres with the constructed marks, is a tame immersed
region at radius `τ`. The smooth atlas, the normal and the collar of the
glued region are those constructed in Section 8. -/
theorem glued_isTame (E : EndLabels f O) {n : f.UnitNormal} {τ r : ℝ}
    (u : f.InnerNormalCollar n τ) (hc : f.CurvatureBound n τ) (hr : 0 < r) (hrτ : r < τ)
    (P : Placement O c L R δ) (A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d))
    (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O c L)}) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    letI := A.boundary_isManifold
    letI := A.compactSpace_boundary
    ∀ {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (hc' : A.immersedRegion.CurvatureBound n' τ),
      letI := (SectionEight.immersedGluedAtlas u v hc hc' (E.seamMark P) (hostMark P A edge)
        (E.seamMark_isOpenEmbedding P) (hostMark_isOpenEmbedding P A edge) hr hrτ
        (agree_marks P A edge E)
        (opposite_marks P A edge E u (hr.trans hrτ) v (hr.trans hrτ))).chartedSpace
      (SectionEight.parametrizedGluedRegion u v hc hc' (E.seamMark P) (hostMark P A edge)
        (E.seamMark_isOpenEmbedding P) (hostMark_isOpenEmbedding P A edge) hr hrτ
        (agree_marks P A edge E)
        (opposite_marks P A edge E u (hr.trans hrτ) v (hr.trans hrτ))).IsTame τ := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro n' v hc'
  exact SectionEight.glued_isTame u v hc hc' (E.seamMark P) (hostMark P A edge)
    (E.seamMark_isOpenEmbedding P) (hostMark_isOpenEmbedding P A edge) hr hrτ
    (agree_marks P A edge E) (opposite_marks P A edge E u (hr.trans hrτ) v (hr.trans hrτ))

end Gluing
end ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.labelMark_isOpenEmbedding,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.endLabels_of_physical,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.EndLabels.normal_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.EndLabels.collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.hostMark_isOpenEmbedding,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.agree_marks,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.opposite_marks,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.collars_reflect,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.glued_isTame] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
