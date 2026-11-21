import ExtendibilityPaper.SectionEight.GluedAtlasRegion
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! The unmarked components keep their full original collar radius. The
two retained strips form one open embedded collar in the actual quotient. -/
noncomputable section
set_option maxHeartbeats 800000
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.ImmersedHalfSpaceAtlas
open scoped Manifold ContDiff

variable {d : ℕ} [NeZero d]
variable {M S M' S' N : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [T2Space M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M S} {g : ImmersedRegion d M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'

def retainedFace (j : N ↪ S) (hj : IsOpenEmbedding j) : TopologicalSpace.Opens S :=
  ⟨(range j)ᶜ, (hj.continuous.isClosedEmbedding j.injective).isClosed_range.isOpen_compl⟩

def inwardDepth (R : ℝ) : TopologicalSpace.Opens (EuclideanHalfSpace 1) :=
  ⟨{t | t.val 0 < R},isOpen_lt (by fun_prop) continuous_const⟩

def retainedCollar (p : retainedFace j hj × inwardDepth R) : M :=
  u.chart (p.1.val,p.2.val)

theorem retainedCollar_openEmbedding : IsOpenEmbedding (retainedCollar u j hj) := by
  let D := retainedFace j hj × inwardDepth R
  let m : D → S × EuclideanHalfSpace 1 := Prod.map Subtype.val Subtype.val
  have hmi : IsOpenEmbedding m := (retainedFace j hj).isOpen.isOpenEmbedding_subtypeVal.prodMap
    (inwardDepth R).isOpen.isOpenEmbedding_subtypeVal
  have hm (p : D) : m p ∈ u.chart.source := by rw [u.source_eq]; exact p.2.property
  let m' : D → u.chart.source := fun x => ⟨m x,hm x⟩
  have hm' : IsOpenEmbedding m' := IsOpenEmbedding.of_comp _ u.chart.open_source.isOpenEmbedding_subtypeVal hmi
  exact u.chart.isOpenEmbedding_restrict.comp hm'

theorem retainedCollar_avoids_mark (hR : 0 < R) (p : retainedFace j hj × inwardDepth R) :
    retainedCollar u j hj p ∉ range l := by
  rintro ⟨z,hz⟩
  have hz' : u.chart (j z,0) = u.chart (p.1.val,p.2.val) := (u.boundary_eq _).trans hz
  have h₀ : (j z,0) ∈ u.chart.source := by rw [u.source_eq]; exact hR
  have hp : (p.1.val,p.2.val) ∈ u.chart.source := by rw [u.source_eq]; exact p.2.property
  exact p.1.property ⟨z,congrArg Prod.fst (u.chart.injOn h₀ hp hz')⟩

private theorem marked_closed {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (a : T ↪ S) (ha : Continuous a) :
    IsClosedEmbedding (boundaryMark (f := f) a) :=
  (f.boundary.inclusion.contMDiff.continuous.comp ha).isClosedEmbedding (boundaryMark (f := f) a).injective

private theorem retained_off (hR : 0 < R) :
    IsOpenEmbedding (fun p : retainedFace j hj × inwardDepth R =>
      (⟨retainedCollar u j hj p,retainedCollar_avoids_mark u j hj hR p⟩ : ↥((range l)ᶜ))) := by
  apply IsOpenEmbedding.of_comp _ (marked_closed (f := f) j hj.continuous).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  exact retainedCollar_openEmbedding u j hj

/-- The literal union of the two strips at full strict depth `t < R`. -/
def retainedGluedCollar :
    ((retainedFace j hj × inwardDepth R) ⊕ (retainedFace j' hj' × inwardDepth R)) → Glued l k :=
  Sum.elim (fun p => Glued.left l k (retainedCollar u j hj p))
    (fun p => Glued.right l k (retainedCollar v j' hj' p))

theorem retainedGluedCollar_openEmbedding (hR : 0 < R) :
    IsOpenEmbedding (retainedGluedCollar u v j j' hj hj') := by
  have hl := marked_closed (f := f) j hj.continuous
  have hk := marked_closed (f := g) j' hj'.continuous
  have hleft := (Glued.openEmbedding_left_off l k hl hk).comp (retained_off u j hj hR)
  have hright := (Glued.openEmbedding_right_off l k hl hk).comp (retained_off v j' hj' hR)
  apply hleft.sumElim hright
  rintro (p|p) (q|q) he
  · exact congrArg Sum.inl (hleft.injective he)
  · obtain ⟨z,hz,_⟩ := (Glued.left_eq_right_iff l k).mp he
    exact (retainedCollar_avoids_mark u j hj hR p ⟨z,hz⟩).elim
  · obtain ⟨z,hz,_⟩ := (Glued.left_eq_right_iff l k).mp he.symm
    exact (retainedCollar_avoids_mark u j hj hR q ⟨z,hz⟩).elim
  · exact congrArg Sum.inr (hright.injective he)

variable (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
local notation "F" => Glued.physicalMap l k f.map g.map agree

theorem retainedGluedCollar_physical :
    F ∘ retainedGluedCollar u v j j' hj hj' =
      Sum.elim (fun p => f.boundaryMap p.1.val - p.2.val.val 0 • n.map p.1.val)
        (fun p => g.boundaryMap p.1.val - p.2.val.val 0 • n'.map p.1.val) := by
  funext p
  cases p with
  | inl p => exact u.normal_formula _ (by rw [u.source_eq]; exact p.2.property)
  | inr p => exact v.normal_formula _ (by rw [v.source_eq]; exact p.2.property)

end ExtendibilityPaper.SectionEight
