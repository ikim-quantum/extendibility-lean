import ExtendibilityPaper.SectionEight.GluedSelectedPlacement
import ExtendibilityPaper.SectionNine.MergingMaterialPhysicalSupport

/-! Location of the actual half-open gluing registers in physical space.
Both signed intervals project within their width of the marked sphere. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide ExtensionPair ImmersedConstraints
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
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (ha : 0 < a) (haR : a < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))

local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "ν" => retainedUnitNormal u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR

/-- A buffered physical input contains the image of either signed
half-strip, including all spins on the half-open endpoints convention. -/
theorem signedWorkingStrip_in_input {r lo hi : ℝ} (loBound : -r ≤ lo) (hiBound : hi ≤ r)
    {input : Set (Ambient d)} (buffer : ∀ x, Metric.closedBall (f.boundaryMap (j x)) r ⊆ input) :
    letI := (A).chartedSpace
    extendedMap (G₀) (ν) a '' signedWorkingStrip u v hc hc' j j' hj hj' ha haR agree opposite lo hi
      ⊆ input := by
  letI := (A).chartedSpace
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  change extendedMap (G₀) (ν) a (original (ImmersedRegion.boundary (G₀)) a ((c).chart p)) ∈ input
  rw [extendedMap_original]
  change Glued.physicalMap l k f.map g.map agree ((c).chart p) ∈ input
  rw [immersedCollars_physical u v j j' hj.continuous hj'.continuous ha.le haR agree opposite p]
  apply buffer p.1
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,n.norm_one,mul_one]
  exact abs_le.mpr ⟨loBound.trans hp.1,hp.2.le.trans hiBound⟩

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
variable (H : AmbientSpinSystem (Ambient d))

/-- In the selected gluing placement both quantum seam blocks lie inside
the channel input. The complete visible bridge parent projects to the
same physical support as the original bridge, including at the two rims. -/
theorem selected_working_registers_in_regions {r b : ℝ} (hr : 0 < r) (h2 : 2*r < a)
    (KL : Set S) (KR : Set S') (hL : ∀ z, j z ∉ KL) (hR : ∀ z, j' z ∉ KR)
    {input support : Set (Ambient d)} {O : Bool → SmoothDiskEmbedding d}
    (marked : ∀ x, ∃ side, f.boundaryMap (j x) ∈ frontier (O side).image)
    (buffer : ∀ side, Metric.cthickening b (frontier (O side).image) ⊆ input) (fit : r ≤ b)
    (inside : range f.map ⊆ support) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    let source := gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H
    let place := actualSelectedBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite
      hr H KL KR h2 hL hR
    source.map '' place.B ⊆ input ∧ source.map '' place.C ⊆ input ∧
      source.map '' (place.eL.map '' visibleRegion f.boundary a) ⊆ support := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro source place
  have near (x : N) : Metric.closedBall (f.boundaryMap (j x)) r ⊆ input := by
    obtain ⟨side,hk⟩ := marked x
    exact (Metric.closedBall_subset_cthickening hk r).trans
      ((Metric.cthickening_mono fit _).trans (buffer side))
  refine ⟨signedWorkingStrip_in_input u v hc hc' j j' hj hj' ha haR agree opposite le_rfl hr.le near,
    signedWorkingStrip_in_input u v hc hc' j j' hj hj' ha haR agree opposite (neg_nonpos.mpr hr.le)
      le_rfl near,?_⟩
  rintro _ ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩
  rw [place.eL.physical]
  apply inside
  exact ⟨x,(extendedMap_original f n a x).symm⟩

/-- The bare retained section of the geometric quotient gives a *single*
sheet in the visible working source. It covers BC and B with the entire
exterior in Y, and its occurrence over every point of C comes from the
bridge parent. These are the geometric inputs of the two physical traces. -/
theorem visible_working_sheet (q : MicroRecipe.Configuration (Ambient d))
    {Y U : Set (Ambient d)} (inY : U ⊆ Y) (enclosed : q.support ⊆ Y)
    {width : ℝ} (room : Y ∩ Metric.cthickening width (q.B ∪ q.C ∪ (Y \ q.support)) ⊆ U)
    (sec : ↥U → Glued l k)
    (phys : ∀ x, Glued.physicalMap l k f.map g.map agree (sec x)=x.val)
    (onBridge : ∀ x, x.val ∈ q.C → sec x ∈ range (Glued.left l k)) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    let source := gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H
    let left := leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
    let B₀ := ImmersedRegion.boundary G₀
    let K := range (original B₀ a ∘ sec)
    K ⊆ visibleRegion B₀ a ∧ InjOn source.map K ∧ source.map '' K = U ∧
      source.map '' K ⊆ Y ∧ q.B ∪ q.C ⊆ source.map '' K ∧
      q.B ∪ (Y \ q.support) ⊆ source.map '' K ∧
      ∀ p ∈ K, source.map p ∈ q.C → p ∈ left.map '' visibleRegion f.boundary a := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  have hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  have hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  letI := Glued.hausdorff l k hl hk
  intro source left B₀ K
  have coord (x : ↥U) : source.map (original B₀ a (sec x))=x.val :=
    (extendedMap_original (G₀) (ν) a (sec x)).trans (phys x)
  have imageK : source.map '' K = U := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact (coord x).symm ▸ x.property
    · intro hy
      exact ⟨_,⟨⟨y,hy⟩,rfl⟩,coord ⟨y,hy⟩⟩
  have bc : q.B ∪ q.C ⊆ q.support := fun _ h => Or.inl (Or.inl h)
  have covered (x) (hx : x∈Y) (h : x ∈ q.B ∪ q.C ∪ (Y \ q.support)) : x ∈ U :=
    room ⟨hx,Metric.self_subset_cthickening _ h⟩
  refine ⟨?_,?_,imageK,imageK ▸ inY,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact mem_range_self _
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
    exact congrArg (original B₀ a ∘ sec) (Subtype.ext ((coord x).symm.trans (eq.trans (coord y))))
  · rw [imageK]
    exact fun x h => covered x (enclosed (bc h)) (Or.inl h)
  · rw [imageK]
    rintro x (h|h)
    · exact covered x (enclosed (bc (Or.inl h))) (Or.inl (Or.inl h))
    · exact covered x h.1 (Or.inr h)
  · rintro _ ⟨x,rfl⟩ hx
    obtain ⟨p,eq⟩ := onBridge x ((coord x) ▸ hx)
    refine ⟨original f.boundary a p,mem_range_self _,?_⟩
    exact (embedding_original f.boundary B₀ j (ExtensionPair.left ha j j' (c)) p).trans
      (congrArg (original B₀ a) eq)

end ExtendibilityPaper.SectionEight
#print axioms ExtendibilityPaper.SectionEight.signedWorkingStrip_in_input
#print axioms ExtendibilityPaper.SectionEight.selected_working_registers_in_regions
#print axioms ExtendibilityPaper.SectionEight.visible_working_sheet
