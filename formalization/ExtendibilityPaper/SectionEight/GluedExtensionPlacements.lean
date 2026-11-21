import ExtendibilityPaper.SectionEight.GluedExtension

/-! The marked exterior of each parent crosses the seam in the common
working extension. Each parent carries its original physical map. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide
open scoped Manifold ContDiff

namespace ExtensionPair
variable {M M' S S' N : Type*} {a : ℝ} (ha : 0 < a)
variable [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace M']
variable (j : N ↪ S) (j' : N ↪ S') {l : N ↪ M} {k : N ↪ M'}
  (c : Collars (r := a) l k)
local notation "Ω" => (({x : S // x ∉ range j}) ⊕ ({x : S' // x ∉ range j'}))

def upperExterior (p : N × Ico (-a) 0) : upper N a :=
  ⟨(p.1,⟨-p.2.val,by constructor <;> linarith [p.2.property.1,p.2.property.2]⟩),by exact neg_nonneg.mpr p.2.property.2.le⟩

def lowerExterior (p : N × Ico (-a) 0) : lower N a :=
  ⟨(p.1,⟨p.2.val,p.2.property.1,by linarith [p.2.property.2]⟩),p.2.property.2.le⟩

def left : Placement (M := M) j a (D := Ω) (X := Glued l k) where
  own := ⟨Glued.left l k,Glued.left_injective l k⟩
  keep := ⟨Sum.inl,Sum.inl_injective⟩
  cross := ⟨fun p => Glued.right l k (c.high (upperExterior ha p)),by
    intro p q he
    have he' := c.high_injective (Glued.right_injective l k he)
    exact Prod.ext (congrArg (fun z : upper N a => z.val.1) he')
      (Subtype.ext (neg_injective (congrArg (fun z : upper N a => z.val.2.val) he')))⟩
  separate := by
    intro x p he
    obtain ⟨z,_,hz⟩ := (Glued.left_eq_right_iff l k).mp he
    have ht := (c.high_on_boundary _ z hz.symm).2
    exact p.2.property.2.ne (neg_eq_zero.mp ht)

def right : Placement (M := M') j' a (D := Ω) (X := Glued l k) where
  own := ⟨Glued.right l k,Glued.right_injective l k⟩
  keep := ⟨Sum.inr,Sum.inr_injective⟩
  cross := ⟨fun p => Glued.left l k (c.low (lowerExterior ha p)),by
    intro p q he
    have he' := c.low_injective (Glued.left_injective l k he)
    exact Prod.ext (congrArg (fun z : lower N a => z.val.1) he')
      (Subtype.ext (congrArg (fun z : lower N a => z.val.2.val) he'))⟩
  separate := by
    intro y p he
    obtain ⟨z,hz,_⟩ := (Glued.left_eq_right_iff l k).mp he.symm
    exact p.2.property.2.ne (c.low_on_boundary _ z hz.symm).2

end ExtensionPair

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
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c

/-- The physical correspondence holds on the full left extension, including its
marked exterior, which is represented by the opposite parent's inward collar. -/
theorem left_extension_physical (x : Completion f.boundary a) :
    letI := (A).chartedSpace
    extendedMap G₀ ν a (embedding (B := (G₀).boundary) f.boundary L x) = extendedMap f n a x := by
  letI := (A).chartedSpace
  obtain ⟨p,rfl⟩ := (parentPoint_bijective f.boundary j a).2 x
  rw [embedding_parentPoint (B := (G₀).boundary) f.boundary L p]
  rcases p with y | (⟨s,t⟩|p)
  · simp only [hostPoint,parentPoint,extendedMap_original]; rfl
  · simp only [hostPoint,parentPoint,extendedMap_outer]; rfl
  · simp only [hostPoint,parentPoint,extendedMap_original,extendedMap_outer]
    change Glued.physicalMap l k f.map g.map agree (Glued.right l k
      ((c).high (ExtensionPair.upperExterior ha p))) = _
    rw [← (c).chart_upper,immersedCollars_physical u v j j' hj.continuous hj'.continuous ha.le haR agree opposite]
    change f.boundaryMap (j p.1) + (-p.2.val) • n.map (j p.1) = f.boundaryMap (j p.1) - p.2.val • n.map (j p.1)
    rw [neg_smul,sub_eq_add_neg]

theorem right_extension_physical (x : Completion g.boundary a) :
    letI := (A).chartedSpace
    extendedMap G₀ ν a (embedding (B := (G₀).boundary) g.boundary T x) = extendedMap g n' a x := by
  letI := (A).chartedSpace
  obtain ⟨p,rfl⟩ := (parentPoint_bijective g.boundary j' a).2 x
  rw [embedding_parentPoint (B := (G₀).boundary) g.boundary T p]
  rcases p with y | (⟨s,t⟩|p)
  · simp only [hostPoint,parentPoint,extendedMap_original]; rfl
  · simp only [hostPoint,parentPoint,extendedMap_outer]; rfl
  · simp only [hostPoint,parentPoint,extendedMap_original,extendedMap_outer]
    change Glued.physicalMap l k f.map g.map agree (Glued.left l k
      ((c).low (ExtensionPair.lowerExterior ha p))) = _
    rw [← (c).chart_lower,immersedCollars_physical u v j j' hj.continuous hj'.continuous ha.le haR agree opposite]
    change f.boundaryMap (j p.1) + p.2.val • n.map (j p.1) = g.boundaryMap (j' p.1) - p.2.val • n'.map (j' p.1)
    rw [agree,opposite,smul_neg,sub_neg_eq_add]

end ExtendibilityPaper.SectionEight
