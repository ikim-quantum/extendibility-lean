import ExtendibilityPaper.SectionEight.GluedExtensionTopology

/-! Closed embeddings of both complete parent sources in the glued working
source, including the zero-height interfaces. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide
open scoped Manifold ContDiff

namespace ExtensionPair
variable {N : Type*} [TopologicalSpace N] {a : ℝ} (ha : 0 < a)
def upperFull (p : N × Icc (-a) 0) : upper N a :=
  ⟨(p.1,⟨-p.2.val,by constructor <;> linarith [p.2.property.1,p.2.property.2]⟩),neg_nonneg.mpr p.2.property.2⟩
def lowerFull (p : N × Icc (-a) 0) : lower N a :=
  ⟨(p.1,⟨p.2.val,p.2.property.1,by linarith [p.2.property.2]⟩),p.2.property.2⟩

theorem upperFull_continuous : Continuous (upperFull (N := N) ha) :=
  (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)).subtype_mk _
theorem lowerFull_continuous : Continuous (lowerFull (N := N) ha) :=
  (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _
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

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
local notation "B₀" => ImmersedRegion.boundary G₀

theorem left_extension_closedEmbedding :
    letI := (A).chartedSpace
    IsClosedEmbedding (embedding (B := B₀) f.boundary L) := by
  letI := (A).chartedSpace
  have hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  have hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  letI := Glued.hausdorff l k hl hk
  apply ExtensionSide.closedEmbedding f.boundary B₀ j hj L
    (Glued.closedEmbedding_left l k hl.continuous hk).continuous continuous_inl (fun _ => rfl)
    (fun p => Glued.right l k ((c).high (ExtensionPair.upperFull ha p)))
    ((Glued.closedEmbedding_right l k hl hk.continuous).continuous.comp
      ((c).high_continuous.comp (ExtensionPair.upperFull_continuous ha)))
  · intro p ht
    have hz : (ExtensionPair.upperFull ha p).val.2.val = 0 := neg_eq_zero.mpr ht
    rw [(c).high_edge _ hz]
    exact (Glued.left_eq_right_iff l k).mpr ⟨p.1,rfl,rfl⟩ |>.symm
  · intro p; rfl

theorem right_extension_closedEmbedding :
    letI := (A).chartedSpace
    IsClosedEmbedding (embedding (B := B₀) g.boundary T) := by
  letI := (A).chartedSpace
  have hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  have hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  letI := Glued.hausdorff l k hl hk
  apply ExtensionSide.closedEmbedding g.boundary B₀ j' hj' T
    (Glued.closedEmbedding_right l k hl hk.continuous).continuous continuous_inr (fun _ => rfl)
    (fun p => Glued.left l k ((c).low (ExtensionPair.lowerFull ha p)))
    ((Glued.closedEmbedding_left l k hl.continuous hk).continuous.comp
      ((c).low_continuous.comp (ExtensionPair.lowerFull_continuous ha)))
  · intro p ht
    have hz : (ExtensionPair.lowerFull ha p).val.2.val = 0 := ht
    rw [(c).low_edge _ hz]
    exact (Glued.left_eq_right_iff l k).mpr ⟨p.1,rfl,rfl⟩
  · intro p; rfl

end ExtendibilityPaper.SectionEight
