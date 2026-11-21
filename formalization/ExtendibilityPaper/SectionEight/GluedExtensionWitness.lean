import ExtendibilityPaper.SectionEight.GluedExtensionRegions

/-! The witness of the glued immersion is the union of the images of the two
truncated parent witnesses. The collar intersection has the half-open
endpoint convention of boundary gluing. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide ExtensionPair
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
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c

theorem retained_height_left (s : retainedFace j hj) :
    (c).height (Glued.left l k (f.boundary.inclusion s.val)) = -a := by
  classical
  have hnot : Glued.left l k (f.boundary.inclusion s.val) ∉ range (c).chart := by
    rintro ⟨p,hp⟩
    rcases le_total p.2.val 0 with ht|ht
    · have he := Glued.left_injective l k ((c).chart_lower ⟨p,ht⟩ |>.symm.trans hp)
      exact inward_avoids_unmarked u j s.property p.1 (neg_nonneg.mpr ht) (by linarith [p.2.property.1]) he
    · obtain ⟨z,hz,_⟩ := (Glued.left_eq_right_iff l k).mp (hp.symm.trans ((c).chart_upper ⟨p,ht⟩))
      exact s.property ⟨z,f.boundary.embedding.injective hz⟩
  simp only [Collars.height,dif_neg hnot,if_pos (mem_range_self _)]

theorem retained_height_right (s : retainedFace j' hj') :
    (c).height (Glued.right l k (g.boundary.inclusion s.val)) = a := by
  classical
  have hown : Glued.right l k (g.boundary.inclusion s.val) ∉ range (Glued.left l k) := by
    rintro ⟨x,hx⟩
    obtain ⟨z,_,hz⟩ := (Glued.left_eq_right_iff l k).mp hx
    exact s.property ⟨z,g.boundary.embedding.injective hz⟩
  have hnot : Glued.right l k (g.boundary.inclusion s.val) ∉ range (c).chart := by
    rintro ⟨p,hp⟩
    rcases le_total p.2.val 0 with ht|ht
    · exact hown ⟨_,((c).chart_lower ⟨p,ht⟩).symm.trans hp⟩
    · have he := Glued.right_injective l k ((c).chart_upper ⟨p,ht⟩ |>.symm.trans hp)
      exact inward_avoids_unmarked v j' s.property p.1 ht (p.2.property.2.trans_lt haR) he
  simp only [Collars.height,dif_neg hnot,if_neg hown]

local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary T
variable {r : ℝ} (hr : 0 < r) (hra : r < a)
local notation "Wl" => truncated f.boundary (j := j) (a := a) (2*r) (fun t => -r < t)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)

include hr hra

theorem glued_extension_cuts :
    letI := (A).chartedSpace
    (ιL '' Wl = witnessRegion B₀ a (2*r) ∩ {x | (c).height x.val.1 < r}) ∧
    (ιR '' Wr = witnessRegion B₀ a (2*r) ∩ {x | -r ≤ (c).height x.val.1}) := by
  letI := (A).chartedSpace
  have hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  have hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  have sL : ∀ x, (c).height ((B₀).inclusion (.inl x)) = -a :=
    retained_height_left u v j j' hj hj' ha haR
  have sR : ∀ x, (c).height ((B₀).inclusion (.inr x)) = a :=
    retained_height_right u v j j' hj hj' ha haR
  letI : ChartedSpace (Ambient (d-1)) (Faces j j') := inferInstanceAs (ChartedSpace (Ambient (d-1)) (retainedFace j hj ⊕ retainedFace j' hj'))
  exact ⟨left_image_cut (w := 2*r) j j' B₀ f.boundary ha c hl hk hr hra (by linarith) sL sR,
    right_image_cut (w := 2*r) j j' B₀ g.boundary ha c hl hk hr hra (by linarith) sL sR⟩

theorem glued_extension_union :
    letI := (A).chartedSpace
    ιL '' Wl ∪ ιR '' Wr = witnessRegion B₀ a (2*r) := by
  letI := (A).chartedSpace
  obtain ⟨h₁,h₂⟩ := glued_extension_cuts u v hc hc' j j' hj hj' ha haR agree opposite hr hra
  rw [h₁,h₂]
  ext x
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h
    by_cases ht : (c).height x.val.1 < r
    · exact Or.inl ⟨h,ht⟩
    · exact Or.inr ⟨h,by change -r ≤ (c).height x.val.1; linarith⟩

end ExtendibilityPaper.SectionEight
