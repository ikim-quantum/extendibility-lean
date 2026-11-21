import ExtendibilityPaper.SectionEight.GluedAtlasNormal
import ExtendibilityPaper.SectionEight.GluedHeightMetric
import ExtendibilityPaper.SectionEight.SeamBallMetric

/-! Every admitted ball in the actual 2r witness of the completed glued
immersion is contained in a single truncated parent. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ImmersedConstraints Set Filter Topology
open scoped Manifold ContDiff Topology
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
  {n : f.UnitNormal} {n' : g.UnitNormal} {R b a : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (hb : 0 < b) (hbR : b < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))
local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "F" => Glued.physicalMap l k f.map g.map agree
local notation "A₀" => immersedGluedAtlas u v hc hc' j j' hj hj' hb hbR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' hb hbR agree opposite
local notation "c₀" => immersedCollars u v j j' hj.continuous hj'.continuous hb.le hbR

theorem retained_outside_seam (p : retainedFace j hj ⊕ retainedFace j' hj') :
    retainedInclusion (f := f) (g := g) j j' hj hj' p ∉ (c₀).openBand := by
  cases p with
  | inl z =>
    change f.boundary.inclusion z.val ∉ Glued.left l k ⁻¹' (c₀).openBand
    rw [(c₀).left_preimage_band]
    rintro ⟨p,_,he⟩
    exact inward_avoids_unmarked u j z.property p.val.1 (neg_nonneg.mpr p.property)
      (by linarith [p.val.2.property.1]) he
  | inr z =>
    change g.boundary.inclusion z.val ∉ Glued.right l k ⁻¹' (c₀).openBand
    rw [(c₀).right_preimage_band]
    rintro ⟨p,_,he⟩
    exact inward_avoids_unmarked v j' z.property p.val.1 p.property
      (p.val.2.property.2.trans_lt hbR) he

/-- The ambient map of an admitted branch is allowed to run along the
retained exterior collar. Its base height is locally constant there. -/
theorem completed_admitted_cut_cover (ha : 0 < a) (hab : 2*a < b) (L : ℝ) :
    letI := (A₀).chartedSpace
    let G := G₀
    let P := Completion G.boundary L
    ∀ [CompactSpace P] {H : AmbientSpinSystem (Ambient d)} (s : Source H P) (normal : G.UnitNormal),
      (∀ z, s.map z = extendedMap G normal L z) →
      ∀ (U : Set (Ambient d)) (W : Set P) (rData : ℝ),
        AdmittedBallsInOnePart s U rData a
          (W ∩ {z | (c₀).height z.val.1 < a}) (W ∩ {z | -a ≤ (c₀).height z.val.1}) := by
  letI := (A₀).chartedSpace
  intro G P _ H s normal smap U W rData
  let π : P → Glued l k := fun z => z.val.1
  have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
  have hl : IsClosedEmbedding l := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  have hk : IsClosedEmbedding k := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  have hopen := immersedCollars_isOpen_band u v j j' hj hj' hb.le hbR
  have eqMap (z : P) (hz : π z ∈ (c₀).openBand) : s.map z = F (π z) := by
    have zero : z.val.2 = 0 := by
      rcases z.property with h | ⟨⟨p,he⟩,_⟩
      · exact h
      · change retainedInclusion (f := f) (g := g) j j' hj hj' p = π z at he
        exact False.elim ((retained_outside_seam u v j j' hj hj' hb hbR p) (he.symm ▸ hz))
    have he : z = original G.boundary L (π z) := Subtype.ext (Prod.ext rfl zero)
    rw [smap,he,extendedMap_original]
    rfl
  apply admittedBallsInOnePart_of_physical_height U W (fun z => (c₀).height (π z)) ha
  intro z _
  by_cases hz : π z ∈ (c₀).openBand
  · obtain ⟨h,D,hd,bound,model⟩ :=
      gluedHeight_local_model u v j j' hj hj' ha hab hb hbR agree opposite hc (π z)
    refine ⟨h,D,eqMap z hz ▸ hd,bound,?_⟩
    filter_upwards [hπ.continuousAt (x := z) model,(hopen.preimage hπ).mem_nhds hz] with w hw he
    exact hw.trans (congrArg h (eqMap w he).symm)
  · obtain ⟨t,ht⟩ := (c₀).locally_constant_height_outside hl hk ha hab hz
    exact ⟨fun _ => t,0,hasFDerivAt_const t _,by simp,hπ.continuousAt (x := z) ht⟩

end ExtendibilityPaper.SectionEight
