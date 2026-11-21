import ExtendibilityPaper.SectionNine.ReversePhysicalTwoTrimmedEnds

/-! The entire trimmed gluing slab of Proposition 9.12 is read on the
original labeled inward half-collar, including when physical sheets coincide. -/
noncomputable section
set_option quotPrecheck false
open Set Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry WorkingCollar TameParameterSpace TameStateFamily ImmersedConstraints SectionEight
variable {d : ℕ} [NeZero d] {M N A : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R a δ : ℝ}
  {u : f.InnerNormalCollar ν R} {hc : f.CurvatureBound ν R} {H : AmbientSpinSystem (Ambient d)}
  {hR : 0<R} {ha : 0<a} {haw : a<R/8} {j : A ↪ N}

/-- Every occurrence in the gluing slab stays strictly between the two indicated
depths of the original sheet, uniformly over the allowed choice of cut. -/
theorem TrimmedBridgeEnd.slab_within_buried_collar (E : TrimmedBridgeEnd u hc H hR ha haw j δ)
    (cut : δ ∈ Ioo (3*R/16) (5*R/16)) (p : Slab A a) :
    ∃ t ∈ Ioo (R/16) (7*R/16), E.e.map (rightCutPoint E.v j p) =
      WorkingCollar.original f.boundary a (u.chart (j p.1,inwardHalf t)) := by
  refine ⟨δ+p.2.val,⟨?_,?_⟩,E.track p⟩
  · linarith [cut.1,p.2.property.1]
  · linarith [cut.2,p.2.property.2]

theorem TrimmedBridgeEnd.slab_within_half_collar (E : TrimmedBridgeEnd u hc H hR ha haw j δ)
    (cut : δ ∈ Ioo (3*R/16) (5*R/16)) (p : Slab A a) :
    ∃ t ∈ Ioo (0:ℝ) (R/2), E.e.map (rightCutPoint E.v j p) =
      WorkingCollar.original f.boundary a (u.chart (j p.1,inwardHalf t)) := by
  obtain ⟨t,ht,track⟩ := E.slab_within_buried_collar cut p
  exact ⟨t,⟨by linarith [ht.1],by linarith [ht.2]⟩,track⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
