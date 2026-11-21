import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportEmbedded
import ExtendibilityPaper.Geometry.RawFamilyNormalCollar

/-! Boundary of an auxiliary material chart. The injective chart and the
physical immersion may take completely different values on the source. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N]
  [CompactSpace M] [T2Space M] {b : SmoothBoundary d M N} {R : ℝ}

theorem embedded_boundary_frontier (p : Point b R) (inj : Injective p.f.map) :
    range p.f.boundaryMap = frontier (range p.f.map) := by
  apply Subset.antisymm _ (MovingAnnuli.frontier_map_subset p)
  obtain ⟨ε,hε,_,emb⟩ := p.exists_small_embedded_completion inj
  let emb' := (emb ε hε.le le_rfl).injective
  rintro _ ⟨n,rfl⟩
  refine ⟨subset_closure (mem_range_self (p.f.boundary.inclusion n)),?_⟩
  intro hi
  have nb := mem_interior_iff_mem_nhds.mp hi
  let ray (s : ℝ) := p.f.boundaryMap n + s • p.normal.map n
  have c : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have at0 : ray 0 = p.f.boundaryMap n := by simp [ray]
  have near : ∀ᶠ s in 𝓝[>] (0:ℝ), ray s ∈ range p.f.map :=
    nhdsWithin_le_nhds (c.continuousAt.preimage_mem_nhds (at0 ▸ nb))
  obtain ⟨s,⟨⟨hs,hlo⟩,hle⟩⟩ := ((near.and self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (Iio_mem_nhds hε))).exists
  obtain ⟨x,hx⟩ := hs
  let t : N × Icc (-ε) 0 := (n,⟨-s,neg_le_neg hle.le,neg_nonpos.mpr hlo.le⟩)
  have eq : p.completedMap ε (outer b ε t)=p.completedMap ε (original b ε x) := by
    rw [p.completedMap_outer,p.completedMap_original,hx]
    change p.f.map (b.inclusion n)-(-s) • p.normal.map n = p.f.map (p.f.boundary.inclusion n)+_
    rw [p.boundary_eq,neg_smul,sub_neg_eq_add]
  have bad : -s=0 := congrArg (fun z : Completion b ε => z.val.2) (emb' eq)
  exact (ne_of_gt hlo) (neg_eq_zero.mp bad)

/-- An unmarked material embedding sends the intrinsic boundary of the
original physical bridge exactly onto the frontier of its own image. -/
theorem material_boundary_frontier (p : Point b R) (j : ImmersedRegion d M N) (inj : Injective j.map) :
    range (j.map ∘ b.inclusion) = frontier (range j.map) := by
  let k : ImmersedRegion d M N := { j with boundary := b }
  obtain ⟨ε,pos,ν,hc,⟨v⟩⟩ := p.collar.exists_isTame_of_compact_source p.positive k p.boundary_eq
  let q : Point b ε := ⟨k,rfl,ν,pos,hc,⟨v⟩⟩
  exact embedded_boundary_frontier q inj

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.material_boundary_frontier
