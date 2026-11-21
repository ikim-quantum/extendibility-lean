import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportCore

/-! The manuscript's embedded normal-tube condition gives an embedded
working completion at every width strictly below the named radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}


/-- An outward normal ray stays exterior throughout the embedded tube. -/
theorem outward_ray_avoids_material (p : Point b R) (hi : Function.Injective p.f.map)
    (hTube : InjOn (normalTube p.f p.normal) (univ ×ˢ Ioo (-R) R))
    (n : N) {t : ℝ} (ht : 0<t) (htR : t<R) :
    normalTube p.f p.normal (n,t) ∉ range p.f.map := by
  let S := range p.f.map
  let f (s : ℝ) := normalTube p.f p.normal (n,s)
  have hf : Continuous f := by dsimp [f,normalTube]; fun_prop
  have hc : IsClosed S := (isCompact_range p.f.map.contMDiff.continuous).isClosed
  have hR := p.positive
  have avoid (s : ℝ) (hs : s∈Ioo 0 R) : f s ∉ range p.f.boundaryMap := by
    rintro ⟨m,hm⟩
    have he : normalTube p.f p.normal (n,s)=normalTube p.f p.normal (m,0) := by
      simpa [f,normalTube] using hm.symm
    have h := hTube (x₁:=(n,s)) (x₂:=(m,0)) ⟨trivial,by linarith [hs.1],hs.2⟩
      ⟨trivial,neg_lt_zero.mpr hR,hR⟩ he
    exact hs.1.ne' (congrArg Prod.snd h)
  have hsub : f '' Ioo 0 R ⊆ interior S ∪ Sᶜ := by
    rintro _ ⟨s,hs,rfl⟩
    by_cases h : f s∈S
    · left
      by_contra hn
      exact avoid s hs (frontier_map_subset p ⟨subset_closure h,hn⟩)
    · exact Or.inr h
  obtain h|h := (isPreconnected_Ioo.image _ hf.continuousOn).subset_or_subset isOpen_interior
    hc.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hsub
  · obtain ⟨ε,hε,hεR,hsmall⟩ := p.exists_small_embedded_completion hi
    have hm := interior_subset (h (mem_image_of_mem f (show ε∈Ioo 0 R from ⟨hε,hεR⟩)))
    obtain ⟨x,hx⟩ := hm
    let z : N × Icc (-ε) 0 := (n,⟨-ε,le_rfl,neg_nonpos.mpr hε.le⟩)
    have he : p.completedMap ε (outer b ε z)=p.completedMap ε (original b ε x) := by
      rw [p.completedMap_outer,p.completedMap_original,hx]
      change p.f.map (b.inclusion n)-(-ε) • p.normal.map n = p.f.boundaryMap n+ε • p.normal.map n
      rw [neg_smul,sub_neg_eq_add]
      change p.f.map (b.inclusion n)+_=p.f.map (p.f.boundary.inclusion n)+_
      rw [p.boundary_eq]
    have hbad : -ε=0 := congrArg (fun v : Completion b ε => v.val.2)
      ((hsmall _ hε.le le_rfl).injective he)
    linarith
  · exact h (mem_image_of_mem f ⟨ht,htR⟩)

private theorem tube_at_outer (p : Point b R) {a : ℝ} (z : N × Icc (-a) 0) :
    p.completedMap a (outer b a z)=normalTube p.f p.normal (z.1,-z.2.val) := by
  rw [p.completedMap_outer]
  simp only [normalTube,neg_smul,sub_eq_add_neg]
  change p.f.map (b.inclusion z.1)+_=p.f.map (p.f.boundary.inclusion z.1)+_
  rw [p.boundary_eq]

/-- Embedded physical material with an injective boundary normal tube has
an embedded closed completion at each interior width. -/
theorem embedded_completion_of_normalTube (p : Point b R) (hi : Function.Injective p.f.map)
    (hTube : InjOn (normalTube p.f p.normal) (univ ×ˢ Ioo (-R) R))
    {a : ℝ} (ha : 0≤a) (haR : a<R) : IsClosedEmbedding (p.completedMap a) := by
  have mixed (x : M) (z : N × Icc (-a) 0)
      (h : p.completedMap a (original b a x)=p.completedMap a (outer b a z)) :
      original b a x=outer b a z := by
    have ht : z.2.val=0 := by
      by_contra hne
      apply outward_ray_avoids_material p hi hTube z.1
        (neg_pos.mpr (lt_of_le_of_ne z.2.property.2 hne)) ((neg_le.mp z.2.property.1).trans_lt haR)
      exact ⟨x,by simpa only [Point.completedMap_original,tube_at_outer] using h⟩
    have hz : outer b a z=original b a (b.inclusion z.1) := Subtype.ext (Prod.ext rfl ht)
    rw [hz,p.completedMap_original,p.completedMap_original] at h
    rw [hz,hi h]
  apply (p.continuous_completedMap a).isClosedEmbedding
  rintro v w he
  obtain ⟨v,rfl⟩ := cover_surjective b a v
  obtain ⟨w,rfl⟩ := cover_surjective b a w
  cases v with
  | inl x =>
    cases w with
    | inl y =>
      change p.completedMap a (original b a x)=p.completedMap a (original b a y) at he
      rw [Point.completedMap_original,Point.completedMap_original] at he
      rw [hi he]
    | inr z => exact mixed x z he
  | inr z =>
    cases w with
    | inl x => exact (mixed x z he.symm).symm
    | inr w =>
      have valid (z : N×Icc (-a) 0) : (z.1,-z.2.val)∈univ ×ˢ Ioo (-R) R :=
        ⟨trivial,(neg_lt_zero.mpr p.positive).trans_le (neg_nonneg.mpr z.2.property.2),
          (neg_le.mp z.2.property.1).trans_lt haR⟩
      change p.completedMap a (outer b a z)=p.completedMap a (outer b a w) at he
      rw [tube_at_outer,tube_at_outer] at he
      have h := hTube (valid z) (valid w) he
      have heq : z=w := Prod.ext (congrArg (fun z : N×ℝ => z.1) h)
        (Subtype.ext (neg_injective (congrArg (fun z : N×ℝ => z.2) h)))
      rw [heq]

end ExtendibilityPaper.SectionNine.MovingAnnuli
