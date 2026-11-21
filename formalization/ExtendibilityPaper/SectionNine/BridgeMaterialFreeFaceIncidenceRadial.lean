import ExtendibilityPaper.SectionNine.BridgeMaterialFreeFaceIncidenceSeam
import ExtendibilityPaper.SectionNine.BridgeMaterialFootProjectionRadial

/-! The incidence of the boundary of the source with the inner sphere of an
annular piece, and the radial parameter of the rim without incidence
hypotheses.

For a `ThreePieceSource` on a manifold `M` modelled on the closed
half-space with closed boundary, and a tame inner disk:

* `mem_boundary_iff_not_faceInterior`: a point of the annular piece on the
  inner sphere is a boundary point of `M` exactly when its position is not
  in the relative interior of the attaching disk;
* `boundary_inner_sphere_eq`: the positions of the boundary points of `M`
  in the annular piece on the inner sphere are exactly the inner sphere
  without the relative interior of the attaching disk;
* `source_incidence`: for a function `r` on the inner sphere which is
  positive exactly on that relative interior, the two hypotheses `freeSide`
  and `faceSide` of `exists_rim_radial_parameter`;
* `exists_rim_radial_parameter_of_source`: that theorem for the annular
  piece of a source whose physical position is the immersion, without the
  two hypotheses. -/
noncomputable section
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open TameParameterSpace WorkingCollar ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut
variable {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m+1)) M] (T : ThreePieceSource m M) (i : Bool)

/-- **Boundary points on the inner sphere.** -/
theorem mem_boundary_iff_not_faceInterior (closedB : IsClosed ((𝓡∂ (m+1)).boundary M)) {s : ℝ}
    (tame : (T.inner i).IsTameBoundary s) {x : M} (hx : x∈T.ann i)
    (hS : T.pos x∈frontier (T.inner i).image) :
    x∈(𝓡∂ (m+1)).boundary M ↔ T.pos x∉faceInterior T i := by
  obtain ⟨hs,ν,-,tubeG⟩ := id tame
  exact ⟨fun hB hint => notMem_boundary_of_faceInterior T i ν hs tubeG hx hint hB,
    fun out => mem_boundary_of_not_faceInterior T i closedB hx hS out⟩

/-- **The boundary on the inner sphere is the complement of the relative
interior of the attaching disk.** -/
theorem boundary_inner_sphere_eq (closedB : IsClosed ((𝓡∂ (m+1)).boundary M)) {s : ℝ}
    (tame : (T.inner i).IsTameBoundary s) :
    T.pos '' {x | x∈T.ann i ∧ T.pos x∈frontier (T.inner i).image ∧
      x∈(𝓡∂ (m+1)).boundary M}=frontier (T.inner i).image \ faceInterior T i := by
  ext σ
  constructor
  · rintro ⟨x,⟨hx,hS,hB⟩,rfl⟩
    exact ⟨hS,(mem_boundary_iff_not_faceInterior T i closedB tame hx hS).mp hB⟩
  · rintro ⟨hS,out⟩
    obtain ⟨x,hx,rfl⟩ : σ∈T.pos '' T.ann i := by
      rw [T.shell i]
      exact sphere_subset_shell T i hS
    exact ⟨x,⟨hx,hS,(mem_boundary_iff_not_faceInterior T i closedB tame hx hS).mpr out⟩,rfl⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (m+1-1)) N] [CompactSpace M]
  [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 (m+1-1)) ∞ N]

/-- **The two incidence hypotheses of the radial parameter.** -/
theorem source_incidence (b : SmoothBoundary (m+1) M N) {s : ℝ}
    (tame : (T.inner i).IsTameBoundary s) (r : Ambient (m+1) → ℝ)
    (hr : ∀ σ∈frontier (T.inner i).image, 0 < r σ ↔ σ∈faceInterior T i) :
    (∀ n, b.inclusion n∈T.ann i → T.pos (b.inclusion n)∈frontier (T.inner i).image →
      r (T.pos (b.inclusion n)) ≤ 0) ∧
    (∀ σ∈frontier (T.inner i).image, r σ ≤ 0 →
      ∃ n, b.inclusion n∈T.ann i ∧ T.pos (b.inclusion n)=σ) := by
  have : CompactSpace N := b.compactSpace
  have closedB : IsClosed ((𝓡∂ (m+1)).boundary M) := by
    rw [←b.range_eq]
    exact (isCompact_range b.embedding.continuous).isClosed
  constructor
  · intro n hn hS
    by_contra pos
    rw [not_le] at pos
    have hB : b.inclusion n∈(𝓡∂ (m+1)).boundary M := by
      rw [←b.range_eq]
      exact mem_range_self n
    exact (mem_boundary_iff_not_faceInterior T i closedB tame hn hS).mp hB ((hr _ hS).mp pos)
  · intro σ hS le
    have out : σ∉faceInterior T i := fun h => by linarith [(hr σ hS).mpr h]
    obtain ⟨x,hx,rfl⟩ : σ∈T.pos '' T.ann i := by
      rw [T.shell i]
      exact sphere_subset_shell T i hS
    have hB := (mem_boundary_iff_not_faceInterior T i closedB tame hx hS).mpr out
    rw [←b.range_eq] at hB
    obtain ⟨n,rfl⟩ := hB
    exact ⟨n,hx,rfl⟩

variable {b : SmoothBoundary (m+1) M N} {R : ℝ} (p : Point b R)

/-- **The radial parameter of the rim, without incidence hypotheses.** -/
theorem exists_rim_radial_parameter_of_source (hpos : T.pos=p.f.map) {s : ℝ}
    (tame : (T.inner i).IsTameBoundary s) (r : Ambient (m+1) → ℝ)
    (cr : ContinuousOn r (frontier (T.inner i).image))
    (hr : ∀ σ∈frontier (T.inner i).image, 0 < r σ ↔ σ∈faceInterior T i) :
    ∃ (ρ : N → ℝ) (δ₀ : ℝ) (W U : Set N) (ε : ℝ),
      Continuous ρ ∧ 0 < δ₀ ∧ IsOpen W ∧ W ⊆ U ∧ RimNormalForm p (T.ann i) (T.inner i) U ε ∧
      ContMDiffOn (𝓡 (m+1-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p (T.inner i)) U ∧
      IsCompact {n | b.inclusion n ∈ T.ann i ∧
        p.f.map (b.inclusion n) ∈ frontier (T.inner i).image} ∧
      (∀ n, ρ n ≤ 0 ↔ b.inclusion n ∈ T.ann i ∧
        p.f.map (b.inclusion n) ∈ frontier (T.inner i).image) ∧
      (∀ n, 0 < ρ n → ρ n ≤ δ₀ → p.f.map (b.inclusion n) ∉ frontier (T.inner i).image) ∧
      (∀ n, ρ n < 2*δ₀ → n ∈ W) ∧
      ∀ n ∈ W, ρ n = r (rimFoot p (T.inner i) n) := by
  obtain ⟨freeSide,faceSide⟩ := source_incidence T i b tame r hr
  rw [hpos] at freeSide faceSide
  exact exists_rim_radial_parameter p (T.isCompact_ann i) (hpos ▸ T.injOn_ann i) (T.inner i)
    (hpos ▸ T.shell i) tame (T.nested i) r cr freeSide faceSide

end ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence.boundary_inner_sphere_eq
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence.source_incidence
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.FreeFaceIncidence.exists_rim_radial_parameter_of_source
