import ExtendibilityPaper.SectionEight.GluedExtensionSources
import ExtendibilityPaper.Quantum.ImmersedSourceRestrictionAncilla

/-! Visible parent registers, absence of duplication on a site-free seam,
and ancilla-preserving witness transport. -/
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
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c

local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary T
variable {r : ℝ} (hr : 0 < r) (hra : r < a)
local notation "Wl" => truncated f.boundary (j := j) (a := a) (2*r) (fun t => -r < t)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)

local notation "strip" => signedWorkingStrip u v hc hc' j j' hj hj' ha haR agree opposite
local notation "VL" => ιL '' visibleRegion f.boundary a
local notation "VR" => ιR '' visibleRegion g.boundary a

theorem visible_parent_ranges :
    letI := (A).chartedSpace
    (VL = range (original B₀ a ∘ Glued.left l k)) ∧ (VR = range (original B₀ a ∘ Glued.right l k)) := by
  letI := (A).chartedSpace
  constructor
  · ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,(embedding_parentPoint (B := B₀) f.boundary L (.inl y)).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,⟨y,rfl⟩,embedding_parentPoint (B := B₀) f.boundary L (.inl y)⟩
  · ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,(embedding_parentPoint (B := B₀) g.boundary T (.inl y)).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,⟨y,rfl⟩,embedding_parentPoint (B := B₀) g.boundary T (.inl y)⟩

theorem half_strips_visible :
    letI := (A).chartedSpace
    (strip (-r) 0 ⊆ VL) ∧ (strip 0 r ⊆ VR) := by
  letI := (A).chartedSpace
  obtain ⟨hl,hr'⟩ := visible_parent_ranges u v hc hc' j j' hj hj' ha haR agree opposite
  rw [hl,hr']
  constructor
  · rintro _ ⟨p,⟨_,hp⟩,rfl⟩
    exact ⟨_,congrArg (original B₀ a) ((c).chart_lower ⟨p,hp.le⟩).symm⟩
  · rintro _ ⟨p,⟨hp,_⟩,rfl⟩
    exact ⟨_,congrArg (original B₀ a) ((c).chart_upper ⟨p,hp⟩).symm⟩

/-- Overlapping Euclidean sheets still have distinct occurrences. Only a
spin lying on the identified zero-height surface could belong to both
original registers. -/
theorem visible_parent_sites_disjoint :
    letI := (A).chartedSpace
    ∀ [CompactSpace (Completion B₀ a)] {H : AmbientSpinSystem (Ambient d)} (s : Source H (Completion B₀ a)),
      (∀ x, s.map x = extendedMap G₀ ν a x) →
      (∀ z i, f.boundaryMap (j z) ≠ H.position i) →
      Disjoint (s.regionSites VL) (s.regionSites VR) := by
  letI := (A).chartedSpace
  intro _ H s hs hseam
  obtain ⟨hl,hr'⟩ := visible_parent_ranges u v hc hc' j j' hj hj' ha haR agree opposite
  rw [hl,hr']
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  obtain ⟨x,hx⟩ := (s.mem_regionSites _ _).mp hi
  obtain ⟨y,hy⟩ := (s.mem_regionSites _ _).mp hi'
  have he := original_injective B₀ a (hx.trans hy.symm)
  obtain ⟨z,hz,_⟩ := (Glued.left_eq_right_iff l k).mp he
  apply hseam z i.val.1
  have hphys := (hs i.val.2).symm.trans i.property
  rw [← hx] at hphys
  change extendedMap G₀ ν a (original B₀ a (Glued.left l k x)) = _ at hphys
  rw [extendedMap_original,←hz] at hphys
  exact hphys

/-- The standard source embedding and partial-trace channels also transport
a consistent witness correlated with an arbitrary finite spectator. -/
theorem consistent_truncated_image_ancilla {E P Q : Type*} [MetricSpace E] [ProperSpace E]
    {H₀ : AmbientSpinSystem E} [TopologicalSpace P] [TopologicalSpace Q]
    [CompactSpace P] [CompactSpace Q] {p : Source H₀ P} {q : Source H₀ Q}
    (e : SourceEmbedding p q) (he : IsEmbedding e.map) {W V : Set P} (hVW : V ⊆ W)
    {U : Set E} {R₀ r₀ : ℝ} (data : BallDataOn H₀ U R₀) (hr₀ : r₀ ≤ R₀)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × p.RegionBasis W))
    (hρ : IsConsistentOn p data W r₀ hr₀ (Source.ptQ Z ρ)) :
    IsConsistentOn q data (e.map '' V) r₀ hr₀ (Source.ptQ Z
      (((e.toTarget V).ancilla Z).mapState (((p.restriction hVW).ancilla Z).mapState ρ))) := by
  rw [Source.ptQ_ancilla,Source.ptQ_ancilla]
  exact consistent_truncated_image e he hVW data hr₀ _ hρ

end ExtendibilityPaper.SectionEight
