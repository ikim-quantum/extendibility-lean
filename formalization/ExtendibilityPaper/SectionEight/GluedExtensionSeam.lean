import ExtendibilityPaper.SectionEight.GluedExtensionWitness
import ExtendibilityPaper.SectionEight.CompletedSeamCover
import ExtendibilityPaper.Quantum.BoundaryGluing

/-! Exact half-open seam and visible sources on the common enlarged
immersion. The signed chart is injective on source occurrences even
when its Euclidean image has overlapping sheets. -/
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

/-- The image of the given half-open interval in the common original source,
viewed inside the genuine outer working source. -/
def signedWorkingStrip (lo hi : ℝ) :
    letI := (A).chartedSpace
    Set (Completion B₀ a) := by
  letI := (A).chartedSpace
  exact (original B₀ a ∘ (c).chart) '' {p : Slab N a | lo ≤ p.2.val ∧ p.2.val < hi}

local notation "strip" => signedWorkingStrip u v hc hc' j j' hj hj' ha haR agree opposite

include hr hra in
theorem glued_extension_overlap :
    letI := (A).chartedSpace
    (ιL '' Wl) ∩ (ιR '' Wr) = strip (-r) r := by
  classical
  letI := (A).chartedSpace
  obtain ⟨hL,hR⟩ := glued_extension_cuts u v hc hc' j j' hj hj' ha haR agree opposite hr hra
  have hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  have hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  rw [hL,hR]
  ext x
  constructor
  · rintro ⟨⟨_,hp⟩,_,hm⟩
    change (c).height x.val.1 < r at hp
    change -r ≤ (c).height x.val.1 at hm
    have hzero : x.val.2 = 0 := by
      rcases x.property with h | ⟨⟨s,hs⟩,_⟩
      · exact h
      rw [←hs] at hm hp
      rcases s with s|s
      · change -r ≤ (c).height (Glued.left l k (f.boundary.inclusion s.val)) at hm
        rw [retained_height_left u v j j' hj hj' ha haR s] at hm; linarith
      · change (c).height (Glued.right l k (g.boundary.inclusion s.val)) < r at hp
        rw [retained_height_right u v j j' hj hj' ha haR s] at hp; linarith
    have hchart : x.val.1 ∈ range (c).chart := by
      by_contra h
      simp only [Collars.height,dite_eq_right h] at hp hm
      split at hp <;> rename_i hh <;> simp only [hh,ite_true,ite_false] at hm <;> linarith
    obtain ⟨p,he⟩ := hchart
    rw [←he,(c).height_chart hl hk] at hp hm
    exact ⟨p,⟨hm,hp⟩,Subtype.ext (Prod.ext he hzero.symm)⟩
  · rintro ⟨p,⟨hm,hp⟩,rfl⟩
    have hw : original B₀ a ((c).chart p) ∈ witnessRegion B₀ a (2*r) := by change -(2*r) < 0; linarith
    have ht := (c).height_chart hl hk p
    exact ⟨⟨hw,ht.trans_lt hp⟩,hw,hm.trans_eq ht.symm⟩

include hr hra in
theorem glued_extension_seamSplit :
    letI := (A).chartedSpace
    ∀ [CompactSpace (Completion B₀ a)] {H : AmbientSpinSystem (Ambient d)} (s : Source H (Completion B₀ a)),
      s.SeamSplit (ιL '' Wl) (ιR '' Wr) (strip (-r) 0) (strip 0 r) := by
  letI := (A).chartedSpace
  intro _ H s
  have hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  have hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  have inj := (original_injective B₀ a).comp ((c).closedEmbedding hl hk).injective
  have hs := glued_extension_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr hra
  constructor
  · rw [hs,←s.regionSites_union]
    congr 1
    ext x
    constructor
    · rintro ⟨p,⟨hm,hp⟩,rfl⟩
      by_cases h : p.2.val < 0
      · exact Or.inl ⟨p,⟨hm,h⟩,rfl⟩
      · exact Or.inr ⟨p,⟨le_of_not_gt h,hp⟩,rfl⟩
    · rintro (⟨p,⟨hm,hp⟩,rfl⟩|⟨p,⟨hm,hp⟩,rfl⟩)
      · exact ⟨p,⟨hm,hp.trans hr⟩,rfl⟩
      · exact ⟨p,⟨(neg_nonpos.mpr hr.le).trans hm,hp⟩,rfl⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨p,⟨_,hp⟩,he⟩ := (s.mem_regionSites _ _).mp hi
    obtain ⟨q,⟨hq,_⟩,he'⟩ := (s.mem_regionSites _ _).mp hi'
    have hh := inj (he.trans he'.symm)
    exact hp.not_ge (hh ▸ hq)

theorem glued_visible_union :
    letI := (A).chartedSpace
    ιL '' visibleRegion f.boundary a ∪ ιR '' visibleRegion g.boundary a = visibleRegion B₀ a := by
  letI := (A).chartedSpace
  ext x
  constructor
  · rintro (⟨_,⟨y,rfl⟩,rfl⟩|⟨_,⟨y,rfl⟩,rfl⟩)
    · exact ⟨_,(embedding_parentPoint (B := B₀) f.boundary L (.inl y)).symm⟩
    · exact ⟨_,(embedding_parentPoint (B := B₀) g.boundary T (.inl y)).symm⟩
  · rintro ⟨y,rfl⟩
    induction y using Quotient.inductionOn with
    | _ y =>
      cases y with
      | inl y => exact Or.inl ⟨_,⟨y,rfl⟩,embedding_parentPoint (B := B₀) f.boundary L (.inl y)⟩
      | inr y => exact Or.inr ⟨_,⟨y,rfl⟩,embedding_parentPoint (B := B₀) g.boundary T (.inl y)⟩

include hr in
theorem glued_truncated_ball_cover (h2 : 2*r < a) :
    letI := (A).chartedSpace
    ∀ [CompactSpace (Completion B₀ a)] {H : AmbientSpinSystem (Ambient d)} (s : Source H (Completion B₀ a)),
      (∀ x, s.map x = extendedMap G₀ ν a x) → ∀ U R₀,
      AdmittedBallsInOnePart s U R₀ r (ιL '' Wl) (ιR '' Wr) := by
  letI := (A).chartedSpace
  intro _ H s hs U R₀
  obtain ⟨hL,hR⟩ := glued_extension_cuts u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith)
  rw [hL,hR]
  exact completed_admitted_cut_cover u v hc hc' j j' hj hj' ha haR agree opposite hr h2 a s ν hs U _ R₀

end ExtendibilityPaper.SectionEight
