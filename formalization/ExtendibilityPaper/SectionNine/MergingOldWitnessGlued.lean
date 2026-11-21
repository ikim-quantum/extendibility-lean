import ExtendibilityPaper.SectionEight.ShellGlued

/-! # Physical positions on the glued working source

For the glued working source of Section 8, formed from two tame parents, the
physical map on original points is the glued physical map. Each parent is
placed by its own sheet of the quotient. The signed seam chart at height `s`
over a seam parameter is the point at signed normal height `s` along the
normal of the right parent, pointing into the right parent for `s > 0`.

A subset of the glued quotient on which the glued physical map is injective
is an embedded region of the glued working source with the same image. In
particular a section of the glued physical map over a physical set is such a
region with that set as image. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
namespace ExtendibilityPaper.SectionEight
open Set Topology Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide ExtensionPair
  ImmersedConstraints
open TameParameterSpace TameStateFamily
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
local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary T
local notation "strip" => signedWorkingStrip u v hc hc' j j' hj hj' ha haR agree opposite

/-- On original points the extended glued map is the glued physical map. -/
theorem glued_extendedMap_original (x : Glued l k) :
    letI := (A).chartedSpace
    extendedMap G₀ ν a (original B₀ a x)=Glued.physicalMap l k f.map g.map agree x := by
  letI := (A).chartedSpace
  rw [extendedMap_original]
  rfl

/-- The left parent is placed by the left sheet of the quotient. -/
theorem left_embedding_original (x : M) :
    letI := (A).chartedSpace
    ιL (original f.boundary a x)=original B₀ a (Glued.left l k x) := by
  letI := (A).chartedSpace
  exact embedding_parentPoint (B := B₀) f.boundary L (.inl x)

/-- The right parent is placed by the right sheet of the quotient. -/
theorem right_embedding_original (y : M') :
    letI := (A).chartedSpace
    ιR (original g.boundary a y)=original B₀ a (Glued.right l k y) := by
  letI := (A).chartedSpace
  exact embedding_parentPoint (B := B₀) g.boundary T (.inl y)

/-- **The seam chart in physical space.** The point of the signed seam chart
at height `s` over the seam parameter `z` is at signed normal height `s`
along the inward direction of the right parent. -/
theorem glued_extendedMap_seamChart (z : N) (s : Icc (-a) a) :
    letI := (A).chartedSpace
    extendedMap G₀ ν a (original B₀ a ((c).chart (z,s)))=
      g.boundaryMap (j' z)-s.val • n'.map (j' z) := by
  letI := (A).chartedSpace
  have band : -s.val ∈ Icc (-a) a := ⟨by linarith [s.property.2],by linarith [s.property.1]⟩
  have pos := right_shell_position u v hc hc' j j' hj hj' ha haR agree opposite z (-s.val) band
  have same : (⟨-(-s.val),by constructor <;> linarith [band.1,band.2]⟩ : Icc (-a) a)=s :=
    Subtype.ext (neg_neg s.val)
  rw [same] at pos
  rw [←pos,right_extension_physical u v hc hc' j j' hj hj' ha haR agree opposite,
    shellPlacement_physical v ha haR _ band]
  change g.boundaryMap (j' z)+(-s.val) • n'.map (j' z)=_
  rw [neg_smul,sub_eq_add_neg]

/-- The image of a signed seam strip. -/
theorem glued_extendedMap_strip (lo hi : ℝ) :
    letI := (A).chartedSpace
    extendedMap G₀ ν a '' strip lo hi=
      {p | ∃ (z : N) (s : Icc (-a) a), lo ≤ s.val ∧ s.val < hi ∧
        p=g.boundaryMap (j' z)-s.val • n'.map (j' z)} := by
  letI := (A).chartedSpace
  ext p
  constructor
  · rintro ⟨_,⟨⟨z,s⟩,hs,rfl⟩,rfl⟩
    exact ⟨z,s,hs.1,hs.2,
      glued_extendedMap_seamChart u v hc hc' j j' hj hj' ha haR agree opposite z s⟩
  · rintro ⟨z,s,h1,h2,rfl⟩
    exact ⟨_,⟨(z,s),⟨h1,h2⟩,rfl⟩,
      glued_extendedMap_seamChart u v hc hc' j j' hj hj' ha haR agree opposite z s⟩

/-- A subset of the quotient is a region of original points of the glued
completion with the image of the glued physical map. -/
theorem glued_extendedMap_image_original (K : Set (Glued l k)) :
    letI := (A).chartedSpace
    extendedMap G₀ ν a '' (original B₀ a '' K)=Glued.physicalMap l k f.map g.map agree '' K := by
  letI := (A).chartedSpace
  rw [image_image]
  exact image_congr fun x _ =>
    glued_extendedMap_original u v hc hc' j j' hj hj' ha haR agree opposite x

/-- Injectivity of the glued physical map on a subset of the quotient is
injectivity of the extended map on the corresponding original points. -/
theorem glued_extendedMap_injOn_original {K : Set (Glued l k)}
    (inj : InjOn (Glued.physicalMap l k f.map g.map agree) K) :
    letI := (A).chartedSpace
    InjOn (extendedMap G₀ ν a) (original B₀ a '' K) := by
  letI := (A).chartedSpace
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  rw [glued_extendedMap_original u v hc hc' j j' hj hj' ha haR agree opposite,
    glued_extendedMap_original u v hc hc' j j' hj hj' ha haR agree opposite] at he
  rw [inj hx hy he]

/-- **A physical section is an embedded region.** If `sec` is a section of
the glued physical map over a physical set `V`, the original points over its
range form a visible region on which the extended map is injective with
image `V`. -/
theorem glued_section_region {V : Set (Ambient d)} (sec : ↥V → Glued l k)
    (phys : ∀ x, Glued.physicalMap l k f.map g.map agree (sec x)=x.val) :
    letI := (A).chartedSpace
    original B₀ a '' range sec ⊆ visibleRegion B₀ a ∧
      InjOn (extendedMap G₀ ν a) (original B₀ a '' range sec) ∧
      extendedMap G₀ ν a '' (original B₀ a '' range sec)=V := by
  letI := (A).chartedSpace
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  · apply glued_extendedMap_injOn_original u v hc hc' j j' hj hj' ha haR agree opposite
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    rw [phys,phys] at he
    rw [Subtype.ext he]
  · rw [glued_extendedMap_image_original u v hc hc' j j' hj hj' ha haR agree opposite]
    ext p
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      rw [phys]
      exact x.property
    · intro hp
      exact ⟨sec ⟨p,hp⟩,mem_range_self _,phys ⟨p,hp⟩⟩

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
variable (H : AmbientSpinSystem (Ambient d))
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR
local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H

/-- The working source of a parent has the extended map as physical map. -/
theorem workingSource_map_eq (x : Completion g.boundary a) :
    (sR).map x=extendedMap g n' a x := rfl

/-- The glued working source has the extended glued map as physical map. -/
theorem gluedWorkingSource_map_eq :
    letI := (A).chartedSpace
    ∀ x : Completion B₀ a, (sG).map x=extendedMap G₀ ν a x := by
  letI := (A).chartedSpace
  exact fun _ => rfl

/-- The right parent's visible region inside the glued completion is the
set of original points over the right sheet. -/
theorem right_visible_eq :
    letI := (A).chartedSpace
    (eR).map '' visibleRegion g.boundary a=original B₀ a '' range (Glued.right l k) := by
  letI := (A).chartedSpace
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,mem_range_self y,
      (right_embedding_original u v hc hc' j j' hj hj' ha haR agree opposite y).symm⟩
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,⟨y,rfl⟩,right_embedding_original u v hc hc' j j' hj hj' ha haR agree opposite y⟩

/-- The left parent's visible region inside the glued completion is the set
of original points over the left sheet. -/
theorem left_visible_eq :
    letI := (A).chartedSpace
    (eL).map '' visibleRegion f.boundary a=original B₀ a '' range (Glued.left l k) := by
  letI := (A).chartedSpace
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,mem_range_self y,
      (left_embedding_original u v hc hc' j j' hj hj' ha haR agree opposite y).symm⟩
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,⟨y,rfl⟩,left_embedding_original u v hc hc' j j' hj hj' ha haR agree opposite y⟩

end ExtendibilityPaper.SectionEight

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionEight.glued_extendedMap_original,
      ``ExtendibilityPaper.SectionEight.glued_extendedMap_seamChart,
      ``ExtendibilityPaper.SectionEight.glued_extendedMap_strip,
      ``ExtendibilityPaper.SectionEight.glued_section_region,
      ``ExtendibilityPaper.SectionEight.gluedWorkingSource_map_eq,
      ``ExtendibilityPaper.SectionEight.right_visible_eq,
      ``ExtendibilityPaper.SectionEight.left_visible_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
