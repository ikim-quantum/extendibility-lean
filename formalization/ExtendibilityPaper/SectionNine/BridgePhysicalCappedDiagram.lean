import ExtendibilityPaper.SectionNine.BridgeAttachmentPuncturedQuotient

/-! A capped material manifold covered by three disks is the three-disk
attachment.

The capped manifold is an arbitrary Hausdorff space `C`. A `CappedDiagram`
on it consists of three continuous injective maps of the closed unit ball
into `C`: the middle disk `mid` and the two ends `tip i`. Their images cover
`C`, the two ends are disjoint, and a point of the middle disk equals a
point of end `i` exactly when the two points are `f i x` and `h i x` for one
face parameter `x`. The three disks are parametrized independently. Nothing
else relates them, and no smooth structure on `C` enters.

These are the hypotheses of the quotient and no more: the three maps descend
to a continuous bijection `Attachment f h → C`, the quotient is compact and
`C` is Hausdorff, so the bijection is a homeomorphism `D.homeomorph`. It is
`mid` on the middle disk and `tip i` on end `i`. Compactness of `C` and
closedness of the three images are conclusions.

Holes are smooth disks `X i` strictly inside the ends. The homeomorphism
maps the open hole, its labeled boundary and the annular piece of end `i`
onto the images under `tip i` of the corresponding subsets of the ball, and
the punctured attachment onto the complement in `C` of the two open holes.

The material manifold before capping is a space `M` with an embedding into
`C` whose image is that complement. Then the punctured attachment is
homeomorphic to `M` itself by `K.materialHomeomorph`, and every labeled
subset of the attachment corresponds to its preimage in `M`. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "V" => Ambient (m+1)

/-- Three independently parametrized closed disks covering a space `C`, glued
exactly along the two faces of the attaching diagram `f`, `h`. -/
structure CappedDiagram (f h : Bool → RoundBall.Source m → S) (C : Type*)
    [TopologicalSpace C] where
  mid : RoundBall.Source (m+1) → C
  tip : Bool → RoundBall.Source (m+1) → C
  continuous_mid : Continuous mid
  continuous_tip : ∀ i, Continuous (tip i)
  injective_mid : Injective mid
  injective_tip : ∀ i, Injective (tip i)
  cover : ∀ c, c ∈ range mid ∨ ∃ i, c ∈ range (tip i)
  apart : ∀ v w, tip false v ≠ tip true w
  attach : ∀ i v w, mid v = tip i w ↔
    ∃ x, v = RoundBall.boundaryInclusion (m+1) (f i x) ∧
      w = RoundBall.boundaryInclusion (m+1) (h i x)

namespace CappedDiagram
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)} {C : Type*}
  [TopologicalSpace C]

/-! ### Consequences for the attaching diagram -/

/-- The two faces of the middle disk are disjoint. -/
theorem disjoint_faces (D : CappedDiagram f h C) :
    Disjoint (range (f false)) (range (f true)) := by
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
  have e₁ := (D.attach false _ _).mpr ⟨x,rfl,rfl⟩
  have e₂ := (D.attach true _ _).mpr ⟨y,rfl,rfl⟩
  rw [eq] at e₂
  exact D.apart _ _ (e₁.symm.trans e₂)

/-- Two parameters have the same point on the middle face exactly when they
have the same point on the face of the end. -/
theorem face_eq_iff (D : CappedDiagram f h C) (i : Bool) (x y : RoundBall.Source m) :
    f i x = f i y ↔ h i x = h i y := by
  have ex := (D.attach i _ _).mpr ⟨x,rfl,rfl⟩
  have ey := (D.attach i _ _).mpr ⟨y,rfl,rfl⟩
  constructor
  · intro eq
    rw [eq] at ex
    exact (RoundBall.boundaryInclusion_embedding (m+1)).injective
      (D.injective_tip i (ex.symm.trans ey))
  · intro eq
    rw [eq] at ex
    exact (RoundBall.boundaryInclusion_embedding (m+1)).injective
      (D.injective_mid (ex.trans ey.symm))

/-! ### The glued map -/

/-- The three parametrizations on the disjoint union of the three disks. -/
def diskMap (D : CappedDiagram f h C) : Disks m → C :=
  Sum.elim D.mid (fun q => D.tip q.1 q.2)

theorem continuous_diskMap (D : CappedDiagram f h C) : Continuous D.diskMap := by
  refine continuous_sum_dom.2 ⟨D.continuous_mid,?_⟩
  rw [continuous_prod_of_discrete_left]
  exact fun i => D.continuous_tip i

theorem diskMap_seam (D : CappedDiagram f h C) (a b : Disks m) (r : Seam f h a b) :
    D.diskMap a = D.diskMap b := by
  obtain ⟨i,x⟩ := r
  exact (D.attach i _ _).mpr ⟨x,rfl,rfl⟩

/-- Two points of the three disks with the same position in `C` are glued by
the seam. -/
theorem quot_eq_of_diskMap_eq (D : CappedDiagram f h C) {a b : Disks m}
    (e : D.diskMap a = D.diskMap b) : Quot.mk (Seam f h) a = Quot.mk _ b := by
  rcases a with v | ⟨i,v⟩ <;> rcases b with w | ⟨j,w⟩
  · rw [D.injective_mid e]
  · obtain ⟨x,rfl,rfl⟩ := (D.attach j v w).mp e
    exact Quot.sound (Seam.glue j x)
  · obtain ⟨x,rfl,rfl⟩ := (D.attach i w v).mp e.symm
    exact (Quot.sound (Seam.glue i x)).symm
  · change D.tip i v = D.tip j w at e
    cases i <;> cases j
    · rw [D.injective_tip false e]
    · exact absurd e (D.apart v w)
    · exact absurd e.symm (D.apart w v)
    · rw [D.injective_tip true e]

/-- The glued map of the attachment into the capped space. -/
def map (D : CappedDiagram f h C) : Attachment f h → C :=
  Quot.lift D.diskMap D.diskMap_seam

theorem continuous_map (D : CappedDiagram f h C) : Continuous D.map :=
  continuous_quot_lift _ D.continuous_diskMap

theorem bijective_map (D : CappedDiagram f h C) : Bijective D.map := by
  constructor
  · intro a b
    induction a using Quot.inductionOn with | _ a => ?_
    induction b using Quot.inductionOn with | _ b => ?_
    exact D.quot_eq_of_diskMap_eq
  · intro c
    rcases D.cover c with ⟨v,hv⟩ | ⟨i,v,hv⟩
    · exact ⟨Quot.mk _ (Sum.inl v),hv⟩
    · exact ⟨Quot.mk _ (Sum.inr (i,v)),hv⟩

/-- The canonical homeomorphism of the three-disk attachment onto the capped
space. -/
def homeomorph [T2Space C] (D : CappedDiagram f h C) : Attachment f h ≃ₜ C :=
  haveI : CompactSpace (RoundBall.Source (m+1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective D.map D.bijective_map)
    D.continuous_map

variable [T2Space C] (D : CappedDiagram f h C)

theorem homeomorph_mk (a : Disks m) : D.homeomorph (Quot.mk _ a) = D.diskMap a := rfl

/-- On the middle disk the homeomorphism is the middle parametrization. -/
theorem homeomorph_middle {v : V} (hv : v ∈ closedBall (0:V) 1) :
    D.homeomorph (Attachment.middle f h v) = D.mid ⟨v,hv⟩ := by
  change D.map (Quot.mk _ (Sum.inl (RoundBall.sourceRetraction (m+1) v))) = _
  rw [RoundBall.sourceRetraction_of_mem (m+1) hv]
  rfl

/-- On each end the homeomorphism is the parametrization of that end. -/
theorem homeomorph_tip (i : Bool) {v : V} (hv : v ∈ closedBall (0:V) 1) :
    D.homeomorph (Attachment.tip f h i v) = D.tip i ⟨v,hv⟩ := by
  change D.map (Quot.mk _ (Sum.inr (i,RoundBall.sourceRetraction (m+1) v))) = _
  rw [RoundBall.sourceRetraction_of_mem (m+1) hv]
  rfl

theorem homeomorph_symm_mid (v : RoundBall.Source (m+1)) :
    D.homeomorph.symm (D.mid v) = Attachment.middle f h v.val := by
  rw [Homeomorph.symm_apply_eq,D.homeomorph_middle v.property]

theorem homeomorph_symm_tip (i : Bool) (v : RoundBall.Source (m+1)) :
    D.homeomorph.symm (D.tip i v) = Attachment.tip f h i v.val := by
  rw [Homeomorph.symm_apply_eq,D.homeomorph_tip i v.property]

/-! ### Conclusions on the capped space -/

include D in
/-- The capped space is compact. -/
theorem compactSpace : CompactSpace C :=
  haveI : CompactSpace (RoundBall.Source (m+1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  D.homeomorph.compactSpace

/-- The middle disk is a closed topological disk in the capped space. -/
theorem isClosedEmbedding_mid : IsClosedEmbedding D.mid :=
  haveI : CompactSpace (RoundBall.Source (m+1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  D.continuous_mid.isClosedEmbedding D.injective_mid

/-- Each end is a closed topological disk in the capped space. -/
theorem isClosedEmbedding_tip (i : Bool) : IsClosedEmbedding (D.tip i) :=
  haveI : CompactSpace (RoundBall.Source (m+1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  (D.continuous_tip i).isClosedEmbedding (D.injective_tip i)

/-- Two capped spaces with diagrams over the same attaching maps are
homeomorphic by a map which respects the three parametrizations. -/
theorem exists_unique_comparison {C' : Type*} [TopologicalSpace C'] [T2Space C']
    (D' : CappedDiagram f h C') :
    ∃ Θ : C ≃ₜ C', (∀ v, Θ (D.mid v) = D'.mid v) ∧ ∀ i v, Θ (D.tip i v) = D'.tip i v := by
  refine ⟨D.homeomorph.symm.trans D'.homeomorph,fun v => ?_,fun i v => ?_⟩
  · change D'.homeomorph (D.homeomorph.symm (D.mid v)) = _
    rw [D.homeomorph_symm_mid,D'.homeomorph_middle v.property]
  · change D'.homeomorph (D.homeomorph.symm (D.tip i v)) = _
    rw [D.homeomorph_symm_tip,D'.homeomorph_tip i v.property]

/-! ### Images of subsets of the disks -/

/-- The homeomorphism on a subset of the middle disk. -/
theorem image_middle {W : Set V} (sub : W ⊆ closedBall (0:V) 1) :
    D.homeomorph '' (Attachment.middle f h '' W) = D.mid '' (Subtype.val ⁻¹' W) := by
  ext c
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨⟨v,sub hv⟩,hv,(D.homeomorph_middle (sub hv)).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v.val,hv,rfl⟩,D.homeomorph_middle v.property⟩

/-- The homeomorphism on a subset of one end. -/
theorem image_tip (i : Bool) {W : Set V} (sub : W ⊆ closedBall (0:V) 1) :
    D.homeomorph '' (Attachment.tip f h i '' W) = D.tip i '' (Subtype.val ⁻¹' W) := by
  ext c
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨⟨v,sub hv⟩,hv,(D.homeomorph_tip i (sub hv)).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v.val,hv,rfl⟩,D.homeomorph_tip i v.property⟩

end CappedDiagram

/-! ### Holes and labels in the capped space -/

variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)} {C : Type*}
  [TopologicalSpace C]

/-- The open hole of end `i` in the capped space. -/
def CappedDiagram.hole (D : CappedDiagram f h C) (i : Bool) (X : SmoothDiskEmbedding (m+1)) :
    Set C :=
  D.tip i '' (Subtype.val ⁻¹' interior X.image)

/-- The labeled boundary of the hole of end `i` in the capped space. -/
def CappedDiagram.holeBoundary (D : CappedDiagram f h C) (i : Bool)
    (X : SmoothDiskEmbedding (m+1)) : Set C :=
  D.tip i '' (Subtype.val ⁻¹' frontier X.image)

/-- The annular piece of end `i` in the capped space. -/
def CappedDiagram.annulus (D : CappedDiagram f h C) (i : Bool) (X : SmoothDiskEmbedding (m+1)) :
    Set C :=
  D.tip i '' (Subtype.val ⁻¹' (closedBall (0:V) 1 \ interior X.image))

/-- The capped space with both open holes removed. -/
def CappedDiagram.material (D : CappedDiagram f h C) (X : Bool → SmoothDiskEmbedding (m+1)) :
    Set C :=
  {c | ∀ i, c ∉ D.hole i (X i)}

namespace CappedDiagram
variable [T2Space C] (D : CappedDiagram f h C)

/-- The homeomorphism maps each open hole of the attachment onto the open hole
of the capped space. -/
theorem image_hole (i : Bool) {X : SmoothDiskEmbedding (m+1)}
    (inside : X.image ⊆ ball (0:V) 1) :
    D.homeomorph '' Attachment.hole f h i X = D.hole i X :=
  D.image_tip i (interior_subset.trans (inside.trans ball_subset_closedBall))

/-- The homeomorphism maps each labeled hole boundary onto the labeled
boundary in the capped space. -/
theorem image_holeBoundary (i : Bool) {X : SmoothDiskEmbedding (m+1)}
    (inside : X.image ⊆ ball (0:V) 1) :
    D.homeomorph '' Attachment.holeBoundary f h i X = D.holeBoundary i X :=
  D.image_tip i (X.isClosed_image.frontier_subset.trans (inside.trans ball_subset_closedBall))

/-- The homeomorphism maps each annular piece onto the annular piece of the
capped space. -/
theorem image_annulus (i : Bool) (X : SmoothDiskEmbedding (m+1)) :
    D.homeomorph '' Attachment.annulus f h i X = D.annulus i X :=
  D.image_tip i sdiff_subset

/-- A point is in the punctured attachment exactly when its image is in the
capped space without the two open holes. -/
theorem mem_punctured_iff {X : Bool → SmoothDiskEmbedding (m+1)}
    (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) (q : Attachment f h) :
    q ∈ Attachment.punctured f h X ↔ D.homeomorph q ∈ D.material X := by
  constructor
  · intro mem i hit
    rw [←D.image_hole i (inside i)] at hit
    obtain ⟨q',hq',eq⟩ := hit
    rw [D.homeomorph.injective eq] at hq'
    exact mem i hq'
  · intro mem i hit
    refine mem i ?_
    rw [←D.image_hole i (inside i)]
    exact ⟨q,hit,rfl⟩

/-- The homeomorphism maps the punctured attachment onto the capped space
without the two open holes. -/
theorem image_punctured {X : Bool → SmoothDiskEmbedding (m+1)}
    (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) :
    D.homeomorph '' Attachment.punctured f h X = D.material X := by
  ext c
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (D.mem_punctured_iff inside q).mp hq
  · intro hc
    refine ⟨D.homeomorph.symm c,?_,D.homeomorph.apply_symm_apply c⟩
    rw [D.mem_punctured_iff inside,D.homeomorph.apply_symm_apply]
    exact hc

/-- The capped space without the two open holes is the middle disk together
with the two annular pieces. -/
theorem material_eq {X : Bool → SmoothDiskEmbedding (m+1)}
    (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) :
    D.material X = range D.mid ∪ ⋃ i, D.annulus i (X i) := by
  rw [←D.image_punctured inside,Attachment.punctured_eq inside,image_union,image_iUnion,
    D.image_middle subset_rfl]
  congr 1
  · rw [←image_univ]
    congr 1
    ext v
    simp
  · exact iUnion_congr fun i => D.image_annulus i (X i)

end CappedDiagram

/-! ### The material manifold before capping -/

/-- The material space `M` before capping: it is embedded in the capped space
with image the complement of the two open holes. -/
structure Capping {f h : Bool → RoundBall.Source m → S} {C : Type*} [TopologicalSpace C]
    (D : CappedDiagram f h C) (X : Bool → SmoothDiskEmbedding (m+1)) (M : Type*)
    [TopologicalSpace M] where
  incl : M → C
  isEmbedding : IsEmbedding incl
  range_eq : range incl = D.material X

/-- A compact material space needs only a continuous injective map onto the
complement of the holes. -/
def Capping.ofCompact [T2Space C] {D : CappedDiagram f h C}
    {X : Bool → SmoothDiskEmbedding (m+1)} {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (incl : M → C) (cont : Continuous incl) (inj : Injective incl)
    (range_eq : range incl = D.material X) : Capping D X M where
  incl := incl
  isEmbedding := (cont.isClosedEmbedding inj).isEmbedding
  range_eq := range_eq

namespace Capping
variable [T2Space C] {D : CappedDiagram f h C} {X : Bool → SmoothDiskEmbedding (m+1)}
  {M : Type*} [TopologicalSpace M] (K : Capping D X M)

/-- The material space as the complement of the holes. -/
def toMaterial : M ≃ₜ ↥(D.material X) :=
  K.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr K.range_eq)

omit [T2Space C] in
theorem toMaterial_val (x : M) : (K.toMaterial x).val = K.incl x := rfl

/-- The punctured attachment is homeomorphic to the material space before
capping. -/
def materialHomeomorph (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) :
    ↥(Attachment.punctured f h X) ≃ₜ M :=
  (D.homeomorph.subtype (D.mem_punctured_iff inside)).trans K.toMaterial.symm

/-- In the capped space the homeomorphism onto the material space is the
homeomorphism of the capped diagram. -/
theorem incl_materialHomeomorph (inside : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (q : ↥(Attachment.punctured f h X)) :
    K.incl (K.materialHomeomorph inside q) = D.homeomorph q.val := by
  have eq := K.toMaterial.apply_symm_apply
    (D.homeomorph.subtype (D.mem_punctured_iff inside) q)
  exact (K.toMaterial_val _).symm.trans (congrArg Subtype.val eq)

/-- Every labeled subset of the attachment corresponds to the preimage in the
material space of its image in the capped space. -/
theorem materialHomeomorph_image (inside : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (s : Set (Attachment f h)) :
    K.materialHomeomorph inside '' (Subtype.val ⁻¹' s) = K.incl ⁻¹' (D.homeomorph '' s) := by
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.val,hq,(K.incl_materialHomeomorph inside q).symm⟩
  · rintro ⟨q,hq,eq⟩
    refine ⟨(K.materialHomeomorph inside).symm x,?_,Homeomorph.apply_symm_apply _ x⟩
    have back := K.incl_materialHomeomorph inside ((K.materialHomeomorph inside).symm x)
    rw [Homeomorph.apply_symm_apply] at back
    change ((K.materialHomeomorph inside).symm x).val ∈ s
    rw [←D.homeomorph.injective (eq.trans back)]
    exact hq

/-- A point of the middle disk, read in the material space. -/
theorem materialHomeomorph_middle (inside : ∀ i, (X i).image ⊆ ball (0:V) 1)
    {v : V} (hv : v ∈ closedBall (0:V) 1) :
    K.incl (K.materialHomeomorph inside
      ⟨Attachment.middle f h v,Attachment.middle_mem_punctured inside v⟩) = D.mid ⟨v,hv⟩ :=
  (K.incl_materialHomeomorph inside _).trans (D.homeomorph_middle hv)

/-- A point of an annular piece, read in the material space. -/
theorem materialHomeomorph_tip (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) (i : Bool)
    {v : V} (hv : v ∈ closedBall (0:V) 1) (out : v ∉ interior (X i).image) :
    K.incl (K.materialHomeomorph inside
      ⟨Attachment.tip f h i v,(Attachment.tip_mem_punctured_iff inside hv).mpr out⟩) =
        D.tip i ⟨v,hv⟩ :=
  (K.incl_materialHomeomorph inside _).trans (D.homeomorph_tip i hv)

/-- The labeled boundary of hole `i` of the attachment corresponds to the
points of the material space on the labeled boundary of the cap. -/
theorem materialHomeomorph_holeBoundary (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) (i : Bool) :
    K.materialHomeomorph inside '' (Subtype.val ⁻¹' Attachment.holeBoundary f h i (X i)) =
      K.incl ⁻¹' D.holeBoundary i (X i) := by
  rw [K.materialHomeomorph_image inside,D.image_holeBoundary i (inside i)]

/-- The annular piece of end `i` of the attachment corresponds to the points
of the material space in the annular piece of the capped space. -/
theorem materialHomeomorph_annulus (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) (i : Bool) :
    K.materialHomeomorph inside '' (Subtype.val ⁻¹' Attachment.annulus f h i (X i)) =
      K.incl ⁻¹' D.annulus i (X i) := by
  rw [K.materialHomeomorph_image inside,D.image_annulus i (X i)]

end Capping

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.homeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.homeomorph_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.homeomorph_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.compactSpace,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.exists_unique_comparison,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.image_hole,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.image_holeBoundary,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.image_annulus,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.image_punctured,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.material_eq,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Capping.materialHomeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Capping.incl_materialHomeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Capping.materialHomeomorph_image,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Capping.materialHomeomorph_holeBoundary,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Capping.materialHomeomorph_annulus] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CappedDiagram.homeomorph
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Capping.materialHomeomorph_image
