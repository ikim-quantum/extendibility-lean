import ExtendibilityPaper.SectionNine.BridgePhysicalCappedDiagramQuotient

/-! The material source before capping, from its three pieces.

The material space `M` is not capped. A `PiecePresentation` describes it by
the pieces of the bridge themselves:

* the handle, a continuous injective map `mid` of the closed unit ball;
* two disjoint compact annular pieces `ann i`, each with a coordinate
  `coord i` which is continuous and injective on it and maps it onto the
  closed unit ball without the interior of the hole `X i`;
* the three pieces cover `M`;
* the handle meets the annular piece `i` exactly in the face `f i` of its
  boundary sphere, and there the coordinate of the annular piece is `h i`.

No capped space is supplied. The capped space is the three-disk attachment
itself: `P.point` maps `M` into `Attachment f h`, by the handle on the
middle disk and by the annular coordinates on the ends. It is continuous on
each of the three closed pieces, injective by the explicit seam relation,
and its range is the punctured attachment. So `M` is homeomorphic to the
punctured attachment, the handle onto the middle disk, each annular piece
onto the annular piece of its end, and the part of an annular piece on the
boundary of the hole onto the labeled hole boundary. With the diagram of the
quotient this is a `Capping` of `M`. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "V" => Ambient (m+1)

/-- The material source as a handle and two annular pieces in end
coordinates, glued exactly along the two faces. -/
structure PiecePresentation (f h : Bool → RoundBall.Source m → S)
    (X : Bool → SmoothDiskEmbedding (m+1)) (M : Type*) [TopologicalSpace M] where
  mid : RoundBall.Source (m+1) → M
  ann : Bool → Set M
  coord : Bool → M → V
  continuous_mid : Continuous mid
  injective_mid : Injective mid
  isCompact_ann : ∀ i, IsCompact (ann i)
  continuousOn_coord : ∀ i, ContinuousOn (coord i) (ann i)
  injOn_coord : ∀ i, InjOn (coord i) (ann i)
  image_coord : ∀ i, coord i '' ann i = closedBall (0:V) 1 \ interior (X i).image
  disjoint : Disjoint (ann false) (ann true)
  cover : ∀ x, x ∈ range mid ∨ ∃ i, x ∈ ann i
  meet : ∀ i z, mid z ∈ ann i ↔ ∃ x, z = RoundBall.boundaryInclusion (m+1) (f i x)
  face : ∀ i x, coord i (mid (RoundBall.boundaryInclusion (m+1) (f i x))) = (h i x).val

omit m in
/-- The quotient map on the middle disk. -/
theorem continuous_middle_coe {m : ℕ} (f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)) :
    Continuous fun z : RoundBall.Source (m+1) => Attachment.middle f h z.val := by
  have eq : (fun z : RoundBall.Source (m+1) => Attachment.middle f h z.val) =
      fun z => Quot.mk _ (Sum.inl z) := by
    funext z
    change Quot.mk _ (Sum.inl (RoundBall.sourceRetraction (m+1) z.val)) = _
    rw [RoundBall.sourceRetraction_coe]
  rw [eq]
  exact continuous_quot_mk.comp continuous_inl

omit m in
/-- The quotient map on an end, as a map of the ambient space restricted to
the closed ball. -/
theorem continuousOn_tip {m : ℕ} (f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1))
    (i : Bool) : ContinuousOn (Attachment.tip f h i) (closedBall (0:Ambient (m+1)) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have eq : (closedBall (0:Ambient (m+1)) 1).domRestrict (Attachment.tip f h i) =
      fun z : RoundBall.Source (m+1) => Quot.mk _ (Sum.inr (i,z)) := by
    funext z
    change Quot.mk _ (Sum.inr (i,RoundBall.sourceRetraction (m+1) z.val)) = _
    rw [RoundBall.sourceRetraction_coe]
  rw [eq]
  exact continuous_quot_mk.comp (continuous_inr.comp (by fun_prop))

namespace PiecePresentation
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
  {X : Bool → SmoothDiskEmbedding (m+1)} {M : Type*} [TopologicalSpace M]

theorem coord_mem (P : PiecePresentation f h X M) (i : Bool) {x : M} (hx : x ∈ P.ann i) :
    P.coord i x ∈ closedBall (0:V) 1 :=
  ((P.image_coord i).subset ⟨x,hx,rfl⟩).1

theorem coord_notMem (P : PiecePresentation f h X M) (i : Bool) {x : M} (hx : x ∈ P.ann i) :
    P.coord i x ∉ interior (X i).image :=
  ((P.image_coord i).subset ⟨x,hx,rfl⟩).2

/-- The two faces of the handle are disjoint. -/
theorem disjoint_faces (P : PiecePresentation f h X M) :
    Disjoint (range (f false)) (range (f true)) := by
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
  have a := (P.meet false _).mpr ⟨x,rfl⟩
  have b := (P.meet true _).mpr ⟨y,rfl⟩
  rw [eq] at b
  exact disjoint_left.mp P.disjoint a b

/-- The attaching maps of the ends are injective when those of the handle
are. -/
theorem injective_end (P : PiecePresentation f h X M) (injf : ∀ i, Injective (f i)) (i : Bool) :
    Injective (h i) := by
  intro x y eq
  have same : P.coord i (P.mid (RoundBall.boundaryInclusion (m+1) (f i x))) =
      P.coord i (P.mid (RoundBall.boundaryInclusion (m+1) (f i y))) := by
    rw [P.face,P.face,eq]
  have pt := P.injOn_coord i ((P.meet i _).mpr ⟨x,rfl⟩) ((P.meet i _).mpr ⟨y,rfl⟩) same
  exact injf i ((RoundBall.boundaryInclusion_embedding (m+1)).injective (P.injective_mid pt))

/-- The material space is compact. -/
theorem compactSpace (P : PiecePresentation f h X M) : CompactSpace M := by
  have : CompactSpace (RoundBall.Source (m+1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have all : (univ : Set M) = range P.mid ∪ P.ann false ∪ P.ann true := by
    refine (eq_univ_of_forall fun x => ?_).symm
    rcases P.cover x with hx | ⟨i,hx⟩
    · exact Or.inl (Or.inl hx)
    · cases i
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
  refine isCompact_univ_iff.mp ?_
  rw [all]
  exact ((isCompact_range P.continuous_mid).union (P.isCompact_ann false)).union
    (P.isCompact_ann true)

/-- The point of the attachment over a point of the material space. -/
def point (P : PiecePresentation f h X M) (x : M) : Attachment f h := by
  classical
  exact if hx : x ∈ range P.mid then Attachment.middle f h hx.choose.val
    else if x ∈ P.ann false then Attachment.tip f h false (P.coord false x)
    else Attachment.tip f h true (P.coord true x)

/-- On the handle the point is the point of the middle disk. -/
theorem point_mid (P : PiecePresentation f h X M) (z : RoundBall.Source (m+1)) :
    P.point (P.mid z) = Attachment.middle f h z.val := by
  have hx : P.mid z ∈ range P.mid := ⟨z,rfl⟩
  have eq : hx.choose = z := P.injective_mid hx.choose_spec
  simp only [point,hx,↓reduceDIte,eq]

/-- On an annular piece the point is the point of the end with the annular
coordinate, also where the annular piece meets the handle. -/
theorem point_ann (P : PiecePresentation f h X M) {i : Bool} {x : M} (hx : x ∈ P.ann i) :
    P.point x = Attachment.tip f h i (P.coord i x) := by
  by_cases hm : x ∈ range P.mid
  · obtain ⟨z,rfl⟩ := hm
    obtain ⟨y,rfl⟩ := (P.meet i z).mp hx
    rw [P.point_mid,P.face i y]
    exact Attachment.middle_face f h i y
  · cases i
    · simp only [point,hm,↓reduceDIte,hx,↓reduceIte]
    · have out : x ∉ P.ann false := fun h0 => disjoint_left.mp P.disjoint h0 hx
      simp only [point,hm,↓reduceDIte,out,↓reduceIte]

/-- The map to the attachment is continuous: it is continuous on each of the
three closed pieces. -/
theorem continuous_point [T2Space M] (P : PiecePresentation f h X M) : Continuous P.point := by
  have : CompactSpace (RoundBall.Source (m+1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have emb : IsClosedEmbedding P.mid := P.continuous_mid.isClosedEmbedding P.injective_mid
  have onMid : ContinuousOn P.point (range P.mid) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e := emb.isEmbedding.toHomeomorph
    have key : ∀ z, (range P.mid).domRestrict P.point (e z) = Attachment.middle f h z.val :=
      fun z => P.point_mid z
    have eq : (range P.mid).domRestrict P.point =
        (fun z : RoundBall.Source (m+1) => Attachment.middle f h z.val) ∘ e.symm := by
      funext y
      have := key (e.symm y)
      rw [e.apply_symm_apply] at this
      exact this
    rw [eq]
    exact (continuous_middle_coe f h).comp e.symm.continuous
  have onAnn (i : Bool) : ContinuousOn P.point (P.ann i) :=
    ((continuousOn_tip f h i).comp (P.continuousOn_coord i)
      (fun x hx => P.coord_mem i hx)).congr (fun x hx => P.point_ann hx)
  have closedAnn (i : Bool) : IsClosed (P.ann i) := (P.isCompact_ann i).isClosed
  have both := (onMid.union_of_isClosed (onAnn false) emb.isClosed_range
    (closedAnn false)).union_of_isClosed (onAnn true)
    (emb.isClosed_range.union (closedAnn false)) (closedAnn true)
  have all : range P.mid ∪ P.ann false ∪ P.ann true = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases P.cover x with hx | ⟨i,hx⟩
    · exact Or.inl (Or.inl hx)
    · cases i
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
  rw [all] at both
  exact continuousOn_univ.mp both

/-- The map to the attachment is injective. -/
theorem injective_point (P : PiecePresentation f h X M) (injf : ∀ i, Injective (f i)) :
    Injective P.point := by
  have injh := P.injective_end injf
  have apart := P.disjoint_faces
  have key {i : Bool} {x y : M} (hx : x ∈ range P.mid) (hy : y ∈ P.ann i)
      (eq : P.point x = P.point y) : x = y := by
    obtain ⟨z,rfl⟩ := hx
    rw [P.point_mid,P.point_ann hy] at eq
    obtain ⟨u,ez,ew⟩ := (Attachment.middle_eq_tip_iff injf injh apart i z.property
      (P.coord_mem i hy)).mp eq
    have zz : z = RoundBall.boundaryInclusion (m+1) (f i u) := Subtype.ext ez
    rw [zz]
    apply P.injOn_coord i ((P.meet i _).mpr ⟨u,rfl⟩) hy
    rw [P.face i u,ew]
  intro x y eq
  rcases P.cover x with hx | ⟨i,hx⟩ <;> rcases P.cover y with hy | ⟨j,hy⟩
  · obtain ⟨z,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := hy
    rw [P.point_mid,P.point_mid] at eq
    exact congrArg P.mid
      (Subtype.ext (Attachment.middle_injOn injf injh apart z.property w.property eq))
  · exact key hx hy eq
  · exact (key hy hx eq.symm).symm
  · rw [P.point_ann hx,P.point_ann hy] at eq
    have same : i = j := by
      cases i <;> cases j
      · rfl
      · exact absurd eq (Attachment.tip_ne_tip injf injh apart (P.coord_mem _ hx)
          (P.coord_mem _ hy))
      · exact absurd eq.symm (Attachment.tip_ne_tip injf injh apart (P.coord_mem _ hy)
          (P.coord_mem _ hx))
      · rfl
    subst same
    exact P.injOn_coord i hx hy (Attachment.tip_injOn injf injh apart i (P.coord_mem i hx)
      (P.coord_mem i hy) eq)

/-- The handle is mapped onto the middle disk. -/
theorem image_mid (P : PiecePresentation f h X M) :
    P.point '' range P.mid = Attachment.middle f h '' closedBall (0:V) 1 := by
  ext q
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨z.val,z.property,(P.point_mid z).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨P.mid ⟨v,hv⟩,⟨_,rfl⟩,P.point_mid ⟨v,hv⟩⟩

/-- Each annular piece is mapped onto the annular piece of its end. -/
theorem image_ann (P : PiecePresentation f h X M) (i : Bool) :
    P.point '' P.ann i = Attachment.annulus f h i (X i) := by
  rw [Attachment.annulus,←P.image_coord i,image_image]
  exact image_congr fun x hx => P.point_ann hx

/-- The range of the map to the attachment is the punctured attachment. -/
theorem range_point (P : PiecePresentation f h X M) (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) :
    range P.point = Attachment.punctured f h X := by
  rw [Attachment.punctured_eq inside,←P.image_mid]
  have all : (univ : Set M) = range P.mid ∪ ⋃ i, P.ann i := by
    refine (eq_univ_of_forall fun x => ?_).symm
    rcases P.cover x with hx | ⟨i,hx⟩
    · exact Or.inl hx
    · exact Or.inr (mem_iUnion.mpr ⟨i,hx⟩)
  rw [←image_univ,all,image_union,image_iUnion]
  congr 1
  exact iUnion_congr fun i => P.image_ann i

/-- The part of an annular piece on the boundary of its hole is mapped onto
the labeled hole boundary. -/
theorem image_label (P : PiecePresentation f h X M) (inside : ∀ i, (X i).image ⊆ ball (0:V) 1)
    (i : Bool) :
    P.point '' (P.ann i ∩ P.coord i ⁻¹' frontier (X i).image) =
      Attachment.holeBoundary f h i (X i) := by
  ext q
  constructor
  · rintro ⟨x,⟨hx,front⟩,rfl⟩
    exact ⟨P.coord i x,front,(P.point_ann hx).symm⟩
  · rintro ⟨v,hv,rfl⟩
    have mem : v ∈ closedBall (0:V) 1 \ interior (X i).image :=
      ⟨ball_subset_closedBall (inside i ((X i).isClosed_image.frontier_subset hv)),hv.2⟩
    rw [←P.image_coord i] at mem
    obtain ⟨x,hx,rfl⟩ := mem
    exact ⟨x,⟨hx,hv⟩,P.point_ann hx⟩

variable [T2Space M] [T2Space (Attachment f h)]

/-- The material space is a closed topological copy of the punctured
attachment inside the attachment. -/
theorem isClosedEmbedding_point (P : PiecePresentation f h X M) (injf : ∀ i, Injective (f i)) :
    IsClosedEmbedding P.point :=
  haveI := P.compactSpace
  P.continuous_point.isClosedEmbedding (P.injective_point injf)

/-- The material space is homeomorphic to the punctured attachment. -/
def homeomorph (P : PiecePresentation f h X M) (injf : ∀ i, Injective (f i))
    (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) : M ≃ₜ ↥(Attachment.punctured f h X) :=
  (P.isClosedEmbedding_point injf).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (P.range_point inside))

theorem homeomorph_val (P : PiecePresentation f h X M) (injf : ∀ i, Injective (f i))
    (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) (x : M) :
    (P.homeomorph injf inside x).val = P.point x := rfl

/-- The material space with the attachment as its capped space: a capping
for the diagram of the quotient. -/
def capping (P : PiecePresentation f h X M) (injf : ∀ i, Injective (f i))
    (inside : ∀ i, (X i).image ⊆ ball (0:V) 1) :
    Capping (CappedDiagram.self f h injf (P.injective_end injf) P.disjoint_faces) X M where
  incl := P.point
  isEmbedding := (P.isClosedEmbedding_point injf).isEmbedding
  range_eq := by
    rw [CappedDiagram.self_material injf (P.injective_end injf) P.disjoint_faces inside]
    exact P.range_point inside

end PiecePresentation

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.PiecePresentation.continuous_point,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.PiecePresentation.injective_point,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.PiecePresentation.range_point,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.PiecePresentation.image_mid,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.PiecePresentation.image_ann,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.PiecePresentation.image_label,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.PiecePresentation.homeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.PiecePresentation.capping] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.PiecePresentation.homeomorph
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.PiecePresentation.capping
