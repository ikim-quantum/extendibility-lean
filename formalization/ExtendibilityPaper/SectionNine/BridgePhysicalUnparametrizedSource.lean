import ExtendibilityPaper.SectionNine.BridgePhysicalCappedDiagramPrinted
import ExtendibilityPaper.SectionNine.BridgeMaterialUnparametrizedFaces
import ExtendibilityPaper.SectionNine.BridgeTopologicalTubeCylinderFaces

/-! The weak topological classification of the source from its physical
pieces as sets.

The input is a `ThreePieceSource`: two annular pieces embedded onto their
shells and a handle which is a continuous injective map of the closed ball,
meeting the annular piece `i` exactly in a marked closed disk of its
boundary sphere, with that disk mapped into the inner sphere. The physical
position of the handle is only continuous, also along its two faces.

The one smooth hypothesis is on a set. `AnnularPieces.FaceDisks` says that
the physical image of the contact set of the handle with each annular piece
is the image of a smooth injective immersion of the closed disk into the
ambient space. This disk has its own parameter. It is not related to the
parameter of the handle, not even on the rim, and the handle need not be
differentiable in it.

`ThreePieceSource.unparametrized_topology` then embeds the source
topologically onto the round unit ball without the interiors of the two
fixed holes `refPhysicalHole m i`, the outer sphere of the annular piece
`i` onto the frontier of hole `i` and the handle onto the middle piece. The
end coordinates and the continuous end faces are those of
`ThreePieceSource.exists_presentation`. The smooth attaching maps of the
ends are the given disks read in the end coordinates, and
`unparametrized_material_topology` compares the two.

`CylinderSource` is the same input with a literal topological handle
`I × D`: a continuous injective map of the product which meets the annular
piece `i` exactly in the end at level `endLevel i`. Through the
homeomorphism `tubeBody` of the product onto the ball it is a
`ThreePieceSource` whose marked faces are the explicit caps `tubeEnd`, so
no marking is supplied and `CylinderSource.unparametrized_topology` has no
hypothesis on the handle beyond continuity and injectivity.

The older input `ThreePieceBridge`, with the physical position smoothly
immersed along the faces in the parameter of the handle, is a special case:
`ThreePieceBridge.faceDisks`.

What is proved is a homeomorphism type with labels. The embedding is not
claimed to be differentiable anywhere, and it cannot be in general, since
the handle is not. The smooth recognition of the source remains: that a
source with smooth boundary, on which the physical position is an
immersion, is diffeomorphic to this punctured ball with the same labels.
That needs the smooth structure of the handle and of its attachment, namely
collars of the two sides of each face which fit together, and the rounding
of the source at each rim; see `BridgePhysicalCappedDiagramSmooth`. None of
it follows from the statements here. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open ExtendibilityPaper.SectionNine.BridgeSpine.TopologicalTube

/-- The physical contact sets of a handle `T` with the two annular pieces are
smoothly embedded closed disks, as sets: each is the image of a smooth
injective immersion of the closed disk, in a parameter of its own. -/
structure AnnularPieces.FaceDisks {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]
    (A : AnnularPieces m M) (T : Set M) where
  disk : Bool → RoundBall.Source m → Ambient (m+1)
  smooth : ∀ i, ContMDiff (𝓡∂ m) (𝓡 (m+1)) ∞ (disk i)
  injective : ∀ i, Injective (disk i)
  immersive : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 (m+1)) (disk i) x)
  range_eq : ∀ i, range (disk i) = A.pos '' (A.ann i ∩ T)

/-- The source with a literal topological handle `I × D`: a continuous
injective map of the product which meets the annular piece `i` exactly in
its end at level `endLevel i`, with that end mapped into the inner sphere. -/
structure CylinderSource (m : ℕ) [NeZero m] (M : Type*) [TopologicalSpace M]
    extends AnnularPieces m M where
  handle : unitInterval × RoundBall.Source m → M
  continuous_handle : Continuous handle
  injective_handle : Injective handle
  cover : ∀ x, x ∈ range handle ∨ ∃ i, x ∈ ann i
  meet : ∀ i p, handle p ∈ ann i ↔ p.1 = TopologicalTube.endLevel i
  attached : ∀ i x, pos (handle (TopologicalTube.endLevel i,x)) ∈ frontier (inner i).image

variable {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]
local notation "S" => RoundBall.Boundary (m+1)
local notation "V" => Ambient (m+1)

/-! ### A handle given as a ball with marked faces -/

/-- The physical contact set of the handle with an annular piece is the
physical image of the marked face. -/
theorem ThreePieceSource.contact_image (B : ThreePieceSource m M) (i : Bool) :
    B.pos '' (B.ann i ∩ range B.tube) =
      range fun x => B.pos (B.tube (RoundBall.boundaryInclusion (m+1) (B.face i x))) := by
  ext y
  constructor
  · rintro ⟨_,⟨hx,z,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := (B.meet i z).mp hx
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨(B.meet i _).mpr ⟨x,rfl⟩,_,rfl⟩,rfl⟩

/-- A bridge whose faces are smoothly immersed in the parameter of the handle
has smooth face sets. -/
def ThreePieceBridge.faceDisks (B : ThreePieceBridge m M) :
    B.toAnnularPieces.FaceDisks (range B.tube) where
  disk i x := B.pos (B.tube (RoundBall.boundaryInclusion (m+1) (B.face i x)))
  smooth := B.smooth_port
  injective i x y eq :=
    B.injective_face i ((RoundBall.boundaryInclusion_embedding (m+1)).injective
      (B.injective_tube (B.injOn_ann i ((B.meet i _).mpr ⟨x,rfl⟩)
        ((B.meet i _).mpr ⟨y,rfl⟩) eq)))
  immersive := B.immersive_port
  range_eq i := (B.toThreePieceSource.contact_image i).symm

/-- The weak topological classification. The source of a three-piece bridge
whose physical face sets are smoothly embedded disks is topologically the
round unit ball without the interiors of two fixed disjoint smooth holes,
with the outer sphere of each annular piece on the frontier of the hole of
its label and the handle on the middle piece. The handle is only continuous
and its parameter is unrelated to the parameters of the two disks. -/
theorem ThreePieceSource.unparametrized_topology [T2Space M] (B : ThreePieceSource m M)
    (K : B.toAnnularPieces.FaceDisks (range B.tube)) :
    ∃ j : M → Ambient (m+1), IsEmbedding j ∧
      range j = closedBall (0:V) 1 \
        (interior (refPhysicalHole m false).image ∪ interior (refPhysicalHole m true).image) ∧
      (∀ i, j '' (B.ann i ∩ B.pos ⁻¹' frontier (B.outer i).image) =
        frontier (refPhysicalHole m i).image) ∧
      j '' range B.tube = mid (refPole m : V) := by
  obtain ⟨e,a,P,charts,aval,pm,pa,pc,label⟩ := B.exists_presentation
  have portEq (i : Bool) := (K.range_eq i).trans (B.contact_image i)
  have diskPort (i : Bool) (y : RoundBall.Source m) : ∃ x,
      K.disk i y = B.pos (B.tube (RoundBall.boundaryInclusion (m+1) (B.face i x))) := by
    have mem : K.disk i y ∈ range (K.disk i) := ⟨y,rfl⟩
    rw [portEq i] at mem
    obtain ⟨x,hx⟩ := mem
    exact ⟨x,hx.symm⟩
  have portSrc (i : Bool) (x : RoundBall.Source m) :
      B.pos (B.tube (RoundBall.boundaryInclusion (m+1) (B.face i x))) ∈ (e i).source :=
    (charts i).2.2.1 ((B.shell i).subset (mem_image_of_mem _ ((B.meet i _).mpr ⟨x,rfl⟩)))
  have diskSrc (i : Bool) (y : RoundBall.Source m) : K.disk i y ∈ (e i).source := by
    obtain ⟨x,hx⟩ := diskPort i y
    rw [hx]
    exact portSrc i x
  have onSphere (i : Bool) (y : RoundBall.Source m) : e i (K.disk i y) ∈ sphere (0:V) 1 := by
    obtain ⟨x,hx⟩ := diskPort i y
    rw [hx,←aval i x]
    exact (a i x).property
  let h (i : Bool) (y : RoundBall.Source m) : S := ⟨e i (K.disk i y),onSphere i y⟩
  have data (i : Bool) : ContMDiff (𝓡∂ m) (𝓡 m) ∞ (h i) ∧
      ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (h i) x) :=
    closed_face_of_ambient_port (T := e i) (K.smooth i) (K.immersive i)
      (fun y => (charts i).1.contDiffAt ((e i).open_source.mem_nhds (diskSrc i y)))
      (fun y => OpenPartialHomeomorph.fderiv_injective_of_contDiffOn (e i) (charts i).1
        (charts i).2.1 (diskSrc i y))
      (fun y => rfl)
  have injh (i : Bool) : Injective (h i) := fun y y' eq =>
    K.injective i ((e i).injOn (diskSrc i y) (diskSrc i y') (congrArg Subtype.val eq))
  have same (i : Bool) : range (a i) = range (h i) := by
    ext n
    constructor
    · rintro ⟨x,rfl⟩
      have mem : B.pos (B.tube (RoundBall.boundaryInclusion (m+1) (B.face i x))) ∈
          range (K.disk i) := by
        rw [portEq i]
        exact ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := mem
      refine ⟨y,Subtype.ext ?_⟩
      change e i (K.disk i y) = (a i x).val
      rw [hy,aval]
    · rintro ⟨y,rfl⟩
      obtain ⟨x,hx⟩ := diskPort i y
      refine ⟨x,Subtype.ext ?_⟩
      change (a i x).val = e i (K.disk i y)
      rw [hx,aval]
  have smooth : ∀ v ∈ [B.face,h], ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (v i) := by
    intro v hv i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact B.smooth_face i
    · exact (data i).1
  have inj : ∀ v ∈ [B.face,h], ∀ i, Injective (v i) := by
    intro v hv i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact B.injective_face i
    · exact injh i
  have regular : ∀ v ∈ [B.face,h], ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (v i) x) := by
    intro v hv i x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact B.regular_face i x
    · exact (data i).2 x
  obtain ⟨j,emb,rng,lab,midp⟩ := unparametrized_material_topology P smooth inj regular same
  refine ⟨j,emb,rng,fun i => ?_,?_⟩
  · have setEq : P.ann i ∩ P.coord i ⁻¹' frontier (refModelHole m).image =
        P.ann i ∩ (fun x => ‖P.coord i x‖) ⁻¹' {(1/2:ℝ)} := by
      rw [refModelHole_frontier]
      ext x
      exact and_congr_right fun _ => mem_sphere_zero_iff_norm
    rw [←label i,setEq]
    exact lab i
  · rw [←pm]
    exact midp

/-! ### A literal topological handle `I × D` -/

/-- The physical contact set of a cylinder with an annular piece is the
physical image of its end of that label. -/
theorem CylinderSource.contact_image (C : CylinderSource m M) (i : Bool) :
    C.pos '' (C.ann i ∩ range C.handle) =
      range fun x => C.pos (C.handle (endLevel i,x)) := by
  ext y
  constructor
  · rintro ⟨_,⟨hx,p,rfl⟩,rfl⟩
    have lvl := (C.meet i p).mp hx
    exact ⟨p.2,congrArg (fun q => C.pos (C.handle q)) (Prod.ext lvl.symm rfl)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨(C.meet i _).mpr rfl,_,rfl⟩,rfl⟩

/-- A cylinder as a ball with marked faces, through the homeomorphism
`tubeBody` of `I × D` onto the ball. The marked faces are the explicit caps
`tubeEnd`. -/
def CylinderSource.toThreePieceSource (C : CylinderSource m M) : ThreePieceSource m M where
  __ := C.toAnnularPieces
  tube := C.handle ∘ (tubeBody m).symm
  continuous_tube := C.continuous_handle.comp (tubeBody m).symm.continuous
  injective_tube := C.injective_handle.comp (tubeBody m).symm.injective
  face := tubeEnd m
  smooth_face i := (tubeEnd_data i).1
  injective_face i := (tubeEnd_data i).2.1
  regular_face i := (tubeEnd_data i).2.2
  cover x := by
    rcases C.cover x with ⟨p,rfl⟩ | hx
    · exact Or.inl ⟨tubeBody m p,congrArg C.handle ((tubeBody m).symm_apply_apply p)⟩
    · exact Or.inr hx
  meet i z := by
    change C.handle ((tubeBody m).symm z) ∈ C.ann i ↔ _
    rw [C.meet,←tubeBody_mem_face_iff,Homeomorph.apply_symm_apply]
    constructor
    · rintro ⟨x,hx,eq⟩
      exact ⟨⟨x,hx⟩,Subtype.ext eq.symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
  attached i x := by
    change C.pos (C.handle ((tubeBody m).symm
      (RoundBall.boundaryInclusion (m+1) (tubeEnd m i x)))) ∈ _
    rw [←tubeBody_end_tubeEnd,Homeomorph.symm_apply_apply]
    exact C.attached i x

theorem CylinderSource.range_tube (C : CylinderSource m M) :
    range C.toThreePieceSource.tube = range C.handle :=
  (tubeBody m).symm.surjective.range_comp C.handle

/-- The weak topological classification for a literal topological handle
`I × D`. No marking and no smoothness of the handle is supplied: the only
smooth hypothesis is that the physical image of each end of the handle is a
smoothly embedded closed disk, as a set. -/
theorem CylinderSource.unparametrized_topology [T2Space M] (C : CylinderSource m M)
    (K : C.toAnnularPieces.FaceDisks (range C.handle)) :
    ∃ j : M → Ambient (m+1), IsEmbedding j ∧
      range j = closedBall (0:V) 1 \
        (interior (refPhysicalHole m false).image ∪ interior (refPhysicalHole m true).image) ∧
      (∀ i, j '' (C.ann i ∩ C.pos ⁻¹' frontier (C.outer i).image) =
        frontier (refPhysicalHole m i).image) ∧
      j '' range C.handle = mid (refPole m : V) := by
  let K' : C.toThreePieceSource.toAnnularPieces.FaceDisks (range C.toThreePieceSource.tube) := {
    disk := K.disk
    smooth := K.smooth
    injective := K.injective
    immersive := K.immersive
    range_eq := fun i => by
      rw [C.range_tube]
      exact K.range_eq i }
  obtain ⟨j,emb,rng,lab,midp⟩ := C.toThreePieceSource.unparametrized_topology K'
  refine ⟨j,emb,rng,lab,?_⟩
  rw [←C.range_tube]
  exact midp

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.ThreePieceSource.contact_image,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.ThreePieceBridge.faceDisks,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.ThreePieceSource.unparametrized_topology,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CylinderSource.toThreePieceSource,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CylinderSource.contact_image,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CylinderSource.unparametrized_topology] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.ThreePieceSource.unparametrized_topology
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.CylinderSource.unparametrized_topology
