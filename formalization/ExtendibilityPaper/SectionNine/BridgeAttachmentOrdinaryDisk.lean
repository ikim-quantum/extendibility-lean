import ExtendibilityPaper.SectionNine.BridgeAttachmentPuncturedQuotientRimChart

/-! The disk patches of the three-disk attachment.

A point of one of the three closed balls which lies on no attaching face is
glued to no other point. The set of these points of the middle disk is the
closed ball without the two closed faces. For an end it is the closed ball
without its one face. Each is an open subset of the closed ball, and it
contains the open ball and the free part of the boundary sphere.

A set of representatives which is open and meets no seam relation is mapped
homeomorphically onto an open subset of the quotient. `FreePiece.chart` is
the resulting open partial homeomorphism. `middlePatch` and `tipPatch` are
its instances for the middle disk and for an end. They take values in the
closed unit ball, whose boundary sphere is the exterior boundary of the
attachment there.

The glued homeomorphism of a ball-preserving matching `M` is, in the disk
patches, the restriction of the ambient diffeomorphism `M.A` or `M.C i` to
the closed ball. In the patch of an end the punctured attachment is the
complement of the open hole, and the labeled hole boundary is the frontier
of the hole. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
open LocalRim

namespace Ordinary

variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-! ### Pieces which meet no seam -/

/-- An open set of representatives which meets no seam relation, read in a
space `Y`. -/
structure FreePiece (f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1))
    (Y : Type*) [TopologicalSpace Y] where
  pre : Set (Disks m)
  read : Disks m → Y
  write : Y → Disks m
  target : Set Y
  junk : Y
  open_pre : IsOpen pre
  open_target : IsOpen target
  free : ∀ {a b : Disks m}, Seam f h a b → a ∉ pre ∧ b ∉ pre
  continuous_read : ContinuousOn read pre
  continuous_write : ContinuousOn write target
  read_mem : ∀ a ∈ pre, read a ∈ target ∧ write (read a) = a
  write_mem : ∀ y ∈ target, write y ∈ pre ∧ read (write y) = y

namespace FreePiece
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
variable {Y : Type*} [TopologicalSpace Y] (N : FreePiece f h Y)

/-- The image of the piece in the attachment. -/
def source : Set (Attachment f h) :=
  {q | Quot.lift (fun a => a ∈ N.pre) (fun _ _ r =>
    propext ⟨fun ha => ((N.free r).1 ha).elim,fun hb => ((N.free r).2 hb).elim⟩) q}

/-- No other representative lies over the image of the piece. -/
theorem preimage_source : Quot.mk (Seam f h) ⁻¹' N.source = N.pre := rfl

theorem isOpen_source : IsOpen N.source :=
  (isQuotientMap_quot_mk (r := Seam f h)).isOpen_preimage.mp N.open_pre

open Classical in
/-- The reading of the piece as a map of the attachment. -/
def toFun : Attachment f h → Y :=
  Quot.lift (fun a => if a ∈ N.pre then N.read a else N.junk) (fun a b r => by
    have ha := (N.free r).1
    have hb := (N.free r).2
    simp only [ha,hb,↓reduceIte])

theorem toFun_mk {a : Disks m} (ha : a ∈ N.pre) : N.toFun (Quot.mk _ a) = N.read a := by
  classical
  exact (by simp only [ha,↓reduceIte] : (if a ∈ N.pre then N.read a else N.junk) = N.read a)

/-- The chart of the attachment on the image of a piece which meets no seam. -/
def chart : OpenPartialHomeomorph (Attachment f h) Y where
  toFun := N.toFun
  invFun y := Quot.mk _ (N.write y)
  source := N.source
  target := N.target
  map_source' q := Quot.inductionOn q fun a ha => by
    rw [N.toFun_mk ha]
    exact (N.read_mem a ha).1
  map_target' y hy := (N.write_mem y hy).1
  left_inv' q := Quot.inductionOn q fun a ha => by
    rw [N.toFun_mk ha]
    exact congrArg (Quot.mk _) (N.read_mem a ha).2
  right_inv' y hy := by
    rw [N.toFun_mk (N.write_mem y hy).1]
    exact (N.write_mem y hy).2
  open_source := N.isOpen_source
  open_target := N.open_target
  continuousOn_toFun :=
    ((isQuotientMap_quot_mk (r := Seam f h)).continuousOn_isOpen_iff N.isOpen_source).mpr
      (N.continuous_read.congr fun _ ha => N.toFun_mk ha)
  continuousOn_invFun := continuous_quot_mk.comp_continuousOn N.continuous_write

theorem mk_mem_source {a : Disks m} : Quot.mk _ a ∈ N.chart.source ↔ a ∈ N.pre := Iff.rfl

theorem chart_mk {a : Disks m} (ha : a ∈ N.pre) : N.chart (Quot.mk _ a) = N.read a :=
  N.toFun_mk ha

theorem chart_symm (y : Y) : N.chart.symm y = Quot.mk _ (N.write y) := rfl

/-- On the image of the piece the quotient map is injective. -/
theorem eq_of_mk_eq {a b : Disks m} (ha : a ∈ N.pre) (hb : b ∈ N.pre)
    (eq : Quot.mk (Seam f h) a = Quot.mk (Seam f h) b) : a = b := by
  rw [←(N.read_mem a ha).2,←(N.read_mem b hb).2,←N.chart_mk ha,←N.chart_mk hb,eq]

end FreePiece

/-! ### The free parts of the three balls -/

/-- The center of the closed ball. -/
def center (m : ℕ) : RoundBall.Source (m+1) := ⟨0,mem_closedBall_self zero_le_one⟩

/-- The middle disk without its two closed faces. -/
def middleFree (f : Bool → RoundBall.Source m → S) : Set (RoundBall.Source (m+1)) :=
  {v | ∀ j x, v ≠ RoundBall.boundaryInclusion (m+1) (f j x)}

/-- End `i` without its closed face. -/
def tipFree (h : Bool → RoundBall.Source m → S) (i : Bool) : Set (RoundBall.Source (m+1)) :=
  {v | ∀ x, v ≠ RoundBall.boundaryInclusion (m+1) (h i x)}

theorem isClosed_face {u : RoundBall.Source m → S} (cont : Continuous u) :
    IsClosed (range fun x => RoundBall.boundaryInclusion (m+1) (u x)) := by
  have : CompactSpace (RoundBall.Source m) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E) 1)
  have incl : Continuous (RoundBall.boundaryInclusion (m+1)) :=
    continuous_subtype_val.subtype_mk _
  exact (isCompact_range (incl.comp cont)).isClosed

theorem isOpen_middleFree {f : Bool → RoundBall.Source m → S} (cont : ∀ j, Continuous (f j)) :
    IsOpen (middleFree f) := by
  have eq : middleFree f =
      ⋂ j, (range fun x => RoundBall.boundaryInclusion (m+1) (f j x))ᶜ := by
    ext v
    constructor
    · intro hv
      rw [mem_iInter]
      rintro j ⟨x,e⟩
      exact hv j x e.symm
    · intro hv j x e
      exact (mem_iInter.mp hv j) ⟨x,e.symm⟩
  rw [eq]
  exact isOpen_iInter_of_finite fun j => (isClosed_face (cont j)).isOpen_compl

theorem isOpen_tipFree {h : Bool → RoundBall.Source m → S} {i : Bool} (cont : Continuous (h i)) :
    IsOpen (tipFree h i) := by
  have eq : tipFree h i = (range fun x => RoundBall.boundaryInclusion (m+1) (h i x))ᶜ := by
    ext v
    constructor
    · rintro hv ⟨x,e⟩
      exact hv x e.symm
    · intro hv x e
      exact hv ⟨x,e.symm⟩
  rw [eq]
  exact (isClosed_face cont).isOpen_compl

/-- A point which is not on the unit sphere is on no face. -/
theorem ne_boundary_of_norm_ne {v : RoundBall.Source (m+1)} (hv : ‖v.val‖ ≠ 1) (n : S) :
    v ≠ RoundBall.boundaryInclusion (m+1) n := by
  intro eq
  apply hv
  rw [eq]
  exact mem_sphere_zero_iff_norm.mp n.property

theorem mem_middleFree_of_norm_lt (f : Bool → RoundBall.Source m → S)
    {v : RoundBall.Source (m+1)} (hv : ‖v.val‖ < 1) : v ∈ middleFree f :=
  fun j x => ne_boundary_of_norm_ne hv.ne (f j x)

theorem mem_tipFree_of_norm_lt (h : Bool → RoundBall.Source m → S) (i : Bool)
    {v : RoundBall.Source (m+1)} (hv : ‖v.val‖ < 1) : v ∈ tipFree h i :=
  fun x => ne_boundary_of_norm_ne hv.ne (h i x)

/-- A point of the sphere which is on no face of the middle disk is in its
free part. -/
theorem mem_middleFree_of_not_range (f : Bool → RoundBall.Source m → S) {n : S}
    (out : ∀ j, n ∉ range (f j)) : RoundBall.boundaryInclusion (m+1) n ∈ middleFree f := by
  intro j x eq
  exact out j ⟨x,Subtype.ext (congrArg Subtype.val eq).symm⟩

/-- A point of the sphere which is not on the face of an end is in its free
part. -/
theorem mem_tipFree_of_not_range (h : Bool → RoundBall.Source m → S) (i : Bool) {n : S}
    (out : n ∉ range (h i)) : RoundBall.boundaryInclusion (m+1) n ∈ tipFree h i := by
  intro x eq
  exact out ⟨x,Subtype.ext (congrArg Subtype.val eq).symm⟩

/-- The middle disk without its faces, as a piece which meets no seam. -/
def middlePiece (f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1))
    (cont : ∀ j, Continuous (f j)) : FreePiece f h (RoundBall.Source (m+1)) where
  pre := {a | Sum.elim (fun v => v ∈ middleFree f) (fun _ => False) a}
  read := Sum.elim id (fun _ => center m)
  write := Sum.inl
  target := middleFree f
  junk := center m
  open_pre := isOpen_sum_iff.mpr ⟨isOpen_middleFree cont,isOpen_const⟩
  open_target := isOpen_middleFree cont
  free r := by
    cases r with
    | glue j x => exact ⟨fun ha => ha j x rfl,fun hb => hb⟩
  continuous_read := (continuous_id.sumElim continuous_const).continuousOn
  continuous_write := continuous_inl.continuousOn
  read_mem a ha := by
    rcases a with v | q
    · exact ⟨ha,rfl⟩
    · exact ha.elim
  write_mem y hy := ⟨hy,rfl⟩

/-- End `i` without its face, as a piece which meets no seam. -/
def tipPiece (f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)) (i : Bool)
    (cont : Continuous (h i)) : FreePiece f h (RoundBall.Source (m+1)) where
  pre := {a | Sum.elim (fun _ => False)
    (fun q : Bool × RoundBall.Source (m+1) => q.1 = i ∧ q.2 ∈ tipFree h i) a}
  read := Sum.elim (fun _ => center m) Prod.snd
  write v := Sum.inr (i,v)
  target := tipFree h i
  junk := center m
  open_pre := isOpen_sum_iff.mpr ⟨isOpen_const,
    ((isOpen_discrete {i}).preimage continuous_fst).inter
      ((isOpen_tipFree cont).preimage continuous_snd)⟩
  open_target := isOpen_tipFree cont
  free r := by
    cases r with
    | glue j x =>
      refine ⟨fun ha => ha,fun hb => ?_⟩
      obtain ⟨rfl,hv⟩ := hb
      exact hv x rfl
  continuous_read := (continuous_const.sumElim continuous_snd).continuousOn
  continuous_write := (continuous_inr.comp (continuous_const.prodMk continuous_id)).continuousOn
  read_mem a ha := by
    rcases a with v | ⟨j,v⟩
    · exact ha.elim
    · obtain ⟨rfl,hv⟩ := ha
      exact ⟨hv,rfl⟩
  write_mem y hy := ⟨⟨rfl,hy⟩,rfl⟩

/-- The chart of the attachment on the middle disk without its faces. It
takes values in the closed unit ball. -/
def middlePatch (f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1))
    (cont : ∀ j, Continuous (f j)) :
    OpenPartialHomeomorph (Attachment f h) (RoundBall.Source (m+1)) :=
  (middlePiece f h cont).chart

/-- The chart of the attachment on end `i` without its face. It takes values
in the closed unit ball. -/
def tipPatch (f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)) (i : Bool)
    (cont : Continuous (h i)) :
    OpenPartialHomeomorph (Attachment f h) (RoundBall.Source (m+1)) :=
  (tipPiece f h i cont).chart

section Patches
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}

theorem middlePatch_target (cont : ∀ j, Continuous (f j)) :
    (middlePatch f h cont).target = middleFree f := rfl

theorem tipPatch_target (i : Bool) (cont : Continuous (h i)) :
    (tipPatch f h i cont).target = tipFree h i := rfl

/-- The middle patch reads a point of the middle disk as itself. -/
theorem middlePatch_middle (cont : ∀ j, Continuous (f j)) {v : RoundBall.Source (m+1)}
    (hv : v ∈ middleFree f) :
    Attachment.middle f h v.val ∈ (middlePatch f h cont).source ∧
      middlePatch f h cont (Attachment.middle f h v.val) = v := by
  rw [middle_eq_mk f h v.property]
  exact ⟨hv,(middlePiece f h cont).chart_mk (a := Sum.inl v) hv⟩

/-- The patch of an end reads a point of that end as itself. -/
theorem tipPatch_tip (i : Bool) (cont : Continuous (h i)) {v : RoundBall.Source (m+1)}
    (hv : v ∈ tipFree h i) :
    Attachment.tip f h i v.val ∈ (tipPatch f h i cont).source ∧
      tipPatch f h i cont (Attachment.tip f h i v.val) = v := by
  rw [tip_eq_mk f h i v.property]
  exact ⟨⟨rfl,hv⟩,(tipPiece f h i cont).chart_mk (a := Sum.inr (i,v)) ⟨rfl,hv⟩⟩

theorem middlePatch_symm (cont : ∀ j, Continuous (f j)) (v : RoundBall.Source (m+1)) :
    (middlePatch f h cont).symm v = Attachment.middle f h v.val :=
  (middle_eq_mk f h v.property).symm

theorem tipPatch_symm (i : Bool) (cont : Continuous (h i)) (v : RoundBall.Source (m+1)) :
    (tipPatch f h i cont).symm v = Attachment.tip f h i v.val :=
  (tip_eq_mk f h i v.property).symm

/-- A point of the source of the middle patch is a point of the middle disk
on no face. -/
theorem exists_of_mem_middlePatch (cont : ∀ j, Continuous (f j)) {q : Attachment f h}
    (hq : q ∈ (middlePatch f h cont).source) :
    ∃ v ∈ middleFree f, q = Quot.mk _ (Sum.inl v) ∧ middlePatch f h cont q = v := by
  revert hq
  refine Quot.inductionOn q fun a ha => ?_
  rcases a with v | r
  · exact ⟨v,ha,rfl,(middlePiece f h cont).chart_mk (a := Sum.inl v) ha⟩
  · exact (ha : False).elim

/-- A point of the source of the patch of an end is a point of that end not
on its face. -/
theorem exists_of_mem_tipPatch (i : Bool) (cont : Continuous (h i)) {q : Attachment f h}
    (hq : q ∈ (tipPatch f h i cont).source) :
    ∃ v ∈ tipFree h i, q = Quot.mk _ (Sum.inr (i,v)) ∧ tipPatch f h i cont q = v := by
  revert hq
  refine Quot.inductionOn q fun a ha => ?_
  rcases a with v | ⟨j,v⟩
  · exact (ha : False).elim
  · obtain ⟨rfl,hv⟩ : j = i ∧ v ∈ tipFree h i := ha
    exact ⟨v,hv,rfl,(tipPiece f h j cont).chart_mk (a := Sum.inr (j,v)) ⟨rfl,hv⟩⟩

/-! ### The punctured attachment in the disk patches -/

/-- The source of the middle patch lies in the punctured attachment. -/
theorem middlePatch_source_subset_punctured (cont : ∀ j, Continuous (f j))
    {X : Bool → SmoothDiskEmbedding (m+1)} (inside : ∀ j, (X j).image ⊆ ball (0:V) 1) :
    (middlePatch f h cont).source ⊆ Attachment.punctured f h X := by
  intro q hq
  obtain ⟨v,-,rfl,-⟩ := exists_of_mem_middlePatch cont hq
  rw [←middle_eq_mk f h v.property]
  exact Attachment.middle_mem_punctured inside v.val

/-- In the patch of an end the punctured attachment is the complement of the
open hole. -/
theorem tipPatch_mem_punctured_iff (i : Bool) (cont : Continuous (h i))
    {X : Bool → SmoothDiskEmbedding (m+1)} (inside : ∀ j, (X j).image ⊆ ball (0:V) 1)
    {q : Attachment f h} (hq : q ∈ (tipPatch f h i cont).source) :
    q ∈ Attachment.punctured f h X ↔ (tipPatch f h i cont q).val ∉ interior (X i).image := by
  obtain ⟨v,-,rfl,val⟩ := exists_of_mem_tipPatch i cont hq
  rw [val,←tip_eq_mk f h i v.property]
  exact Attachment.tip_mem_punctured_iff inside v.property

/-- The labeled boundary of the hole of an end lies in the source of the
patch of that end, which reads it as the frontier of the hole. -/
theorem holeBoundary_subset_tipPatch (i : Bool) (cont : Continuous (h i))
    {X : SmoothDiskEmbedding (m+1)} (inside : X.image ⊆ ball (0:V) 1) {q : Attachment f h}
    (hq : q ∈ Attachment.holeBoundary f h i X) :
    q ∈ (tipPatch f h i cont).source ∧ (tipPatch f h i cont q).val ∈ frontier X.image := by
  obtain ⟨w,hw,rfl⟩ := hq
  have small : ‖w‖ < 1 := mem_ball_zero_iff.mp (inside (X.isClosed_image.frontier_subset hw))
  have at_w := tipPatch_tip (f := f) i cont
    (v := ⟨w,mem_closedBall_zero_iff.mpr small.le⟩) (mem_tipFree_of_norm_lt h i small)
  refine ⟨at_w.1,?_⟩
  rw [at_w.2]
  exact hw

end Patches

/-! ### A ball-preserving matching in the disk patches -/

section Matching
variable {f g h k : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}

/-- The middle map of a matching preserves the free part of the middle disk. -/
theorem middleFree_iff_of_match (M : BallMatch f g h k) (v : RoundBall.Source (m+1)) :
    v ∈ middleFree f ↔ ballRestrict M.A M.mapsA v ∈ middleFree g := by
  constructor
  · intro hv j y eq
    have place := M.placeA j (faceParameter (M.O j).symm y)
    rw [faceParameter_apply_symm] at place
    have same : M.A v.val = M.A (f j (faceParameter (M.O j).symm y)).val :=
      (congrArg Subtype.val eq).trans place.symm
    exact hv j _ (Subtype.ext (M.A.injective same))
  · intro hv j x eq
    refine hv j (faceParameter (M.O j) x) (Subtype.ext ?_)
    change M.A v.val = (g j (faceParameter (M.O j) x)).val
    rw [eq]
    exact M.placeA j x

/-- The map of end `i` of a matching preserves the free part of that end. -/
theorem tipFree_iff_of_match (M : BallMatch f g h k) (i : Bool) (v : RoundBall.Source (m+1)) :
    v ∈ tipFree h i ↔ ballRestrict (M.C i) (M.mapsC i) v ∈ tipFree k i := by
  constructor
  · intro hv y eq
    have place := M.placeC i (faceParameter (M.O i).symm y)
    rw [faceParameter_apply_symm] at place
    have same : M.C i v.val = M.C i (h i (faceParameter (M.O i).symm y)).val :=
      (congrArg Subtype.val eq).trans place.symm
    exact hv _ (Subtype.ext ((M.C i).injective same))
  · intro hv x eq
    refine hv (faceParameter (M.O i) x) (Subtype.ext ?_)
    change M.C i v.val = (k i (faceParameter (M.O i) x)).val
    rw [eq]
    exact M.placeC i x

/-- In the middle patches the glued homeomorphism is the restriction of the
ambient diffeomorphism `M.A` to the closed ball. -/
theorem middlePatch_natural (M : BallMatch f g h k) (cf : ∀ j, Continuous (f j))
    (cg : ∀ j, Continuous (g j)) {q : Attachment f h} (hq : q ∈ (middlePatch f h cf).source) :
    M.homeomorph q ∈ (middlePatch g k cg).source ∧
      middlePatch g k cg (M.homeomorph q) = ballRestrict M.A M.mapsA (middlePatch f h cf q) := by
  obtain ⟨v,hv,rfl,val⟩ := exists_of_mem_middlePatch cf hq
  have there : ballRestrict M.A M.mapsA v ∈ middleFree g := (middleFree_iff_of_match M v).mp hv
  rw [val]
  exact ⟨there,(middlePiece g k cg).chart_mk
    (a := Sum.inl (ballRestrict M.A M.mapsA v)) there⟩

/-- In the patches of end `i` the glued homeomorphism is the restriction of
the ambient diffeomorphism `M.C i` to the closed ball. -/
theorem tipPatch_natural (M : BallMatch f g h k) (i : Bool) (ch : Continuous (h i))
    (ck : Continuous (k i)) {q : Attachment f h} (hq : q ∈ (tipPatch f h i ch).source) :
    M.homeomorph q ∈ (tipPatch g k i ck).source ∧
      tipPatch g k i ck (M.homeomorph q) =
        ballRestrict (M.C i) (M.mapsC i) (tipPatch f h i ch q) := by
  obtain ⟨v,hv,rfl,val⟩ := exists_of_mem_tipPatch i ch hq
  have there : ballRestrict (M.C i) (M.mapsC i) v ∈ tipFree k i := (tipFree_iff_of_match M i v).mp hv
  rw [val]
  exact ⟨⟨rfl,there⟩,(tipPiece g k i ck).chart_mk
    (a := Sum.inr (i,ballRestrict (M.C i) (M.mapsC i) v)) ⟨rfl,there⟩⟩

end Matching

end Ordinary

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.FreePiece.chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.middlePatch,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.tipPatch,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.middlePatch_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.tipPatch_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.tipPatch_mem_punctured_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.holeBoundary_subset_tipPatch,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.middlePatch_natural,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.tipPatch_natural] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.middlePatch_natural
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.Ordinary.tipPatch_natural
