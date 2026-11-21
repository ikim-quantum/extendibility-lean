import ExtendibilityPaper.SectionNine.MergingCutReassembly
import ExtendibilityPaper.SectionNine.MergingCutMaterialPieces

/-!
# The glued model of the rounded pieces is the original material

In the native material of the merging bridge the middle `M` and the two
closed ends `B j` cover everything and meet on the two cutting disks. The
rounded middle and the rounded ends are subsets of `M` and of the `B j` whose
defects are over strips at the cutting rims.

`exists_bridge_reassembly` lifts the whole-disk product collars of the two
cuts to the material, on tube occurrences, and proves for every `δ` between
the defect height and the collar width:

* the lifted collars are product collars across the cuts between `M` and the
  `B j` (`CutReassembly.SplitCollars`): injective, the sign of the collar
  parameter selects the piece, the two collars are disjoint and each end is
  disjoint from the collar of the other cut;
* the rounded pieces have their defects inside the open cylinders of
  half-height `δ` (`CutReassembly.ConfinedRoundings`);
* the residual rounded middle, the two closed cylinders and the two residual
  rounded ends cover the whole material.

By the lemmas of `MergingCutReassemblyPlanar` the residual pieces are then
the product slabs `t ≤ -δ` and `δ ≤ t` of the collars, each meets its
cylinder exactly in the face `t = ∓δ`, and the residual middle is disjoint
from the residual ends.

A rounded piece enters only through its defect statement, and a rounded end
only as the set of occurrences in its closed end over a prescribed physical
set. `range_eq_of_tube_lift` and `range_eq_of_end_lift` identify these sets
with the ranges of arbitrary lifts having the stated physical images.

Smoothness of the lifted collar in an atlas of the material is not treated
here. The lift is continuous on the closed collar and its physical
composite is the ambient collar map, which is `C∞` with injective
differential on an open set containing the closed collar.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open CutReassembly

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN

variable {b c ρ r η : ℝ} (H : TubeData F i ν s b c) (O I : Bool → SmoothDiskEmbedding d)
variable {R : Bool → ℝ} {Φ : ∀ k : Bool, normalHyperplane (capAxis i k) × ℝ → Ambient d}
  (C : ∀ k, CutCollar F i ν hs tube k b c η (R k) (Φ k))

include H in
/-- A boundary point is in at most one cap. -/
theorem cap_unique {j k : Bool} {q : Boundary d} (hj : q ∈ cap i j) (hk : q ∈ cap i k) :
    j = k := by
  by_contra ne
  have zero : s ≤ 0 := by
    cases j <;> cases k
    · exact (ne rfl).elim
    · simpa using H.sep _ ⟨q,hj,rfl⟩ _ ⟨q,hk,rfl⟩
    · simpa using H.sep _ ⟨q,hk,rfl⟩ _ ⟨q,hj,rfl⟩
    · exact (ne rfl).elim
  linarith [H.hb,H.hbs]

include H C in
/-- The closed collars of the two cuts are disjoint. -/
theorem collar_ne (hη : η ≤ b/32) {j k : Bool} (ne : j ≠ k)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 (R j)) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) {w : normalHyperplane (capAxis i k)} (hw : w ∈ closedBall 0 (R k))
    {u : ℝ} (hu : u ∈ Ioo (-η) η) : Φ j (v,t) ≠ Φ k (w,u) := by
  intro eq
  have hb := H.hb
  have hbs := H.hbs
  obtain ⟨q,hq,e1,-⟩ := (C j).over_cap F i ν hs tube hv ht
  obtain ⟨q',hq',e2,-⟩ := (C k).over_cap F i ν hs tube hw hu
  have same : ray (q,7*b/16 + t) = ray (q',7*b/16 + u) := e1.trans (eq.trans e2.symm)
  have id := outTube
    (show (q,7*b/16 + t) ∈ (univ : Set (Boundary d)) ×ˢ Ioo (-s) s from
      ⟨trivial,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩)
    (show (q',7*b/16 + u) ∈ (univ : Set (Boundary d)) ×ˢ Ioo (-s) s from
      ⟨trivial,⟨by linarith [hu.1],by linarith [hu.2]⟩⟩) same
  have qq : q = q' := congrArg Prod.fst id
  exact ne (cap_unique F i ν H hq (qq ▸ hq'))

include H C in
/-- The closed collar of a cut is in the outer disk of its end. -/
theorem collar_outer (hη : η ≤ b/32)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image) {k : Bool}
    {v : normalHyperplane (capAxis i k)} (hv : v ∈ closedBall 0 (R k)) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) : Φ k (v,t) ∈ (O k).image := by
  have hb := H.hb
  obtain ⟨q,hq,e,-⟩ := (C k).over_cap F i ν hs tube hv ht
  rw [← e]
  apply buf k
  apply mem_cthickening_of_dist_le _ (F.boundaryMap q) _ _
    (show F.boundaryMap q ∈ capImage F i k from ⟨q,hq,rfl⟩)
  exact (F.toImmersedRegion.normalTube_dist outN q _).trans_le
    (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2])

variable (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c)
      (⋃ j,(O j).image \ interior (I j).image)
      (⋃ j,windowCore F i ν hs tube j b) (⋃ j,faceWindow F i ν hs tube j b)
      (⋃ j,{x | reentrantTrench F (F.outwardNormal ν hs tube)
        (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x≤0} ∩ faceWindow F i ν hs tube j b) r)
set_option quotPrecheck false in
local notation "endPiece" =>
  (range Q.annulusPoint ∪ Q.tubePoint '' (Subtype.val ⁻¹' raisedEndCaps F i ν hs tube b))
set_option quotPrecheck false in
local notation "midPiece" => (Q.tubePoint '' (Subtype.val ⁻¹' centralCutRegion F i ν hs tube b))

omit [NeZero d] in
/-- A lift to tube occurrences with physical image `g` has the range of all
tube occurrences over the range of `g`. -/
theorem range_eq_of_tube_lift {T A K W M : Set (Ambient d)} {r : ℝ}
    (Q : MaterialCollar.Overlap T A K W M r) {X : Type*} {g : X → Ambient d}
    {f : X → Q.Bridge} (occ : ∀ x, f x ∈ range Q.tubePoint) (phys : ∀ x, Q.phys (f x) = g x) :
    range f = Q.tubePoint '' (Subtype.val ⁻¹' range g) := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := occ x
    refine ⟨y,⟨x,?_⟩,hy⟩
    rw [← phys x,← hy]
    rfl
  · rintro ⟨y,⟨x,hx⟩,rfl⟩
    obtain ⟨z,hz⟩ := occ x
    have same : z.val = y.val := by
      have := phys x
      rw [← hz] at this
      exact this.trans hx
    exact ⟨x,hz ▸ congrArg Q.tubePoint (Subtype.ext same)⟩

omit [NeZero d] in
/-- A lift into a set `B` of occurrences on which the physical map is
injective, with physical image `g`, has the range of all occurrences in `B`
over the range of `g`. -/
theorem range_eq_of_end_lift {X Y : Type*} {phys : Y → Ambient d} {B : Set Y}
    (inj : InjOn phys B) {g : X → Ambient d} {f : X → Y} (occ : ∀ x, f x ∈ B)
    (eq : ∀ x, phys (f x) = g x) : range f = B ∩ phys ⁻¹' range g := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨occ x,x,(eq x).symm⟩
  · rintro ⟨hB,x,hx⟩
    exact ⟨x,inj (occ x) hB ((eq x).trans hx)⟩

open Classical in
/-- The collars on tube occurrences of the material. Outside the tube the
value is a base point and nothing is claimed. -/
def collarLift (base : Q.Bridge)
    (Φ : ∀ k : Bool, normalHyperplane (capAxis i k) × ℝ → Ambient d) (k : Bool)
    (p : normalHyperplane (capAxis i k) × ℝ) : Q.Bridge :=
  if h : Φ k p ∈ roundedTubeBody F i ν hs tube b c then Q.tubePoint ⟨Φ k p,h⟩ else base

include H C in
/-- **The glued model is the original material.** The product collars of
the two cuts lift to the material of the bridge. For every `δ` from the
defect height `ε` up to the collar width, the lifted collars split the
material into the middle and the two ends, the rounded pieces have their
defects inside the open cylinders of half-height `δ`, the middle meets each
end in the central slice, and the residual rounded pieces together with the
two closed cylinders cover the whole material. -/
theorem exists_bridge_reassembly (hη : η ≤ b/32) (hR : ∀ k, 0 ≤ R k)
    (hρ : 0 < ρ) (small : ρ ≤ b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (nested : ∀ j, (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) (hδ : δ < η)
    {Dm : Set (Ambient d)}
    (sub : Dm ⊆ roundedTubeBody F i ν hs tube b c ∩ centralCutRegion F i ν hs tube b)
    (mid : MiddleDefect F i ν hs tube b c ε Dm) {Sh : Bool → Set (Ambient d)}
    (fin : ∀ j, EndDefect F i ν hs tube j b ε
      (physicalCutEnd F i ν hs tube j (O j).image (I j).image b c) (Sh j)) :
    ∃ Ψ : ∀ k : Bool, normalHyperplane (capAxis i k) × ℝ → Q.Bridge,
      (∀ k, ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i k)) (R k), ∀ t ∈ Ioo (-η) η,
        Ψ k (v,t) ∈ range Q.tubePoint ∧ Q.phys (Ψ k (v,t)) = Φ k (v,t)) ∧
      (∀ k, ContinuousOn (Ψ k) (closedBall 0 (R k) ×ˢ Ioo (-η) η)) ∧
      SplitCollars Ψ (fun k => closedBall 0 (R k)) η midPiece
        (fun j => endPiece ∩ Q.phys ⁻¹' (O j).image) ∧
      ConfinedRoundings Ψ (fun k => closedBall 0 (R k)) η midPiece
        (fun j => endPiece ∩ Q.phys ⁻¹' (O j).image) δ
        (Q.tubePoint '' (Subtype.val ⁻¹' Dm))
        (fun j => (endPiece ∩ Q.phys ⁻¹' (O j).image) ∩ Q.phys ⁻¹' Sh j) ∧
      (∀ j, midPiece ∩ (endPiece ∩ Q.phys ⁻¹' (O j).image) ⊆
        Ψ j '' (closedBall 0 (R j) ×ˢ {0})) ∧
      (Q.tubePoint '' (Subtype.val ⁻¹' Dm) \ ⋃ k, Ψ k '' (closedBall 0 (R k) ×ˢ Ioo (-δ) δ)) ∪
        (⋃ j, Ψ j '' (closedBall 0 (R j) ×ˢ Icc (-δ) δ)) ∪
        (⋃ j, ((endPiece ∩ Q.phys ⁻¹' (O j).image) ∩ Q.phys ⁻¹' Sh j) \
          Ψ j '' (closedBall 0 (R j) ×ˢ Ioo (-δ) δ)) = univ := by
  have hb := H.hb
  have hη0 : 0 < η := by linarith
  have hT : ∀ k, ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i k)) (R k), ∀ t ∈ Ioo (-η) η,
      Φ k (v,t) ∈ roundedTubeBody F i ν hs tube b c := fun k v hv t ht =>
    ((C k).over_cap F i ν hs tube hv ht).choose_spec.2.2
  let base : Q.Bridge := Q.tubePoint ⟨Φ false (0,0),
    hT false 0 (mem_closedBall_self (hR false)) 0 ⟨by linarith,hη0⟩⟩
  let Ψ : ∀ k : Bool, normalHyperplane (capAxis i k) × ℝ → Q.Bridge :=
    collarLift F i ν hs tube O I Q base Φ
  have lift : ∀ k, ∀ v (hv : v ∈ closedBall (0 : normalHyperplane (capAxis i k)) (R k)),
      ∀ t (ht : t ∈ Ioo (-η) η), Ψ k (v,t) = Q.tubePoint ⟨Φ k (v,t),hT k v hv t ht⟩ :=
    fun k v hv t ht => dite_eq_left_of_eq_true (eq_true (hT k v hv t ht))
  obtain ⟨pieces,disj,cover⟩ := three_material_cut_pieces F i ν hs tube H O I buf apart Q
  have inj := cut_ends_injOn F i ν hs tube O I H hρ small image nested apart Q
  have zeroMem : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith,hη0⟩
  -- the sign of the collar parameter in the middle
  have midIff : ∀ k, ∀ v (_ : v ∈ closedBall (0 : normalHyperplane (capAxis i k)) (R k)),
      ∀ t (_ : t ∈ Ioo (-η) η), (Ψ k (v,t) ∈ midPiece ↔ t ≤ 0) := by
    intro k v hv t ht
    rw [lift k v hv t ht]
    constructor
    · rintro ⟨x,hx,eq⟩
      have e : x.val = Φ k (v,t) := congrArg Subtype.val (Q.tubePoint_injective eq)
      have hx' : x.val ∈ centralCutRegion F i ν hs tube b := hx
      rw [e] at hx'
      exact ((C k).middle v hv t ht).mp ⟨hT k v hv t ht,hx'⟩
    · intro h
      exact ⟨⟨_,hT k v hv t ht⟩,(((C k).middle v hv t ht).mpr h).2,rfl⟩
  -- the cutting disk is the central slice
  have cutDisk : ∀ k, midPiece ∩ (endPiece ∩ Q.phys ⁻¹' (O k).image) ⊆
      Ψ k '' (closedBall 0 (R k) ×ˢ {0}) := by
    intro k p hp
    obtain ⟨x,hx,rfl⟩ := (Set.ext_iff.mp (pieces k).2.2 p).mp hp
    have hx' : x.val ∈ attachingDisk F i ν hs tube k (7*b/8) (11/784) := hx
    rw [← (C k).cut_disk F i ν hs tube H hη0] at hx'
    obtain ⟨⟨v,t⟩,⟨hv,ht⟩,eq⟩ := hx'
    have t0 : t = 0 := ht
    subst t0
    refine ⟨(v,0),⟨hv,rfl⟩,?_⟩
    rw [lift k v hv 0 zeroMem]
    exact congrArg Q.tubePoint (Subtype.ext eq)
  -- the nonnegative side is in the end
  have endOf : ∀ k, ∀ v (_ : v ∈ closedBall (0 : normalHyperplane (capAxis i k)) (R k)),
      ∀ t (_ : t ∈ Ioo (-η) η), 0 ≤ t → Ψ k (v,t) ∈ endPiece ∩ Q.phys ⁻¹' (O k).image := by
    intro k v hv t ht h
    rw [lift k v hv t ht]
    refine ⟨Or.inr ⟨⟨_,hT k v hv t ht⟩,(((C k).ends v hv t ht).mpr h).2,rfl⟩,?_⟩
    change Φ k (v,t) ∈ (O k).image
    exact collar_outer F i ν hs tube H O C hη buf hv ht
  have endIff : ∀ k, ∀ v (_ : v ∈ closedBall (0 : normalHyperplane (capAxis i k)) (R k)),
      ∀ t (_ : t ∈ Ioo (-η) η),
        (Ψ k (v,t) ∈ endPiece ∩ Q.phys ⁻¹' (O k).image ↔ 0 ≤ t) := by
    intro k v hv t ht
    refine ⟨fun hB => ?_,endOf k v hv t ht⟩
    by_contra neg
    have inM := (midIff k v hv t ht).mpr (not_le.mp neg).le
    obtain ⟨⟨w,u⟩,⟨hw,hu⟩,eq⟩ := cutDisk k ⟨inM,hB⟩
    have u0 : u = 0 := hu
    subst u0
    rw [lift k w hw 0 zeroMem,lift k v hv t ht] at eq
    have e := congrArg Subtype.val (Q.tubePoint_injective eq)
    have id := (C k).injOn
      (show (w,(0:ℝ)) ∈ (univ : Set (normalHyperplane (capAxis i k))) ×ˢ Ioo (-η) η from
        ⟨trivial,zeroMem⟩)
      (show (v,t) ∈ (univ : Set (normalHyperplane (capAxis i k))) ×ˢ Ioo (-η) η from
        ⟨trivial,ht⟩) e
    have tz : (0:ℝ) = t := congrArg Prod.snd id
    linarith [not_le.mp neg]
  have injΨ : ∀ k, InjOn (Ψ k) (closedBall 0 (R k) ×ˢ Ioo (-η) η) := by
    rintro k ⟨v,t⟩ ⟨hv,ht⟩ ⟨w,u⟩ ⟨hw,hu⟩ eq
    rw [lift k v hv t ht,lift k w hw u hu] at eq
    exact (C k).injOn ⟨trivial,ht⟩ ⟨trivial,hu⟩
      (congrArg Subtype.val (Q.tubePoint_injective eq))
  have neΨ : ∀ j k : Bool, j ≠ k →
      ∀ v (_ : v ∈ closedBall (0 : normalHyperplane (capAxis i j)) (R j)),
      ∀ t (_ : t ∈ Ioo (-η) η),
      ∀ w (_ : w ∈ closedBall (0 : normalHyperplane (capAxis i k)) (R k)),
      ∀ u (_ : u ∈ Ioo (-η) η), Ψ j (v,t) ≠ Ψ k (w,u) := by
    intro j k ne v hv t ht w hw u hu eq
    rw [lift j v hv t ht,lift k w hw u hu] at eq
    exact collar_ne F i ν hs tube H C hη ne hv ht hw hu
      (congrArg Subtype.val (Q.tubePoint_injective eq))
  have Bdisj : ∀ j k : Bool, j ≠ k → ∀ p : Q.Bridge,
      p ∈ endPiece ∩ Q.phys ⁻¹' (O j).image → p ∈ endPiece ∩ Q.phys ⁻¹' (O k).image → False := by
    intro j k ne p hj hk
    cases j <;> cases k
    · exact ne rfl
    · exact disjoint_left.mp disj hj hk
    · exact disjoint_left.mp disj hk hj
    · exact ne rfl
  have split : SplitCollars Ψ (fun k => closedBall 0 (R k)) η midPiece
      (fun j => endPiece ∩ Q.phys ⁻¹' (O j).image) := by
    refine ⟨injΨ,fun k v hv t ht => midIff k v hv t ht,fun k v hv t ht => endIff k v hv t ht,
      ?_,?_⟩
    · intro j k ne
      refine disjoint_left.mpr ?_
      rintro _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ ⟨⟨w,u⟩,⟨hw,hu⟩,eq⟩
      exact neΨ j k ne v hv t ht w hw u hu eq.symm
    · intro j k ne
      refine disjoint_left.mpr ?_
      rintro _ hB ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
      rcases le_total 0 t with h|h
      · exact Bdisj j k ne _ hB (endOf k v hv t ht h)
      · have inM := (midIff k v hv t ht).mpr h
        obtain ⟨⟨w,u⟩,⟨hw,hu⟩,eq⟩ := cutDisk j ⟨inM,hB⟩
        have u0 : u = 0 := hu
        subst u0
        exact neΨ j k ne w hw 0 zeroMem v hv t ht eq
  have conf : ConfinedRoundings Ψ (fun k => closedBall 0 (R k)) η midPiece
      (fun j => endPiece ∩ Q.phys ⁻¹' (O j).image) δ (Q.tubePoint '' (Subtype.val ⁻¹' Dm))
      (fun j => (endPiece ∩ Q.phys ⁻¹' (O j).image) ∩ Q.phys ⁻¹' Sh j) := by
    refine ⟨by linarith,hδ,?_,fun j => inter_subset_left,?_,?_⟩
    · exact image_mono (preimage_mono fun x hx => (sub hx).2)
    · rintro p ⟨⟨x,hx,rfl⟩,out⟩
      have gone : x.val ∉ Dm := fun h => out ⟨x,h,rfl⟩
      have hit := middle_defect_subset F i ν hs tube C (by linarith : ε ≤ η) mid
        ⟨⟨x.property,hx⟩,gone⟩
      obtain ⟨k,⟨v,t⟩,⟨hv,ht⟩,eq⟩ := mem_iUnion.mp hit
      have wide : t ∈ Ioo (-η) η := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      refine mem_iUnion.mpr ⟨k,(v,t),⟨hv,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩,?_⟩
      rw [lift k v hv t wide]
      exact congrArg Q.tubePoint (Subtype.ext eq)
    · rintro j p ⟨hB,out⟩
      have phys : Q.phys p ∈ physicalCutEnd F i ν hs tube j (O j).image (I j).image b c :=
        (Set.ext_iff.mp (pieces j).2.1 _).mp (mem_image_of_mem Q.phys hB)
      have gone : Q.phys p ∉ Sh j := fun h => out ⟨hB,h⟩
      obtain ⟨⟨v,t⟩,⟨hv,ht⟩,eq⟩ := (C j).end_defect_subset F i ν hs tube H hη
        (by linarith : ε ≤ η) (fin j) ⟨phys,gone⟩
      have wide : t ∈ Ioo (-η) η := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have hB' := endOf j v hv t wide ht.1
      have same : Ψ j (v,t) = p := inj hB'.1 hB.1 (by
        rw [lift j v hv t wide]
        exact eq)
      exact ⟨(v,t),⟨hv,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩,same⟩
  have coverEq : midPiece ∪ ⋃ j : Bool, endPiece ∩ Q.phys ⁻¹' (O j).image = univ := by
    apply eq_univ_of_forall
    intro p
    rcases (Set.ext_iff.mp cover p).mpr trivial with h|h|h
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨false,h⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨true,h⟩)
  refine ⟨Ψ,fun k v hv t ht => ?_,fun k => ?_,split,conf,cutDisk,(conf.cover split).trans coverEq⟩
  · rw [lift k v hv t ht]
    exact ⟨⟨_,rfl⟩,rfl⟩
  · have big : closedBall (0 : normalHyperplane (capAxis i k)) (R k) ×ˢ Ioo (-η) η ⊆
        univ ×ˢ Ioo (-η) η := prod_mono (subset_univ _) subset_rfl
    have hT' : ∀ p : ↥(closedBall (0 : normalHyperplane (capAxis i k)) (R k) ×ˢ Ioo (-η) η),
        Φ k p.val ∈ roundedTubeBody F i ν hs tube b c := by
      rintro ⟨⟨v,t⟩,hv,ht⟩
      exact hT k v hv t ht
    have same : ∀ p : ↥(closedBall (0 : normalHyperplane (capAxis i k)) (R k) ×ˢ Ioo (-η) η),
        Q.tubePoint ⟨Φ k p.val,hT' p⟩ = Ψ k p.val := by
      rintro ⟨⟨v,t⟩,hv,ht⟩
      exact (lift k v hv t ht).symm
    have c1 : Continuous (fun p : ↥(closedBall (0 : normalHyperplane (capAxis i k)) (R k) ×ˢ
        Ioo (-η) η) => Φ k p.val) :=
      continuousOn_iff_continuous_domRestrict.mp ((C k).smooth.continuousOn.mono big)
    have c2 : Continuous (fun p : ↥(closedBall (0 : normalHyperplane (capAxis i k)) (R k) ×ˢ
        Ioo (-η) η) => Q.tubePoint ⟨Φ k p.val,hT' p⟩) :=
      Q.continuous_tubePoint.comp (c1.subtype_mk _)
    exact continuousOn_iff_continuous_domRestrict.mpr (c2.congr same)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cap_unique,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collar_ne,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collar_outer,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.range_eq_of_tube_lift,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.range_eq_of_end_lift,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_bridge_reassembly] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
