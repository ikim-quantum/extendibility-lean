import ExtendibilityPaper.SectionNine.MergingNativeEndShellSheet
import ExtendibilityPaper.SectionNine.MergingNativeCutCover
import ExtendibilityPaper.SectionNine.MergingCutReassemblyBridge
import ExtendibilityPaper.SectionNine.MergingEndCutRelativeSeam

/-!
# The two rounded end shells in the native material

`nativeEndShell j` is the set of occurrences, in the original closed end of
the native material `Q.Bridge`, over the rounded shell
`(O j).image \ interior (D j).image`. The original closed end consists of
all annulus occurrences and of the tube occurrences above the cuts.

Proved for the actual bridge, with no hypothesis on a presentation:

* `isCompact_nativeEndShell`, `nativeEndShell_disjoint`;
* `phys_injOn_nativeEndShells`: the physical map is injective on the union
  of the two shells; `nativeEndShell_embedded`: each is a closed embedding;
* `phys_image_nativeEndShell`: the physical image is exactly the rounded
  shell, for every `EndRounding`;
* `nativeEndShell_sheets`: the shell is the union of its annulus
  occurrences and of its tube occurrences above the cut;
* `range_eq_nativeEndShell`, `RoundedMaterialParam.range_ann`: every lift of
  a parametrization of the rounded shell to the closed end has the shell as
  its range; `RoundedMaterialParam.range_mid` is the same for the middle.

In a cut collar `Φ` of width at most `b/32`:

* `collar_fiber`: every occurrence of a collar point is its tube occurrence
  and is not an annulus occurrence;
* `phys_injOn_preimage_collar`: the physical map is injective on the whole
  preimage of the collar;
* `preimage_cutSlab_eq`, `isOpen_lifted_collar`, `tubeLift_image_collar`: the
  lifted collar is the whole preimage of the open slab at the cut, hence an
  open set of the native material;
* `collar_mem_nativeEndShell_iff`, `collar_mem_middle_iff`: the shell and
  the rounded middle are cut out on the lifted collar by their profiles;
* `nativeEndShell_inter_collar`: the part of the shell over the collar is
  the lift of the profile set;
* `collar_not_mem_other_shell`: the other shell does not meet the collar;
* `native_contact`: the rounded middle and the shell meet exactly in the
  tube occurrences of the flat face `cutFace j`;
* `collar_gap`: a collar occurrence in neither rounded piece is in the box
  `|t| < c·b`, `-(c·b) < V`.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN
variable {b c ρ r : ℝ} (H : TubeData F i ν s b c) (O I : Bool → SmoothDiskEmbedding d)
local notation "T" => roundedTubeBody F i ν hs tube b c
local notation "ends" => raisedEndCaps F i ν hs tube b
variable (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c)
      (⋃ j, (O j).image \ interior (I j).image)
      (⋃ j, windowCore F i ν hs tube j b) (⋃ j, faceWindow F i ν hs tube j b)
      (⋃ j, {x | reentrantTrench F (F.outwardNormal ν hs tube)
        (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x ≤ 0} ∩ faceWindow F i ν hs tube j b) r)
set_option quotPrecheck false in
local notation "endPiece" => (range Q.annulusPoint ∪ Q.tubePoint '' (Subtype.val ⁻¹' ends))
set_option quotPrecheck false in
local notation "midPiece" => (Q.tubePoint '' (Subtype.val ⁻¹' centralCutRegion F i ν hs tube b))

/-- The lifted rounded end shell: the occurrences in the original closed
end of the native material over the shell between the outer disk and the
rounded filling. -/
def nativeEndShell (D : Bool → SmoothDiskEmbedding d) (j : Bool) : Set Q.Bridge :=
  endPiece ∩ Q.phys ⁻¹' ((O j).image \ interior (D j).image)

variable (D : Bool → SmoothDiskEmbedding d)
set_option quotPrecheck false in
local notation "Shell" => nativeEndShell F i ν hs tube O I Q D

theorem isCompact_endPiece : IsCompact endPiece := by
  have := Q.compactSpace_annulusPiece
  have := Q.compactSpace_tube
  exact (isCompact_range Q.continuous_annulusPoint).union
    (((isCompact_raisedEndCaps F i ν hs tube b).isClosed.preimage
      continuous_subtype_val).isCompact.image Q.continuous_tubePoint)

/-- Each lifted shell is compact. -/
theorem isCompact_nativeEndShell (j : Bool) : IsCompact (Shell j) :=
  (isCompact_endPiece F i ν hs tube O I Q).inter_right
    ((((O j).isCompact_image.isClosed.sdiff isOpen_interior)).preimage Q.continuous_phys)

theorem nativeEndShell_subset_end (j : Bool) :
    Shell j ⊆ endPiece ∩ Q.phys ⁻¹' (O j).image := fun _ hp => ⟨hp.1,hp.2.1⟩

/-- The physical map sends each lifted shell into the rounded shell. -/
theorem mapsTo_nativeEndShell (j : Bool) :
    MapsTo Q.phys (Shell j) ((O j).image \ interior (D j).image) := fun _ hp => hp.2

/-- The two lifted shells are disjoint. -/
theorem nativeEndShell_disjoint (apart : Disjoint (O false).image (O true).image) :
    Disjoint (Shell false) (Shell true) :=
  disjoint_left.mpr fun _ hp hq => disjoint_left.mp apart hp.2.1 hq.2.1

/-- The lifted shell is the union of its annulus occurrences and of its
tube occurrences above the cut. -/
theorem nativeEndShell_sheets (j : Bool) : Shell j =
    Q.annulusPoint '' {y | y.val ∈ (O j).image \ interior (D j).image} ∪
      Q.tubePoint '' {u | u.val ∈ ((O j).image \ interior (D j).image) ∩ ends} := by
  ext p
  constructor
  · rintro ⟨(⟨y,rfl⟩|⟨u,hu,rfl⟩),hp⟩
    · exact Or.inl ⟨y,hp,rfl⟩
    · exact Or.inr ⟨u,⟨hp,hu⟩,rfl⟩
  · rintro (⟨y,hy,rfl⟩|⟨u,hu,rfl⟩)
    · exact ⟨Or.inl (mem_range_self y),hy⟩
    · exact ⟨Or.inr ⟨u,hu.2,rfl⟩,hu.1⟩

/-- A tube occurrence above the cut is in the lifted shell exactly when its
physical point is in the rounded shell. -/
theorem tubePoint_mem_nativeEndShell {j : Bool} {u : ↥T} (hu : u.val ∈ ends) :
    Q.tubePoint u ∈ Shell j ↔ u.val ∈ (O j).image \ interior (D j).image :=
  ⟨fun h => h.2,fun h => ⟨Or.inr ⟨u,hu,rfl⟩,h⟩⟩

section Facts
variable (hρ : 0 < ρ) (small : ρ ≤ b/2/16384)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (nested : ∀ j, (I j).image ⊆ (O j).image)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
include H small image nested apart

/-- **The physical map is injective on the union of the two lifted
shells.** -/
theorem phys_injOn_nativeEndShells : InjOn Q.phys (⋃ j, Shell j) := by
  have inj := cut_ends_injOn F i ν hs tube O I H hρ small image nested apart Q
  intro p hp q hq eq
  obtain ⟨j,hj⟩ := mem_iUnion.mp hp
  obtain ⟨k,hk⟩ := mem_iUnion.mp hq
  exact inj hj.1 hk.1 eq

theorem phys_injOn_nativeEndShell (j : Bool) : InjOn Q.phys (Shell j) :=
  (phys_injOn_nativeEndShells F i ν hs tube H O I Q D hρ small image nested apart).mono
    (subset_iUnion (fun j => Shell j) j)

/-- **Each lifted shell is homeomorphic to its physical image.** -/
theorem nativeEndShell_embedded (j : Bool) :
    IsClosedEmbedding (fun p : ↥(Shell j) => Q.phys p.val) := by
  have := isCompact_iff_compactSpace.mp (isCompact_nativeEndShell F i ν hs tube O I Q D j)
  exact (Q.continuous_phys.comp continuous_subtype_val).isClosedEmbedding
    (fun x y eq => Subtype.ext (phys_injOn_nativeEndShell F i ν hs tube H O I Q D hρ small
      image nested apart j x.property y.property eq))

/-- Every lift to the closed end of a map onto the rounded shell has the
lifted shell as its range. -/
theorem range_eq_nativeEndShell {X : Type*} {g : X → Ambient d} {f : X → Q.Bridge} {j : Bool}
    (occ : ∀ x, f x ∈ endPiece) (eq : ∀ x, Q.phys (f x) = g x)
    (img : range g = (O j).image \ interior (D j).image) : range f = Shell j := by
  rw [range_eq_of_end_lift (cut_ends_injOn F i ν hs tube O I H hρ small image nested apart Q)
    occ eq,img]
  rfl

/-- The annulus of a parametrization of the rounded pieces has the lifted
shell as its range. -/
theorem RoundedMaterialParam.range_ann {A : ImmersedHalfSpaceAtlas.AtlasData Q.phys}
    {Dm : SmoothDiskEmbedding d} {g : Bool → RoundAnnulus.Source d → Ambient d}
    {mid : RoundBall.Source d → Q.Bridge} {ann : Bool → RoundAnnulus.Source d → Q.Bridge}
    (P : RoundedMaterialParam F i ν hs tube O I Q A Dm D g mid ann) (j : Bool) :
    range (ann j) = Shell j :=
  range_eq_nativeEndShell F i ν hs tube H O I Q D hρ small image nested apart
    (fun x => ((P.shell j).occurrence x).1) (P.shell j).physical (P.shell_image j)

include buf in
/-- **The physical image of the lifted shell is exactly the rounded
shell.** -/
theorem phys_image_nativeEndShell
    (hD : ∀ j, EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image) (j : Bool) :
    Q.phys '' Shell j = (O j).image \ interior (D j).image := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  · intro x hx
    have img := material_cut_ends_image F i ν hs tube H O I buf apart Q
    obtain ⟨p,hp,eq⟩ : x ∈ Q.phys '' endPiece := by
      rw [img]
      exact mem_iUnion.mpr ⟨j,(hD j).inside hx⟩
    exact ⟨p,⟨hp,(show Q.phys p ∈ (O j).image \ interior (D j).image from eq ▸ hx)⟩,eq⟩

/-! ### The shells in the cut collars -/

section Collar
variable {j : Bool} {η R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
  (C : CutCollar F i ν hs tube j b c η R Φ) (hη : η ≤ b/32)
local notation "V" => seamWall F outN outTube (F.boundaryMap '' rim i j) b
include C hη

/-- **Over a cut collar the material has only the tube sheet.** Every
occurrence of a collar point is its tube occurrence, and it is not an
annulus occurrence. -/
theorem collar_fiber {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) {p : Q.Bridge} (hp : Q.phys p = Φ (v,t)) :
    ∃ hT : Φ (v,t) ∈ T, p = Q.tubePoint ⟨Φ (v,t),hT⟩ ∧ p ∉ range Q.annulusPoint := by
  have hb := H.hb
  obtain ⟨q,hq,eq,hT⟩ := C.over_cap F i ν hs tube hv ht
  have lo : 0 ≤ 7*b/16 + t := by linarith [ht.1]
  have hi : 7*b/16 + t < b/2 - b/32 := by linarith [ht.2]
  obtain ⟨⟨u,rfl⟩,notAnn⟩ := fiber_over_low_cap F i ν hs tube O I H hρ small image nested apart Q
    hq lo hi (hp.trans eq.symm)
  exact ⟨hT,congrArg Q.tubePoint (Subtype.ext hp),notAnn⟩

/-- The physical map is injective on the whole preimage of a cut collar. -/
theorem phys_injOn_preimage_collar :
    InjOn Q.phys (Q.phys ⁻¹' (Φ '' (closedBall 0 R ×ˢ Ioo (-η) η))) := by
  rintro p ⟨⟨v,t⟩,⟨hv,ht⟩,hp⟩ p' - eq
  obtain ⟨hT,e1,-⟩ := collar_fiber F i ν hs tube H O I Q hρ small image nested apart C hη hv ht
    hp.symm
  obtain ⟨_,e2,-⟩ := collar_fiber F i ν hs tube H O I Q hρ small image nested apart C hη hv ht
    (eq.symm.trans hp.symm)
  exact e1.trans e2.symm

/-- **The preimage of the open slab at the cut is the lifted collar.** The
occurrences over the part of the normal tube over the open cap, at heights
within `η` of the cut, are exactly the tube occurrences of the collar
points. Points of the slab outside the tube have no occurrence. -/
theorem preimage_cutSlab_eq :
    Q.phys ⁻¹' cutSlabRegion F i ν hs tube j b η =
      Q.tubePoint '' (Subtype.val ⁻¹' (Φ '' (closedBall 0 R ×ˢ Ioo (-η) η))) := by
  have hb := H.hb
  ext p
  constructor
  · rintro ⟨⟨q,n⟩,⟨hq,hn⟩,eq⟩
    have lo : 0 ≤ n := by linarith [hn.1]
    have hi : n < b/2 - b/32 := by linarith [hn.2]
    obtain ⟨⟨u,rfl⟩,-⟩ := fiber_over_low_cap F i ν hs tube O I H hρ small image nested apart Q
      (cutOpenCap_subset i j hq) lo hi eq.symm
    refine ⟨u,?_,rfl⟩
    change u.val ∈ Φ '' (closedBall 0 R ×ˢ Ioo (-η) η)
    rw [C.image_eq F i ν hs tube H hη]
    exact ⟨u.property,(q,n),⟨hq,hn⟩,eq⟩
  · rintro ⟨u,hu,rfl⟩
    have mem : u.val ∈ T ∩ cutSlabRegion F i ν hs tube j b η := by
      rw [← C.image_eq F i ν hs tube H hη]
      exact hu
    exact mem.2

/-- **The lifted cut collar is open in the native material.** -/
theorem isOpen_lifted_collar :
    IsOpen (Q.tubePoint '' (Subtype.val ⁻¹' (Φ '' (closedBall 0 R ×ˢ Ioo (-η) η)))) := by
  rw [← preimage_cutSlab_eq F i ν hs tube H O I Q hρ small image nested apart C hη]
  exact (isOpen_cutSlabRegion_of_le F i ν hs tube H j hη).preimage Q.continuous_phys

/-- The lift of the collar to tube occurrences has the preimage of the open
slab as its image. -/
theorem tubeLift_image_collar (base : ↥T) :
    tubeLift Q Φ base '' (closedBall 0 R ×ˢ Ioo (-η) η) =
      Q.phys ⁻¹' cutSlabRegion F i ν hs tube j b η := by
  rw [preimage_cutSlab_eq F i ν hs tube H O I Q hρ small image nested apart C hη]
  ext p
  constructor
  · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    obtain ⟨-,-,-,hT⟩ := C.over_cap F i ν hs tube hv ht
    rw [tubeLift_of_mem hT]
    exact ⟨⟨Φ (v,t),hT⟩,⟨(v,t),⟨hv,ht⟩,rfl⟩,rfl⟩
  · rintro ⟨u,⟨z,hz,eq⟩,rfl⟩
    have hT : Φ z ∈ T := eq ▸ u.property
    exact ⟨z,hz,(tubeLift_of_mem hT).trans (congrArg Q.tubePoint (Subtype.ext eq))⟩

/-- The other lifted shell does not meet the collar. -/
theorem collar_not_mem_other_shell (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    {k : Bool} (ne : k ≠ j) {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R)
    {t : ℝ} (ht : t ∈ Ioo (-η) η) {p : Q.Bridge} (hp : Q.phys p = Φ (v,t)) : p ∉ Shell k := by
  intro hk
  have hb := H.hb
  obtain ⟨q,hq,e,-⟩ := C.over_cap F i ν hs tube hv ht
  have outer : Φ (v,t) ∈ (O j).image := by
    rw [← e]
    apply buf j
    apply mem_cthickening_of_dist_le _ (F.boundaryMap q) _ _
      (show F.boundaryMap q ∈ capImage F i j from ⟨q,hq,rfl⟩)
    exact (F.toImmersedRegion.normalTube_dist outN q _).trans_le
      (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2])
  have other : Φ (v,t) ∈ (O k).image := hp ▸ hk.2.1
  have dj : Disjoint (O k).image (O j).image := by
    cases j <;> cases k <;> first | exact (ne rfl).elim | exact apart | exact apart.symm
  exact disjoint_left.mp dj other outer

variable {Dm : Set (Ambient d)}
  (P : SeamProfile F i ν hs tube j b c η R Φ Dm ((O j).image \ interior (D j).image))
include P

/-- **The lifted shell on the lifted collar.** A collar occurrence is in
the lifted shell exactly when its coordinates satisfy the profile of the
rounded shell. -/
theorem collar_mem_nativeEndShell_iff {v : normalHyperplane (capAxis i j)}
    (hv : v ∈ closedBall 0 R) {t : ℝ} (ht : t ∈ Ioo (-η) η) (hT : Φ (v,t) ∈ T) :
    Q.tubePoint ⟨Φ (v,t),hT⟩ ∈ Shell j ↔ smoothMax (c*b) (-t) (V (Φ (v,t))) ≤ 0 := by
  constructor
  · intro h
    exact (P.shell v hv t ht).mp h.2
  · intro h
    have pos : 0 ≤ t := by
      have := (le_smoothMax_left (mul_pos H.hc0 H.hb) (-t) (V (Φ (v,t)))).trans h
      linarith
    have raised := ((C.ends v hv t ht).mpr pos).2
    exact ⟨Or.inr ⟨⟨Φ (v,t),hT⟩,raised,rfl⟩,(P.shell v hv t ht).mpr h⟩

/-- The rounded middle on the lifted collar. -/
theorem collar_mem_middle_iff {v : normalHyperplane (capAxis i j)}
    (hv : v ∈ closedBall 0 R) {t : ℝ} (ht : t ∈ Ioo (-η) η) (hT : Φ (v,t) ∈ T) :
    Q.tubePoint ⟨Φ (v,t),hT⟩ ∈ Q.tubePoint '' (Subtype.val ⁻¹' Dm) ↔
      smoothMax (c*b) t (V (Φ (v,t))) ≤ 0 := by
  rw [← P.middle v hv t ht]
  constructor
  · rintro ⟨u,hu,eq⟩
    have same : u = ⟨Φ (v,t),hT⟩ := Q.tubePoint_injective eq
    rw [same] at hu
    exact hu
  · intro h
    exact ⟨⟨Φ (v,t),hT⟩,h,rfl⟩

/-- **The part of the lifted shell over the collar is the lift of the
profile set.** -/
theorem nativeEndShell_inter_collar (base : ↥T) :
    Shell j ∩ Q.phys ⁻¹' (Φ '' (closedBall 0 R ×ˢ Ioo (-η) η)) =
      tubeLift Q Φ base '' {p | p ∈ closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ Ioo (-η) η ∧
        smoothMax (c*b) (-p.2) (V (Φ p)) ≤ 0} := by
  ext p
  constructor
  · rintro ⟨hs',⟨v,t⟩,⟨hv,ht⟩,hp⟩
    obtain ⟨hT,rfl,-⟩ := collar_fiber F i ν hs tube H O I Q hρ small image nested apart C hη
      hv ht hp.symm
    exact ⟨(v,t),⟨⟨hv,ht⟩,(collar_mem_nativeEndShell_iff F i ν hs tube H O I Q D hρ small image
      nested apart C hη P hv ht hT).mp hs'⟩,tubeLift_of_mem hT⟩
  · rintro ⟨⟨v,t⟩,⟨⟨hv,ht⟩,prof⟩,rfl⟩
    obtain ⟨-,-,-,hT⟩ := C.over_cap F i ν hs tube hv ht
    rw [tubeLift_of_mem hT]
    exact ⟨(collar_mem_nativeEndShell_iff F i ν hs tube H O I Q D hρ small image nested apart
      C hη P hv ht hT).mpr prof,(v,t),⟨hv,ht⟩,rfl⟩

/-- A collar occurrence in neither rounded piece is in the open box of
half-height `c·b` across the cut and depth `c·b` at the wall. -/
theorem collar_gap {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) (hT : Φ (v,t) ∈ T)
    (hm : Q.tubePoint ⟨Φ (v,t),hT⟩ ∉ Q.tubePoint '' (Subtype.val ⁻¹' Dm))
    (hsh : Q.tubePoint ⟨Φ (v,t),hT⟩ ∉ Shell j) :
    |t| < c*b ∧ -(c*b) < V (Φ (v,t)) := by
  apply P.gap F i ν hs tube H C hv ht
  · exact fun h => hm ⟨⟨Φ (v,t),hT⟩,h,rfl⟩
  · intro h
    apply hsh
    exact (collar_mem_nativeEndShell_iff F i ν hs tube H O I Q D hρ small image nested apart
      C hη P hv ht hT).mpr ((P.shell v hv t ht).mp h)

include buf in
/-- **The rounded middle and the lifted shell meet exactly in the tube
occurrences of the flat face.** -/
theorem native_contact (hη0 : 0 < η)
    (sub : Dm ⊆ T ∩ centralCutRegion F i ν hs tube b) :
    Q.tubePoint '' (Subtype.val ⁻¹' Dm) ∩ Shell j =
      Q.tubePoint '' (Subtype.val ⁻¹' cutFace F i ν hs tube j b c) := by
  obtain ⟨pieces,-,-⟩ := three_material_cut_pieces F i ν hs tube H O I buf apart Q
  have h0 : (0:ℝ) ∈ Ioo (-η) η := ⟨by linarith,hη0⟩
  have face := P.contact_eq_cutFace F i ν hs tube H C hη0
  ext p
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,hsh⟩
    have inM : Q.tubePoint u ∈ midPiece := ⟨u,(sub hu).2,rfl⟩
    have both : Q.tubePoint u ∈ midPiece ∩ (endPiece ∩ Q.phys ⁻¹' (O j).image) :=
      ⟨inM,hsh.1,hsh.2.1⟩
    rw [(pieces j).2.2] at both
    obtain ⟨w,hw,eq⟩ := both
    have same : w = u := Q.tubePoint_injective eq
    rw [same] at hw
    have disk : u.val ∈ Φ '' (closedBall 0 R ×ˢ {0}) := by
      rw [C.cut_disk F i ν hs tube H hη0]
      exact hw
    obtain ⟨⟨v,t⟩,⟨hv,ht⟩,eqv⟩ := disk
    obtain rfl : t = 0 := ht
    refine ⟨u,?_,rfl⟩
    change u.val ∈ cutFace F i ν hs tube j b c
    rw [← face]
    exact ⟨⟨hu,hsh.2⟩,(v,0),⟨hv,h0⟩,eqv⟩
  · rintro ⟨u,hu,rfl⟩
    have hu' : u.val ∈ (Dm ∩ ((O j).image \ interior (D j).image)) ∩
        Φ '' (closedBall 0 R ×ˢ Ioo (-η) η) := by
      rw [face]
      exact hu
    obtain ⟨⟨hm,hsh⟩,⟨v,t⟩,⟨hv,ht⟩,eqv⟩ := hu'
    have zero : t = 0 := by
      have both : Φ (v,t) ∈ Dm ∧ Φ (v,t) ∈ (O j).image \ interior (D j).image := by
        rw [eqv]
        exact ⟨hm,hsh⟩
      exact ((P.contact_iff F i ν hs tube H C hv ht).mp both).1
    subst zero
    have raised : u.val ∈ ends := by
      rw [← eqv]
      exact ((C.ends v hv 0 h0).mpr le_rfl).2
    exact ⟨⟨u,hm,rfl⟩,Or.inr ⟨u,raised,rfl⟩,hsh⟩

end Collar

end Facts

/-- The disk of a parametrization of the rounded pieces has the tube
occurrences of the rounded middle as its range. -/
theorem RoundedMaterialParam.range_mid
    {A : ImmersedHalfSpaceAtlas.AtlasData Q.phys}
    {Dm : SmoothDiskEmbedding d} {g : Bool → RoundAnnulus.Source d → Ambient d}
    {mid : RoundBall.Source d → Q.Bridge} {ann : Bool → RoundAnnulus.Source d → Q.Bridge}
    (P : RoundedMaterialParam F i ν hs tube O I Q A Dm D g mid ann) :
    range mid = Q.tubePoint '' (Subtype.val ⁻¹' Dm.image) :=
  range_eq_of_tube_lift Q (fun x => image_subset_range _ _ (P.middle.occurrence x))
    P.middle.physical

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.isCompact_nativeEndShell,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeEndShell_disjoint,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeEndShell_sheets,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.phys_injOn_nativeEndShells,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeEndShell_embedded,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.range_eq_nativeEndShell,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RoundedMaterialParam.range_ann,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RoundedMaterialParam.range_mid,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.phys_image_nativeEndShell,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collar_fiber,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.phys_injOn_preimage_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.preimage_cutSlab_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.isOpen_lifted_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.tubeLift_image_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collar_not_mem_other_shell,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collar_mem_nativeEndShell_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collar_mem_middle_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeEndShell_inter_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collar_gap,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.native_contact] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.native_contact
