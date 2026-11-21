import ExtendibilityPaper.SectionNine.ReverseActualArmSourceCompleted
import ExtendibilityPaper.SectionNine.BridgeStandardHandleEnds
import ExtendibilityPaper.Geometry.SmoothDiskSmoothOuterMotion
import ExtendibilityPaper.Geometry.SmoothDiskOpenNeighborhood

/-! Marks and material identities on the doubled source of the actual arms.

The closed support of the completed arms is a smooth disk: the outward
parallel disk of the tame reference disk at the thickness of the recipe.
Its image is the closure of the support and its interior is the support.

Round parametrizations of the three shells are packaged as `ArmAnnuli`:
the annulus between the outer ball and the support, and the two readout
arms between the outer ball and each hole. Their existence follows from
`exists_shell_annulus`. Tameness is not part of the package.

Each parametrization is lifted to the doubled source through the sheet
maps. The lifts are the continuous marks of the two annuli and of the two
readout arms. Their ranges, outer and inner faces, the rim identity and the
gluing identities with the tube pieces are derived here in the form used by
Proposition 9.12. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseActualArmSource
open ExtendibilityPaper.Geometry SmoothHoledBall MicroRecipe ReverseCompletedArm BridgeSpine
variable {d : ℕ} [NeZero d]

/-- A round annulus as an immersed region. -/
abbrev Ann (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)

section Disk
variable (F : SmoothDiskEmbedding d) (i : Fin d) {a δ : ℝ} {J Gu Gl : SmoothDiskEmbedding d}
  {q : Configuration (Ambient d)} (CA : CompletedArms F i a δ J q Gu Gl) (ha : 0<a)

include CA ha in
/-- The closed support is the image of a smooth disk whose interior is the
support. The disk is the outward parallel disk of the reference disk. -/
theorem exists_support_disk {R₀ : ℝ} (tame : F.IsTameBoundary R₀) (h4 : 4*a≤R₀) :
    ∃ K : SmoothDiskEmbedding d, K.image=closure q.support ∧ interior K.image=q.support := by
  obtain ⟨hR₀,normal,curv,tube⟩ := tame
  have abs4 : |a|≤R₀/4 := by rw [abs_of_pos ha]; linarith
  have supp : q.support=thickening a F.image := by
    rw [CA.support,F.configuration_support_eq_thickening i ha]
  have image := F.smoothOuterDisk_image normal hR₀ tube a abs4 curv ha.le
  refine ⟨F.smoothOuterDisk normal hR₀ tube a abs4 curv,?_,?_⟩
  · rw [image,supp,closure_thickening ha]
  · rw [image,supp]
    exact F.interior_cthickening_image normal tube ha (by linarith)

end Disk

/-- Round parametrizations of the three shells of the reverse bridge: the
annulus between the outer ball and the support, and the two readout arms
between the outer ball and each hole. The arm `false` has the hole `Gu`
and the arm `true` has the hole `Gl`. -/
structure ArmAnnuli (c : Ambient d) (L : ℝ) (q : Configuration (Ambient d))
    (Gu Gl : SmoothDiskEmbedding d) where
  shell : Ann d
  arm : Bool → Ann d
  shell_boundary : shell.boundary=RoundAnnulus.boundary d
  arm_boundary : ∀ k, (arm k).boundary=RoundAnnulus.boundary d
  shell_injective : Injective shell.map
  arm_injective : ∀ k, Injective (arm k).map
  shell_range : range shell.map=closedBall c L \ q.support
  shell_outer : range (fun n : RoundBall.Boundary d => shell.map (n,1))=sphere c L
  shell_inner : range (fun n : RoundBall.Boundary d => shell.map (n,0))=frontier q.support
  arm_range : ∀ k, range (arm k).map=closedBall c L \ interior (cond k Gl Gu).image
  arm_outer : ∀ k, range (fun n : RoundBall.Boundary d => (arm k).map (n,1))=sphere c L

/-- The same round parametrization with the standard boundary of the
round annulus. -/
def withRoundBoundary (T : Ann d) : Ann d where
  boundary := RoundAnnulus.boundary d
  map := T.map
  differential_injective := T.differential_injective

section Arms
variable (F : SmoothDiskEmbedding d) (i : Fin d) {a δ : ℝ} {J Gu Gl : SmoothDiskEmbedding d}
  {q : Configuration (Ambient d)} (CA : CompletedArms F i a δ J q Gu Gl)
  (ha : 0<a) (hδ : 0<δ) (hJ : J.image=q.C) {c : Ambient d} {L : ℝ} (hL : 0<L)
  (big : closure q.support ⊆ ball c L)

include CA ha hL big in
/-- The three shells have round parametrizations. -/
theorem exists_armAnnuli {R₀ : ℝ} (tame : F.IsTameBoundary R₀) (h4 : 4*a≤R₀) :
    Nonempty (ArmAnnuli c L q Gu Gl) := by
  obtain ⟨K,imageK,interiorK⟩ := exists_support_disk F i CA ha tame h4
  let O : SmoothDiskEmbedding d := SmoothDiskEmbedding.round c L hL
  have imageO : O.image=closedBall c L := SmoothDiskEmbedding.round_image c L hL
  have intO : interior O.image=ball c L := by rw [imageO,interior_closedBall _ hL.ne']
  have nestedK : K.image ⊆ interior O.image := by rw [imageK,intO]; exact big
  have nested (k : Bool) : (cond k Gl Gu).image ⊆ interior O.image := by
    rw [intO]
    cases k
    · exact CA.upper_hole.trans big
    · exact CA.lower_hole.trans big
  have frontierO : frontier O.image=sphere c L := by rw [imageO,frontier_closedBall _ hL.ne']
  have openS : IsOpen q.support := isOpen_support F i CA ha
  refine ⟨{ shell := withRoundBoundary (shellAnnulus O K nestedK)
            arm := fun k => withRoundBoundary (shellAnnulus O (cond k Gl Gu) (nested k))
            shell_boundary := rfl
            arm_boundary := fun _ => rfl
            shell_injective := shellAnnulus_injective O K nestedK
            arm_injective := fun k => shellAnnulus_injective O (cond k Gl Gu) (nested k)
            shell_range := ?_
            shell_outer := ?_
            shell_inner := ?_
            arm_range := ?_
            arm_outer := ?_ }⟩
  · change range (shellAnnulus O K nestedK).map=_
    rw [shellAnnulus_range,imageO,interiorK]
  · change range (fun n : RoundBall.Boundary d => (shellAnnulus O K nestedK).map (n,1))=_
    rw [shellAnnulus_outer,frontierO]
  · change range (fun n : RoundBall.Boundary d => (shellAnnulus O K nestedK).map (n,0))=_
    rw [shellAnnulus_inner,openS.frontier_eq,frontier,K.isClosed_image.closure_eq,interiorK,imageK]
  · intro k
    change range (shellAnnulus O (cond k Gl Gu) (nested k)).map=_
    rw [shellAnnulus_range,imageO]
  · intro k
    change range (fun n : RoundBall.Boundary d =>
      (shellAnnulus O (cond k Gl Gu) (nested k)).map (n,1))=_
    rw [shellAnnulus_outer,frontierO]

local notation "P" => armPair F i CA ha hδ hJ hL big

/-- The lift of a round parametrization with values in the sheet `k`. -/
def sheetMark (k : Bool) (T : Ann d) (sub : range T.map ⊆ (P).sheet k) :
    C(RoundAnnulus.Source d,(P).Source) :=
  ⟨fun z => (P).embed k ⟨T.map z,sub ⟨z,rfl⟩⟩,
    ((P).continuous_embed k).comp (T.map.contMDiff.continuous.subtype_mk _)⟩

theorem sheetMark_physical (k : Bool) (T : Ann d) (sub : range T.map ⊆ (P).sheet k)
    (z : RoundAnnulus.Source d) :
    (P).physical (sheetMark F i CA ha hδ hJ hL big k T sub z)=T.map z := rfl

theorem range_sheetMark (k : Bool) (T : Ann d) (sub : range T.map ⊆ (P).sheet k) :
    range (sheetMark F i CA ha hδ hJ hL big k T sub)=(P).embed k '' {x | x.val ∈ range T.map} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨⟨T.map z,sub ⟨z,rfl⟩⟩,⟨z,rfl⟩,rfl⟩
  · rintro ⟨x,⟨z,hz⟩,rfl⟩
    exact ⟨z,congrArg ((P).embed k) (Subtype.ext hz)⟩

theorem range_sheetMark_outer (k : Bool) (T : Ann d) (sub : range T.map ⊆ (P).sheet k) :
    range (fun n : RoundBall.Boundary d => sheetMark F i CA ha hδ hJ hL big k T sub (n,1))=
      (P).embed k '' {x | x.val ∈ range (fun n : RoundBall.Boundary d => T.map (n,1))} := by
  ext p
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨⟨T.map (n,1),sub ⟨(n,1),rfl⟩⟩,⟨n,rfl⟩,rfl⟩
  · rintro ⟨x,⟨n,hn⟩,rfl⟩
    exact ⟨n,congrArg ((P).embed k) (Subtype.ext hn)⟩

theorem range_sheetMark_inner (k : Bool) (T : Ann d) (sub : range T.map ⊆ (P).sheet k) :
    range (fun n : RoundBall.Boundary d => sheetMark F i CA ha hδ hJ hL big k T sub (n,0))=
      (P).embed k '' {x | x.val ∈ range (fun n : RoundBall.Boundary d => T.map (n,0))} := by
  ext p
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨⟨T.map (n,0),sub ⟨(n,0),rfl⟩⟩,⟨n,rfl⟩,rfl⟩
  · rintro ⟨x,⟨n,hn⟩,rfl⟩
    exact ⟨n,congrArg ((P).embed k) (Subtype.ext hn)⟩

variable (X : ArmAnnuli c L q Gu Gl)

theorem shell_subset_sheet (k : Bool) : range X.shell.map ⊆ (P).sheet k := by
  rw [X.shell_range]
  intro z hz
  cases k
  · rw [(armPair_sheet_false F i CA ha hδ hJ hL big).2]
    exact Or.inl (Or.inl hz)
  · rw [(armPair_sheet_true F i CA ha hδ hJ hL big).2]
    exact Or.inl (Or.inl hz)

theorem arm_eq_sheet (k : Bool) : range (X.arm k).map=(P).sheet k := by
  rw [X.arm_range k]
  cases k
  · exact (armPair_sheet_false F i CA ha hδ hJ hL big).1.symm
  · exact (armPair_sheet_true F i CA ha hδ hJ hL big).1.symm

/-- The mark of the annulus on the sheet `k`. -/
def annulusMark (k : Bool) : C(RoundAnnulus.Source d,(P).Source) :=
  sheetMark F i CA ha hδ hJ hL big k X.shell (shell_subset_sheet F i CA ha hδ hJ hL big X k)

/-- The mark of the readout arm on the sheet `k`. -/
def armMark (k : Bool) : C(RoundAnnulus.Source d,(P).Source) :=
  sheetMark F i CA ha hδ hJ hL big k (X.arm k) (arm_eq_sheet F i CA ha hδ hJ hL big X k).subset

theorem annulusMark_physical (k : Bool) (z : RoundAnnulus.Source d) :
    (P).physical (annulusMark F i CA ha hδ hJ hL big X k z)=X.shell.map z := rfl

theorem armMark_physical (k : Bool) (z : RoundAnnulus.Source d) :
    (P).physical (armMark F i CA ha hδ hJ hL big X k z)=(X.arm k).map z := rfl

/-- The annulus mark fills the copy of the annulus on its sheet. -/
theorem range_annulusMark (k : Bool) :
    range (annulusMark F i CA ha hδ hJ hL big X k)=annulusPiece F i CA ha hδ hJ hL big k := by
  rw [annulusMark,range_sheetMark,X.shell_range]
  apply congrArg (fun S => (P).embed k '' S)
  ext x
  constructor
  · exact fun h => h.2
  · intro h
    have mem := x.property
    refine ⟨?_,h⟩
    cases k
    · exact ((armPair_sheet_false F i CA ha hδ hJ hL big).1.subset mem).1
    · exact ((armPair_sheet_true F i CA ha hδ hJ hL big).1.subset mem).1

/-- The arm mark fills its whole sheet. -/
theorem range_armMark (k : Bool) :
    range (armMark F i CA ha hδ hJ hL big X k)=range ((P).embed k) := by
  rw [armMark,range_sheetMark,arm_eq_sheet F i CA ha hδ hJ hL big X k]
  ext p
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,x.property,rfl⟩

/-- The annulus mark and the arm mark of a sheet have the same outer
face. -/
theorem rim_marks (k : Bool) :
    range (fun n : RoundBall.Boundary d => annulusMark F i CA ha hδ hJ hL big X k (n,1))=
      range (fun n : RoundBall.Boundary d => armMark F i CA ha hδ hJ hL big X k (n,1)) := by
  rw [annulusMark,armMark,range_sheetMark_outer,range_sheetMark_outer,X.shell_outer,X.arm_outer k]

/-- The first readout arm is its annulus, the closure of `B` and the
core. -/
theorem left_marks : range (armMark F i CA ha hδ hJ hL big X false)=
    range (annulusMark F i CA ha hδ hJ hL big X false) ∪
      (lowerPiece F i CA ha hδ hJ hL big ∪ corePiece F i CA ha hδ hJ hL big) := by
  rw [range_armMark,range_annulusMark,range_embed_false]

/-- The second readout arm is its annulus, the core and the closure of
`D`. -/
theorem right_marks : range (armMark F i CA ha hδ hJ hL big X true)=
    range (annulusMark F i CA ha hδ hJ hL big X true) ∪
      (corePiece F i CA ha hδ hJ hL big ∪ upperPiece F i CA ha hδ hJ hL big) := by
  rw [range_armMark,range_annulusMark,range_embed_true]

/-- The first annulus meets the tube only on its inner face, inside the
closure of `B`. -/
theorem glue_left : range (annulusMark F i CA ha hδ hJ hL big X false) ∩
    (lowerPiece F i CA ha hδ hJ hL big ∪ corePiece F i CA ha hδ hJ hL big ∪
      upperPiece F i CA ha hδ hJ hL big) ⊆
    range (fun n : RoundBall.Boundary d => annulusMark F i CA ha hδ hJ hL big X false (n,0)) ∩
      lowerPiece F i CA ha hδ hJ hL big := by
  rw [range_annulusMark]
  refine (annulusPiece_false_inter F i CA ha hδ hJ hL big).trans ?_
  rw [annulusMark,range_sheetMark_inner,X.shell_inner]

/-- The second annulus meets the tube only on its inner face, inside the
closure of `D`. -/
theorem glue_right : range (annulusMark F i CA ha hδ hJ hL big X true) ∩
    (lowerPiece F i CA ha hδ hJ hL big ∪ corePiece F i CA ha hδ hJ hL big ∪
      upperPiece F i CA ha hδ hJ hL big) ⊆
    range (fun n : RoundBall.Boundary d => annulusMark F i CA ha hδ hJ hL big X true (n,0)) ∩
      upperPiece F i CA ha hδ hJ hL big := by
  rw [range_annulusMark]
  refine (annulusPiece_true_inter F i CA ha hδ hJ hL big).trans ?_
  rw [annulusMark,range_sheetMark_inner,X.shell_inner]

/-- The two annulus marks have disjoint ranges. -/
theorem marks_apart : Disjoint (range (annulusMark F i CA ha hδ hJ hL big X false))
    (range (annulusMark F i CA ha hδ hJ hL big X true)) := by
  rw [range_annulusMark,range_annulusMark]
  exact annulusPiece_disjoint F i CA ha hδ hJ hL big

/-- The two annulus marks and the tube cover the source. -/
theorem marks_cover (p : (P).Source) : p ∈ range (annulusMark F i CA ha hδ hJ hL big X false) ∨
    p ∈ range (annulusMark F i CA ha hδ hJ hL big X true) ∨
    p ∈ lowerPiece F i CA ha hδ hJ hL big ∪ corePiece F i CA ha hδ hJ hL big ∪
      upperPiece F i CA ha hδ hJ hL big := by
  rw [range_annulusMark,range_annulusMark]
  exact source_cover F i CA ha hδ hJ hL big p

/-- The physical image of the closure of `B` on the first sheet. -/
theorem physical_lowerPiece :
    (P).physical '' lowerPiece F i CA ha hδ hJ hL big=closure q.B := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact hx
  · intro z hz
    have mem : z ∈ (P).sheet false := by
      rw [(armPair_sheet_false F i CA ha hδ hJ hL big).2]
      exact Or.inl (Or.inr hz)
    exact ⟨(P).embed false ⟨z,mem⟩,⟨⟨z,mem⟩,hz,rfl⟩,rfl⟩

/-- The physical image of the closure of `D` on the second sheet. -/
theorem physical_upperPiece :
    (P).physical '' upperPiece F i CA ha hδ hJ hL big=closure q.D := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact hx
  · intro z hz
    have mem : z ∈ (P).sheet true := by
      rw [(armPair_sheet_true F i CA ha hδ hJ hL big).2]
      exact Or.inl (Or.inr hz)
    exact ⟨(P).embed true ⟨z,mem⟩,⟨⟨z,mem⟩,hz,rfl⟩,rfl⟩

/-- The physical image of the core. -/
theorem physical_corePiece : (P).physical '' corePiece F i CA ha hδ hJ hL big=q.C := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact hp
  · intro z hz
    have mem : z ∈ (P).sheet false := (P).core_sheet false hz
    exact ⟨(P).embed false ⟨z,mem⟩,hz,rfl⟩

end Arms
end ExtendibilityPaper.SectionNine.ReverseActualArmSource

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseActualArmSource.exists_support_disk,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.exists_armAnnuli,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.range_annulusMark,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.range_armMark,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.rim_marks,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.left_marks,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.right_marks,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.glue_left,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.glue_right,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.marks_apart,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.marks_cover,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.physical_lowerPiece,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.physical_upperPiece,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.physical_corePiece] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseActualArmSource.exists_armAnnuli
