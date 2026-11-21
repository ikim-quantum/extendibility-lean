import ExtendibilityPaper.SectionNine.ReverseGeneralArmsDoubling
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph

/-! # The bridge of Proposition 9.12 for arbitrary arms

The data are those of the proposition. A smooth disk `K` is the filling
`BCDE`: its image is the closure of the support of the configuration
`(B,C,D,E)` and its interior is the support. A smooth disk `F` is the
outer ball `ABCDE`, and `K` lies in its interior, so the annulus `A` is
`F` with the open filling removed. Two smooth disks `G false`, `G true`
in the filling are the holes of the two arms: the first arm `A₁BC` is `F`
with the open disk `G false` removed and it consists of the closed annulus
`F \ support`, the closure of `B` and the core `C`; the second arm `A₂CD`
is `F` with the open disk `G true` removed and it consists of the closed
annulus, the closure of `D` and `C`. The core is closed and nonempty, and
the closures of `B` and of `D` are disjoint. No further relation between
the regions is assumed. In particular the outer ball is not round and the
holes and the core have no prescribed shape.

The two arms have the shape of the doubling, and near each core point one
of them is the core. The completed arms of the selected recipe of
Theorem 9.13 in a round outer ball are an instance of these data.

The bridge `W = A₁A₂BCD` is the double of the two arms along `C`. It is
built in ambient coordinates `Ψ` in which the outer ball is the round unit
ball: the sheet pair of the round ball with the two holes `Ψ⁻¹ (G k)` and
the core `Ψ⁻¹ C`, with its halfspace atlas, and the immersion `Ψ` after
the physical map of the pair. So the bridge is a compact smooth manifold
with boundary and a smooth immersion which is the inclusion on each arm.
The two arms cover it and share exactly the core. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseGeneralArms
open ExtendibilityPaper.Geometry SmoothHoledBall MicroRecipe
open ExtendibilityPaper.SectionNine.ReverseActualArmSource
variable {d : ℕ} [NeZero d]

/-- The arm data of Proposition 9.12: the outer ball `F`, the filling `K`
of the configuration `q`, and the holes `G false`, `G true` of the two
arms. -/
structure ArmData (F K : SmoothDiskEmbedding d) (G : Bool → SmoothDiskEmbedding d)
    (q : Configuration (Ambient d)) : Prop where
  filling : K.image = closure q.support
  filling_interior : interior K.image = q.support
  nested : K.image ⊆ interior F.image
  core_closed : IsClosed q.C
  core_nonempty : q.C.Nonempty
  apart : Disjoint (closure q.B) (closure q.D)
  hole : ∀ k, (G k).image ⊆ K.image
  first_arm : F.image \ interior (G false).image = (F.image \ q.support) ∪ closure q.B ∪ q.C
  second_arm : F.image \ interior (G true).image = (F.image \ q.support) ∪ closure q.D ∪ q.C

/-- The arm `k`: the outer ball with the open hole `k` removed. -/
def armSet (F : SmoothDiskEmbedding d) (G : Bool → SmoothDiskEmbedding d) (k : Bool) :
    Set (Ambient d) := F.image \ interior (G k).image

namespace ArmData
variable {F K : SmoothDiskEmbedding d} {G : Bool → SmoothDiskEmbedding d}
  {q : Configuration (Ambient d)} (D : ArmData F K G q)
include D

theorem open_support : IsOpen q.support := D.filling_interior ▸ isOpen_interior

omit D in
theorem core_support (q : Configuration (Ambient d)) : q.C ⊆ q.support :=
  fun _ hx => Or.inl (Or.inl (Or.inr hx))

theorem support_filling : q.support ⊆ K.image := D.filling ▸ subset_closure

theorem filling_outer : K.image ⊆ F.image := D.nested.trans interior_subset

theorem frontier_filling : frontier K.image = frontier q.support := by
  rw [D.open_support.frontier_eq, frontier, K.isClosed_image.closure_eq, D.filling_interior,
    D.filling]

theorem armSet_false : armSet F G false = (F.image \ q.support) ∪ closure q.B ∪ q.C :=
  D.first_arm

theorem armSet_true : armSet F G true = (F.image \ q.support) ∪ closure q.D ∪ q.C :=
  D.second_arm

/-- The two arms have the shape of the doubling. -/
theorem shape : Shape (armSet F G) q.C F.image q.support (closure q.B) (closure q.D) where
  sheet_false := D.armSet_false
  sheet_true := D.armSet_true
  sheet_sub := fun _ => sdiff_subset
  compact := fun _ => F.isCompact_image.diff isOpen_interior
  core_sub := core_support q
  lower_sub := closure_mono fun _ h => Or.inl (Or.inl (Or.inl h))
  upper_sub := closure_mono fun _ h => Or.inl (Or.inr h)
  closed_core := D.core_closed
  closed_lower := isClosed_closure
  closed_upper := isClosed_closure

theorem core_armSet (k : Bool) : q.C ⊆ armSet F G k := D.shape.core_sheet k

/-- The closures of the attaching regions and the core lie in the
filling. -/
theorem tube_filling : closure q.B ∪ q.C ∪ closure q.D ⊆ K.image := by
  have hB : closure q.B ⊆ K.image := by
    rw [D.filling]
    exact D.shape.lower_sub
  have hD : closure q.D ⊆ K.image := by
    rw [D.filling]
    exact D.shape.upper_sub
  rintro x ((h | h) | h)
  · exact hB h
  · exact D.support_filling (core_support q h)
  · exact hD h

/-- Near each core point one arm is the core. -/
theorem dominant {x : Ambient d} (hx : x ∈ q.C) : ∃ (i : Bool) (O : Set (Ambient d)),
    IsOpen O ∧ x ∈ O ∧ O ∩ armSet F G i ⊆ q.C := by
  have inSupp := core_support q hx
  by_cases hD : x ∈ closure q.D
  · have hB : x ∉ closure q.B := fun hB => disjoint_left.mp D.apart hB hD
    refine ⟨false,q.support ∩ (closure q.B)ᶜ,D.open_support.inter isClosed_closure.isOpen_compl,
      ⟨inSupp,hB⟩,?_⟩
    rintro y ⟨⟨ys,yB⟩,yarm⟩
    rw [D.armSet_false] at yarm
    rcases yarm with (out | inB) | inC
    · exact absurd ys out.2
    · exact absurd inB yB
    · exact inC
  · refine ⟨true,q.support ∩ (closure q.D)ᶜ,D.open_support.inter isClosed_closure.isOpen_compl,
      ⟨inSupp,hD⟩,?_⟩
    rintro y ⟨⟨ys,yD⟩,yarm⟩
    rw [D.armSet_true] at yarm
    rcases yarm with (out | inD) | inC
    · exact absurd ys out.2
    · exact absurd inD yD
    · exact inC

end ArmData

section Instance
open ReverseCompletedArm
variable (F₀ : SmoothDiskEmbedding d) (i : Fin d) {a δ : ℝ} {J Gu Gl K : SmoothDiskEmbedding d}
  {q : Configuration (Ambient d)}

/-- The completed arms of Theorem 9.13 in a round outer ball are arm data:
the first hole is `Gu`, the second is `Gl`, and the filling is any smooth
disk whose image is the closed support and whose interior is the
support. -/
theorem ArmData.of_completedArms (CA : CompletedArms F₀ i a δ J q Gu Gl) (hδ : 0 < δ)
    (hJ : J.image = q.C) {c : Ambient d} {L : ℝ} (hL : 0 < L)
    (big : closure q.support ⊆ ball c L) (imageK : K.image = closure q.support)
    (interiorK : interior K.image = q.support) :
    ArmData (SmoothDiskEmbedding.round c L hL) K (fun k => cond k Gl Gu) q where
  filling := imageK
  filling_interior := interiorK
  nested := by
    rw [SmoothDiskEmbedding.round_image, interior_closedBall _ hL.ne', imageK]
    exact big
  core_closed := hJ ▸ J.isClosed_image
  core_nonempty := hJ ▸ J.interior_image_nonempty.mono interior_subset
  apart := disjoint_left.mpr fun _ hB hD => closure_separated F₀ i CA hδ hB hD
  hole := fun k => by
    rw [imageK]
    cases k
    · exact CA.upper_hole
    · exact CA.lower_hole
  first_arm := by
    rw [SmoothDiskEmbedding.round_image]
    exact lower_sheet F₀ i CA big
  second_arm := by
    rw [SmoothDiskEmbedding.round_image]
    exact upper_sheet F₀ i CA big

end Instance

section Model
variable {F K : SmoothDiskEmbedding d} {G : Bool → SmoothDiskEmbedding d}
  {q : Configuration (Ambient d)}
  (Ψ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
  (hΨ : Ψ '' closedBall 0 1 = F.image) (D : ArmData F K G q)

/-- The hole `k` in the coordinates of the round outer ball. -/
def modelHole (G : Bool → SmoothDiskEmbedding d) (k : Bool) : SmoothDiskEmbedding d :=
  (G k).postcompose Ψ.symm

include hΨ in
theorem mem_outer_iff (x : Ambient d) : Ψ x ∈ F.image ↔ x ∈ closedBall (0 : Ambient d) 1 := by
  rw [← hΨ]
  exact Ψ.injective.mem_set_image

include hΨ in
theorem mem_outer_interior_iff (x : Ambient d) :
    Ψ x ∈ interior F.image ↔ x ∈ ball (0 : Ambient d) 1 := by
  have h := Ψ.toHomeomorph.image_interior (closedBall (0 : Ambient d) 1)
  rw [interior_closedBall _ one_ne_zero] at h
  have eq : interior F.image = Ψ '' ball (0 : Ambient d) 1 := by
    rw [← hΨ]
    exact h.symm
  rw [eq]
  exact Ψ.injective.mem_set_image

theorem mem_modelHole_iff (k : Bool) (x : Ambient d) :
    x ∈ (modelHole Ψ G k).image ↔ Ψ x ∈ (G k).image := by
  change x ∈ ((G k).postcompose Ψ.symm).image ↔ _
  rw [SmoothDiskEmbedding.postcompose_image]
  constructor
  · rintro ⟨g,hg,rfl⟩
    rwa [Ψ.apply_symm_apply]
  · intro h
    exact ⟨Ψ x,h,Ψ.symm_apply_apply x⟩

theorem mem_interior_modelHole_iff (k : Bool) (x : Ambient d) :
    x ∈ interior (modelHole Ψ G k).image ↔ Ψ x ∈ interior (G k).image := by
  have image : (modelHole Ψ G k).image = Ψ.symm '' (G k).image :=
    SmoothDiskEmbedding.postcompose_image _ _
  have h := Ψ.symm.toHomeomorph.image_interior (G k).image
  have eq : interior (modelHole Ψ G k).image = Ψ.symm '' interior (G k).image := by
    rw [image]
    exact h.symm
  rw [eq]
  constructor
  · rintro ⟨g,hg,rfl⟩
    rwa [Ψ.apply_symm_apply]
  · intro h
    exact ⟨Ψ x,h,Ψ.symm_apply_apply x⟩

include hΨ in
/-- The model arm is the arm in the coordinates of the round ball. -/
theorem mem_model_arm_iff (k : Bool) (x : Ambient d) :
    x ∈ closedBall (0 : Ambient d) 1 \ interior (modelHole Ψ G k).image ↔ Ψ x ∈ armSet F G k := by
  change (x ∈ closedBall (0 : Ambient d) 1 ∧ x ∉ interior (modelHole Ψ G k).image) ↔
    (Ψ x ∈ F.image ∧ Ψ x ∉ interior (G k).image)
  rw [mem_outer_iff Ψ hΨ, mem_interior_modelHole_iff]

/-- The sheet pair of the bridge in the coordinates of the round outer
ball. -/
def pair : SheetPair d :=
  ofDisks 0 1 one_pos (modelHole Ψ G)
    (fun k x hx => by
      have inG := (mem_modelHole_iff Ψ k x).mp hx
      exact (mem_outer_interior_iff Ψ hΨ x).mp (D.nested (D.hole k inG)))
    (Ψ ⁻¹' q.C) (D.core_closed.preimage Ψ.continuous)
    (by
      obtain ⟨c,hc⟩ := D.core_nonempty
      exact ⟨Ψ.symm c,show Ψ (Ψ.symm c) ∈ q.C by rwa [Ψ.apply_symm_apply]⟩)
    (fun k x hx => (mem_model_arm_iff Ψ hΨ k x).mpr (D.core_armSet k hx))
    (fun x hx => by
      obtain ⟨i,O,openO,xO,sub⟩ := D.dominant hx
      refine ⟨i,Ψ ⁻¹' O,openO.preimage Ψ.continuous,xO,?_⟩
      rintro y ⟨yO,yarm⟩
      exact sub ⟨yO,(mem_model_arm_iff Ψ hΨ i y).mp yarm⟩)

theorem pair_core : (pair Ψ hΨ D).core = Ψ ⁻¹' q.C := rfl

theorem pair_sheet (k : Bool) : (pair Ψ hΨ D).sheet k =
    closedBall (0 : Ambient d) 1 \ interior (modelHole Ψ G k).image :=
  literalRegion_diskFunction (modelHole Ψ G k) 0 1

theorem mem_pair_sheet_iff (k : Bool) (x : Ambient d) :
    x ∈ (pair Ψ hΨ D).sheet k ↔ Ψ x ∈ armSet F G k := by
  rw [pair_sheet]
  exact mem_model_arm_iff Ψ hΨ k x

/-- The bridge: the physical map of the pair followed by the ambient
coordinates of the outer ball. -/
def bridge :
    letI := (pair Ψ hΨ D).atlas.chartedSpace
    letI := (pair Ψ hΨ D).atlas.boundaryChartedSpace
    ImmersedRegion d (pair Ψ hΨ D).Source (pair Ψ hΨ D).atlas.Boundary := by
  let := (pair Ψ hΨ D).atlas.chartedSpace
  let := (pair Ψ hΨ D).atlas.boundaryChartedSpace
  exact (pair Ψ hΨ D).region.postcompose Ψ

theorem bridge_map (p : (pair Ψ hΨ D).Source) :
    letI := (pair Ψ hΨ D).atlas.chartedSpace
    letI := (pair Ψ hΨ D).atlas.boundaryChartedSpace
    (bridge Ψ hΨ D).map p = Ψ ((pair Ψ hΨ D).physical p) := rfl

/-- The bridge is the double of the two arms along the core. -/
def doubling : Doubling (armSet F G) q.C (pair Ψ hΨ D).Source where
  phys p := Ψ ((pair Ψ hΨ D).physical p)
  emb k x := (pair Ψ hΨ D).embed k
    ⟨Ψ.symm x.val,(mem_pair_sheet_iff Ψ hΨ D k _).mpr (by rw [Ψ.apply_symm_apply]; exact x.property)⟩
  continuous_phys := Ψ.continuous.comp (pair Ψ hΨ D).continuous_physical
  continuous_emb k := ((pair Ψ hΨ D).continuous_embed k).comp
    ((Ψ.symm.continuous.comp continuous_subtype_val).subtype_mk _)
  phys_emb k x := Ψ.apply_symm_apply x.val
  emb_eq_iff := by
    intro i j x y
    rw [(pair Ψ hΨ D).embed_eq_iff]
    change (Ψ.symm x.val = Ψ.symm y.val ∧ (i = j ∨ Ψ (Ψ.symm x.val) ∈ q.C)) ↔ _
    rw [Ψ.apply_symm_apply]
    constructor
    · rintro ⟨h,r⟩
      exact ⟨Ψ.symm.injective h,r⟩
    · rintro ⟨h,r⟩
      exact ⟨congrArg Ψ.symm h,r⟩
  exists_emb p := by
    obtain ⟨k,x,rfl⟩ := (pair Ψ hΨ D).exists_embed p
    refine ⟨k,⟨Ψ x.val,(mem_pair_sheet_iff Ψ hΨ D k x.val).mp x.property⟩,?_⟩
    exact congrArg ((pair Ψ hΨ D).embed k) (Subtype.ext (Ψ.symm_apply_apply x.val))

theorem doubling_phys (p : (pair Ψ hΨ D).Source) :
    (doubling Ψ hΨ D).phys p = Ψ ((pair Ψ hΨ D).physical p) := rfl

/-- The immersion of the bridge is the inclusion on each arm. -/
theorem bridge_emb (k : Bool) (x : armSet F G k) :
    letI := (pair Ψ hΨ D).atlas.chartedSpace
    letI := (pair Ψ hΨ D).atlas.boundaryChartedSpace
    (bridge Ψ hΨ D).map ((doubling Ψ hΨ D).emb k x) = x.val :=
  (doubling Ψ hΨ D).phys_emb k x

/-- The two arms of the bridge share exactly the core. -/
theorem arms_inter : range ((doubling Ψ hΨ D).emb false) ∩ range ((doubling Ψ hΨ D).emb true) =
    (doubling Ψ hΨ D).phys ⁻¹' q.C :=
  (doubling Ψ hΨ D).range_emb_inter D.core_armSet

end Model

end ExtendibilityPaper.SectionNine.ReverseGeneralArms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseGeneralArms.ArmData.shape,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.ArmData.dominant,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.ArmData.of_completedArms,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.ArmData.tube_filling,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.pair,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.bridge,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.doubling,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.arms_inter] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseGeneralArms.doubling
