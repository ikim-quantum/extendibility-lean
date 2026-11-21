import ExtendibilityPaper.SectionNine.ReverseArmSourceCutArm
import ExtendibilityPaper.SectionNine.ReverseActualArmSourceCompleted

/-! # The doubled source cut into two full shells and a tube

The doubled source of two holed sheets joined on a round core is cut along
the faces of the two enlarged holes. The annular piece of a sheet is the
part of that sheet off its enlarged open hole. The tube is the rest of the
source.

Each annular piece is compact, the immersion is injective on it, and its
image is the whole shell between the outer ball and the enlarged hole,
which is a smoothly embedded disk in the open outer ball. The two annular
pieces are disjoint in the source, although their images overlap. The tube
is open, lies over the core, and the immersion maps it injectively onto
the part of the core off both material sets.

For the two completed arms the material sets are the two cut balls of the
round core, below the height `-c` and above the height `c`. The tube is
then the part of the core between the two rounded cuts. These are the
pieces, the shell identities and the covering of a handle presentation of
the source, together with the collar chart of each marked face. The
cylinder coordinate of the tube is not constructed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.Geometry RoundBall MicroRecipe ReverseParallelCore ReverseCompletedArm
open ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness
open ExtendibilityPaper.SectionNine.ReverseActualArmSource

section Source
variable {d : ℕ} [NeZero d]

/-- Two sheets with smooth holes joined on a round core, together with the
enlargement of each hole by the part of the core off a material set. The
two material sets are disjoint. -/
structure SourceCut (P : SheetPair d) (G I : Bool → SmoothDiskEmbedding d)
    (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (M : Bool → Set (Ambient d)) :
    Prop where
  sheet : ∀ k, P.sheet k = closedBall P.center P.radius \ interior (G k).image
  core : Θ '' closedBall 0 1 = P.core
  coreInside : P.core ⊆ ball P.center P.radius
  holeInside : ∀ k, (G k).image ⊆ ball P.center P.radius
  hole : ∀ k, CutHole (G k) (I k) Θ (M k)
  material : ∀ k, M k ⊆ closedBall 0 1
  apart : Disjoint (M false) (M true)

/-- The annular piece of the sheet `k`: the sheet off the enlarged open
hole. -/
def annulus (P : SheetPair d) (I : Bool → SmoothDiskEmbedding d) (k : Bool) : Set P.Source :=
  P.embed k '' {x | x.val ∉ interior (I k).image}

/-- The tube: the source off both annular pieces. -/
def tube (P : SheetPair d) (I : Bool → SmoothDiskEmbedding d) : Set P.Source :=
  (annulus P I false ∪ annulus P I true)ᶜ

variable {P : SheetPair d} {G I : Bool → SmoothDiskEmbedding d}
  {Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞} {M : Bool → Set (Ambient d)}

theorem isCompact_annulus (P : SheetPair d) (I : Bool → SmoothDiskEmbedding d) (k : Bool) :
    IsCompact (annulus P I k) := by
  have closed : IsClosed {x : P.sheet k | x.val ∉ interior (I k).image} :=
    isOpen_interior.isClosed_compl.preimage continuous_subtype_val
  exact closed.isCompact.image (P.continuous_embed k)

/-- The immersion is injective on each annular piece. -/
theorem injOn_annulus (P : SheetPair d) (I : Bool → SmoothDiskEmbedding d) (k : Bool) :
    InjOn P.physical (annulus P I k) := by
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ eq
  exact congrArg (P.embed k) (Subtype.ext eq)

theorem isOpen_tube (P : SheetPair d) (I : Bool → SmoothDiskEmbedding d) : IsOpen (tube P I) :=
  ((isCompact_annulus P I false).isClosed.union (isCompact_annulus P I true).isClosed).isOpen_compl

/-- The pieces cover the source. -/
theorem annulus_or_tube (P : SheetPair d) (I : Bool → SmoothDiskEmbedding d) (p : P.Source) :
    (∃ k, p ∈ annulus P I k) ∨ p ∈ tube P I := by
  by_cases h : p ∈ annulus P I false ∪ annulus P I true
  · rcases h with h | h
    · exact Or.inl ⟨false,h⟩
    · exact Or.inl ⟨true,h⟩
  · exact Or.inr h

namespace SourceCut
variable (S : SourceCut P G I Θ M)
include S

/-- The enlarged hole lies in the open outer ball. -/
theorem nested (k : Bool) : (I k).image ⊆ interior (closedBall P.center P.radius) := by
  rw [interior_closedBall _ P.radius_pos.ne']
  intro x hx
  rcases (S.hole k).inCore hx with h | h
  · exact S.holeInside k h
  · rw [S.core] at h
    exact S.coreInside h

/-- The image of an annular piece is the whole shell between the outer
ball and the enlarged hole. -/
theorem physical_image_annulus (k : Bool) :
    P.physical '' annulus P I k = closedBall P.center P.radius \ interior (I k).image := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have mem := (S.sheet k).subset x.property
    exact ⟨mem.1,hx⟩
  · rintro z ⟨hz,hI⟩
    have mem : z ∈ P.sheet k := by
      rw [S.sheet k]
      exact ⟨hz,fun h => hI (interior_mono (S.hole k).sub h)⟩
    exact ⟨P.embed k ⟨z,mem⟩,⟨⟨z,mem⟩,hI,rfl⟩,rfl⟩

/-- A point of a sheet in the enlarged open hole lies in the core, off the
material set of that sheet. -/
theorem exists_core_of_interior {k : Bool} (x : P.sheet k) (hx : x.val ∈ interior (I k).image) :
    ∃ b ∈ closedBall (0 : Ambient d) 1, b ∉ M k ∧ Θ b = x.val := by
  have inCore : x.val ∈ Θ '' closedBall 0 1 := by
    by_contra h
    have hG := ((S.hole k).off x.val h).mp hx
    have mem := (S.sheet k).subset x.property
    exact mem.2 hG
  obtain ⟨b,hb,eq⟩ := inCore
  refine ⟨b,hb,fun hM => ?_,eq⟩
  exact disjoint_left.mp (S.hole k).kept hx ⟨b,hM,eq⟩

/-- A core point over the material set of the sheet `k` belongs to the
annular piece of that sheet. -/
theorem mem_annulus_of_material {k : Bool} {b : Ambient d} (hb : b ∈ M k) {p : P.Source}
    (hp : P.physical p = Θ b) : p ∈ annulus P I k := by
  have inCore : Θ b ∈ P.core := by
    rw [← S.core]
    exact ⟨b,S.material k hb,rfl⟩
  have notInt : Θ b ∉ interior (I k).image := fun h =>
    disjoint_left.mp (S.hole k).kept h ⟨b,hb,rfl⟩
  refine ⟨⟨Θ b,P.core_sheet k inCore⟩,notInt,?_⟩
  obtain ⟨j,x,rfl⟩ := P.exists_embed p
  have val : x.val = Θ b := hp
  exact (P.embed_eq_iff (i := k) (j := j) ⟨Θ b,P.core_sheet k inCore⟩ x).mpr
    ⟨val.symm,Or.inr inCore⟩

/-- The tube is the part of the source over the core off both material
sets. -/
theorem mem_tube_iff (p : P.Source) :
    p ∈ tube P I ↔ ∃ b ∈ closedBall (0 : Ambient d) 1, b ∉ M false ∧ b ∉ M true ∧
      P.physical p = Θ b := by
  constructor
  · intro hp
    have notAnn (k : Bool) : p ∉ annulus P I k := fun h =>
      hp (by cases k; exact Or.inl h; exact Or.inr h)
    obtain ⟨k,x,rfl⟩ := P.exists_embed p
    have inInt : x.val ∈ interior (I k).image := by
      by_contra h
      exact notAnn k ⟨x,h,rfl⟩
    obtain ⟨b,hb,hbM,eq⟩ := S.exists_core_of_interior x inInt
    have other (j : Bool) : b ∉ M j := fun hj =>
      notAnn j (S.mem_annulus_of_material hj (p := P.embed k x) eq.symm)
    exact ⟨b,hb,other false,other true,eq.symm⟩
  · rintro ⟨b,hb,hf,ht,eq⟩
    have removed (k : Bool) (hk : b ∉ M k) : Θ b ∈ interior (I k).image :=
      (S.hole k).removed ⟨b,⟨hb,hk⟩,rfl⟩
    rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · apply hx
      have val : x.val = Θ b := eq
      rw [val]
      exact removed false hf
    · apply hx
      have val : x.val = Θ b := eq
      rw [val]
      exact removed true ht

/-- The two annular pieces are disjoint in the source. -/
theorem annulus_disjoint : Disjoint (annulus P I false) (annulus P I true) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  obtain ⟨vals,same | inCore⟩ := (P.embed_eq_iff x y).mp eq.symm
  · exact absurd same (by decide)
  · rw [← S.core] at inCore
    obtain ⟨b,hb,eqb⟩ := inCore
    have hf : b ∈ M false := by
      by_contra h
      apply hx
      have mem := (S.hole false).removed ⟨b,⟨hb,h⟩,rfl⟩
      rwa [eqb] at mem
    have ht : b ∈ M true := by
      by_contra h
      apply hy
      have mem := (S.hole true).removed ⟨b,⟨hb,h⟩,rfl⟩
      rwa [eqb, vals] at mem
    exact disjoint_left.mp S.apart hf ht

/-- The tube lies over the core. -/
theorem tube_subset_core : tube P I ⊆ P.physical ⁻¹' P.core := by
  intro p hp
  obtain ⟨b,hb,_,_,eq⟩ := (S.mem_tube_iff p).mp hp
  change P.physical p ∈ P.core
  rw [eq, ← S.core]
  exact ⟨b,hb,rfl⟩

/-- The image of the tube is the part of the core off both material
sets. -/
theorem physical_image_tube :
    P.physical '' tube P I = Θ '' (closedBall 0 1 \ (M false ∪ M true)) := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨b,hb,hf,ht,eq⟩ := (S.mem_tube_iff p).mp hp
    exact ⟨b,⟨hb,fun h => h.elim hf ht⟩,eq.symm⟩
  · rintro _ ⟨b,⟨hb,hM⟩,rfl⟩
    have inCore : Θ b ∈ P.core := by
      rw [← S.core]
      exact ⟨b,hb,rfl⟩
    refine ⟨P.embed false ⟨Θ b,P.core_sheet false inCore⟩,?_,rfl⟩
    exact (S.mem_tube_iff _).mpr ⟨b,hb,fun h => hM (Or.inl h),fun h => hM (Or.inr h),rfl⟩

/-- The immersion is injective on the tube. -/
theorem injOn_tube : InjOn P.physical (tube P I) := by
  intro p hp p' hp' eq
  have inCore : P.physical p ∈ P.core := S.tube_subset_core hp
  obtain ⟨j,x,rfl⟩ := P.exists_embed p
  obtain ⟨j',y,rfl⟩ := P.exists_embed p'
  exact (P.embed_eq_iff x y).mpr ⟨eq,Or.inr inCore⟩

/-- In the interior of both enlarged holes the core is the image of the
tube. -/
theorem physical_image_tube_eq_interiors :
    P.physical '' tube P I = interior (I false).image ∩ interior (I true).image ∩ P.core := by
  rw [S.physical_image_tube]
  apply Subset.antisymm
  · rintro _ ⟨b,⟨hb,hM⟩,rfl⟩
    refine ⟨⟨(S.hole false).removed ⟨b,⟨hb,fun h => hM (Or.inl h)⟩,rfl⟩,
      (S.hole true).removed ⟨b,⟨hb,fun h => hM (Or.inr h)⟩,rfl⟩⟩,?_⟩
    rw [← S.core]
    exact ⟨b,hb,rfl⟩
  · rintro x ⟨⟨hf,ht⟩,hc⟩
    rw [← S.core] at hc
    obtain ⟨b,hb,rfl⟩ := hc
    refine ⟨b,⟨hb,?_⟩,rfl⟩
    rintro (h | h)
    · exact disjoint_left.mp (S.hole false).kept hf ⟨b,h,rfl⟩
    · exact disjoint_left.mp (S.hole true).kept ht ⟨b,h,rfl⟩

end SourceCut

end Source

section Arms
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (normal : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable {a δ s₁ ρ₁ η₁ s₂ ρ₂ η₂ : ℝ}

local notation "e" => (EuclideanSpace.single i (1:ℝ) : Ambient d)

include hTube in
/-- The cut of the doubled source of the two completed arms. For the
actual holes of the completed arms of a tame disk with a half-ball chart,
and for every round outer ball containing the closed support, the doubled
source `armPair` is cut along two smoothly embedded disks `I false ⊇ Gu`
and `I true ⊇ Gl`, each the image of the original hole under a
diffeomorphism of the ambient space. The material sets in the round
coordinates `Θ` of the core are the cut ball below the height `-c` for the
first sheet and the cut ball above the height `c` for the second. -/
theorem exists_arm_sourceCut (hR : 0 < R) (ha : 0 < a) (h8 : 8 * a ≤ R) (hδ : 0 < δ)
    (Ku : CapControl F e (norm_pole i) a δ s₁ ρ₁ η₁)
    (Kl : CapControl F (-e) (norm_neg_pole i) a δ s₂ ρ₂ η₂)
    (Gu Gl : SmoothDiskEmbedding d)
    (Su : HoleSandwich F normal e (norm_pole i) a ρ₁ η₁ Gu.image)
    (Sl : HoleSandwich F normal (-e) (norm_neg_pole i) a ρ₂ η₂ Gl.image)
    {q : Configuration (Ambient d)}
    (CA : CompletedArms F i a δ
      (F.smoothInnerDisk normal hR hTube ha (by linarith : a ≤ R / 4) hc) q Gu Gl)
    (Ψ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (hball : Ψ '' closedBall 0 1 = F.image)
    (hsphere : Ψ '' sphere 0 1 = range F.boundaryMap)
    (hupper : Ψ '' {x | ‖x‖ = 1 ∧ 0 ≤ ⟪e,x⟫_ℝ} = F.upperPatch i)
    (hlower : Ψ '' {x | ‖x‖ = 1 ∧ 0 ≤ ⟪-e,x⟫_ℝ} = F.lowerPatch i)
    {center : Ambient d} {L : ℝ} (hL : 0 < L) (big : closure q.support ⊆ ball center L) :
    ∃ (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (c η : ℝ)
      (I : Bool → SmoothDiskEmbedding d),
      0 < c ∧ c ≤ 1 / 16 ∧ 0 < η ∧ η ≤ 1 / 16 ∧
      (∀ k, ∃ Ξ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞,
        I k = (cond k Gl Gu).postcompose Ξ) ∧
      SourceCut (armPair F i CA ha hδ CA.occupied.image hL big) (fun k => cond k Gl Gu) I Θ
        (fun k => cond k (cutBall (-e) (norm_neg_pole i) c η) (cutBall e (norm_pole i) c η)) ∧
      ∀ k, ∃ col, FaceCollar (I k) Θ
        (cond k (cutBall (-e) (norm_neg_pole i) c η) (cutBall e (norm_pole i) c η)) col := by
  obtain ⟨Θ,c,η,Iu,Il,coreC,cpos,csmall,ηpos,ηsmall,Xu,Xl,Hu,Hl,colu,coll⟩ :=
    exists_arm_cut_holes F i normal hTube hc hR ha h8 hδ Ku Kl Gu Gl Su Sl CA Ψ hball hsphere
      hupper hlower
  refine ⟨Θ,c,η,fun k => cond k Il Iu,cpos,csmall,ηpos,ηsmall,?_,?_,?_⟩
  · intro k
    cases k
    · exact Xu
    · exact Xl
  · refine ⟨?_,coreC,?_,?_,?_,?_,?_⟩
    · intro k
      cases k
      · exact (armPair_sheet_false F i CA ha hδ CA.occupied.image hL big).1
      · exact (armPair_sheet_true F i CA ha hδ CA.occupied.image hL big).1
    · exact fun x hx => big (subset_closure (core_subset_support q hx))
    · intro k
      cases k
      · exact CA.upper_hole.trans big
      · exact CA.lower_hole.trans big
    · intro k
      cases k
      · exact Hu
      · exact Hl
    · intro k
      cases k
      · exact cutBall_subset_closedBall _ _ c η
      · exact cutBall_subset_closedBall _ _ c η
    · exact cutBall_disjoint i cpos (by linarith) ηpos
  · intro k
    cases k
    · exact colu
    · exact coll

end Arms

end ExtendibilityPaper.SectionNine.ReverseArmSourceCut

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.isCompact_annulus,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.injOn_annulus,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.isOpen_tube,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.SourceCut.nested,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.SourceCut.physical_image_annulus,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.SourceCut.mem_tube_iff,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.SourceCut.annulus_disjoint,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.SourceCut.physical_image_tube,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.SourceCut.injOn_tube,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.SourceCut.physical_image_tube_eq_interiors,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_arm_sourceCut] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_arm_sourceCut
