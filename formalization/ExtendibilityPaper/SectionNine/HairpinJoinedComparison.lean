import ExtendibilityPaper.SectionNine.HairpinJoinedModel
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryProximalPair

/-! The protected parent of one fixed joined window embeds in the quantum
source at every long-arm length, fixing both marked annuli pointwise. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Geometry Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder
open Set Topology MovingAnnuli ImmersedConstraints WorkingCollar TameStateFamily
variable {d m n : ℕ} {R ε W K : ℝ} (hW : 0<W) (hK : 1≤K)
variable (F : ChainFinger d R ε hW hK m) (G : ChainFinger d R ε hW hK n) (r : ℝ)
local notation "hs" => (by positivity : 0<4*W)
local notation "hl" => (by positivity : 0≤((m:ℝ)+2)*W)
local notation "leftParent" => retained hs hK hl F r

theorem range_pair_retained : range (pairProxLabel (d:=d) (m:=m) hW hK)=leftParent := by
  rw [range_pairProxLabel hW hK F r]
  unfold retained ringMarks armMarks
  congr 1
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨⟨u,rfl⟩,?_⟩
    change (F.pairHost hs K r 1).f.map _ 0≤4*W/4
    rw [F.pair_arm_occurrence hs K r]
    change (F.pairArm hs K r 1).f.map u 0≤W at hu
    linarith
  · rintro ⟨⟨u,rfl⟩,hu⟩
    refine ⟨u,?_,rfl⟩
    change (F.pairHost hs K r 1).f.map _ 0≤4*W/4 at hu
    rw [F.pair_arm_occurrence hs K r] at hu
    change (F.pairArm hs K r 1).f.map u 0≤W
    linarith

def retainedChart : PairProx d hW hK m ≃ₜ leftParent := by
  let f := fun x : PairProx d hW hK m => (⟨pairProxLabel hW hK x,
    range_pair_retained hW hK F r ▸ mem_range_self x⟩ : leftParent)
  have hi : Function.Injective f :=
    fun _ _ eq => pairProxLabel_injective hW hK (congrArg Subtype.val eq)
  have hs' : Function.Surjective f := by
    rintro ⟨y,hy⟩
    rw [←range_pair_retained hW hK F r] at hy
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩
  exact Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨hi,hs'⟩)
    ((pairProxLabel hW hK).continuous.subtype_mk _)

def longOccurrence (x : leftParent) :=
  pairProxLabel hW hK (pairProxHomeomorph hW hK m n ((retainedChart hW hK F r).symm x))

theorem longOccurrence_injective : Function.Injective (longOccurrence (n:=n) hW hK F r) := by
  apply (pairProxLabel_injective hW hK).comp
  exact (pairProxHomeomorph hW hK m n).injective.comp (retainedChart hW hK F r).symm.injective

theorem continuous_longOccurrence : Continuous (longOccurrence (n:=n) hW hK F r) :=
  (pairProxLabel hW hK).continuous.comp ((pairProxHomeomorph hW hK m n).continuous.comp
    (retainedChart hW hK F r).symm.continuous)

theorem longOccurrence_project (x : leftParent) :
    (G.pairHost hs K r 1).f.map (longOccurrence (n:=n) hW hK F r x)=(F.pairHost hs K r 1).f.map x.val := by
  rw [longOccurrence,pairProxHomeomorph_project hW hK F G]
  exact congrArg (F.pairHost hs K r 1).f.map (congrArg Subtype.val ((retainedChart hW hK F r).apply_symm_apply x))

theorem longOccurrence_ring (i : Bool) (x : RoundAnnulus.Source (d+2))
    (y : leftParent) (hy : y.val=MaterialSum.tag i (ringOccurrence d x)) :
    longOccurrence (n:=n) hW hK F r y=y.val := by
  let u : OneProx d hW hK m := ⟨ringOccurrence d x,Or.inl ⟨x,rfl⟩⟩
  have hv : retainedChart hW hK F r (MaterialSum.tag i u)=y := by
    apply Subtype.ext
    rw [hy]
    cases i <;> rfl
  rw [longOccurrence,←hv,(retainedChart hW hK F r).symm_apply_apply,hv,hy]
  exact pairProxHomeomorph_ring hW hK i x

variable (H : AmbientSpinSystem (Hairpin.Ambient d)) (c : ℝ)
local notation "src" => retainedSource hs hK hl F (r:=r) H
local notation "marks" => retainedArms hs hK hl F (r:=r)
local notation "tube" => Retraction.finalTube d r (4*W/4) c
local notation "cut" => (3*(4*W)/16)

/-- The occurrence embedding lands on the original sheet of the long
working completion for every collar width available at that length. -/
def leftToLong {a : ℝ} (ha : 0≤a) (hR : a<4*W*R) :
    SourceEmbedding (proximalSource src marks tube cut)
      (workingSource H (G.pairHost hs K r 1) a ha hR) where
  map x := original _ a (longOccurrence (n:=n) hW hK F r x.val)
  injective := (original_injective _ _).comp ((longOccurrence_injective (n:=n) hW hK F r).comp Subtype.val_injective)
  physical x := ((G.pairHost hs K r 1).completedMap_original _ _).trans (longOccurrence_project hW hK F G r x.val)

end ExtendibilityPaper.SectionNine.HairpinJoin
