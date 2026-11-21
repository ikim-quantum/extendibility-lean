import ExtendibilityPaper.SectionNine.HairpinSeedGeometryPhysicalStage
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryJoinedMarks
import ExtendibilityPaper.SectionNine.HairpinJoinedConsistency

/-! Exact ownership of every protected-parent spin after cap truncation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
open Set Metric
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Geometry.MicroRecipe Hairpin HairpinJoin MovingAnnuli TameParameterSpace TameStateFamily
open TameSelectedQuantumChart WorkingCollar ImmersedConstraints FiniteSystem
universe u
variable {d n m k : ℕ} {M : PhysicalModel.{u} d} {H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)}
variable {g : GlobalState H.siteBasis} {hk : k ≤ m} (D : RealizedStage M H g hk)
variable (F : ChainFinger d M.R M.ε M.positive M.bound n)
private theorem mulpos {w : ℝ} (h : 0<w) : 0<4*w := by positivity
private theorem lenpos (j : ℕ) {w : ℝ} (h : 0<w) : 0≤((j:ℝ)+2)*w := by positivity
local notation "hs" => mulpos M.positive
local notation "tame" => MainScales.constants_working_width_lt one_pos M.macroScale
local notation "base" => retainedSource hs M.bound (lenpos n M.positive) F (r:=M.rad) (reflectedSystem H)
local notation "marks" => retainedArms hs M.bound (lenpos n M.positive) F (r:=M.rad)
local notation "tub" => Retraction.finalTube d M.rad (4*M.W/4) (advance d)
local notation "bnd" => (3*(4*M.W)/16)
local notation "leftP" => proximalSource base marks tub bnd
local notation "embed" => leftToLong M.positive M.bound F D.path M.rad (reflectedSystem H) (advance d)
  (by all_goals norm_num : 0≤8*(1:ℝ)) tame
local notation "src" => workingSource (reflectedSystem H) (D.path.pairHost hs M.K M.rad 1) (8*1) (by all_goals norm_num) tame
local notation "cut" => retainedCut H M.positive M.bound D.path D.readouts k
local notation "vis" => visibleRegion (MaterialSum.boundary (RoundAnnulus.boundary (d+2))) (8*(1:ℝ))
local notation "Z" => (src).regionSites vis \ (src).regionSites cut

include D in
theorem RealizedStage.left_axial (i : (leftP).Occurrence) : (-H.position i.val.1) 0≤M.W := by
  have hp := i.property.symm
  change -H.position i.val.1=(base).map i.val.2.val at hp
  rw [hp]
  rcases i.val.2.property with h|h
  · exact h.trans M.positive.le
  · exact h.2.trans (by linarith [M.positive])

private theorem marked_iff (i : (leftP).Occurrence) :
    i.val.2.val∈marks ↔ ((embed).occurrenceMap i).val.2∈D.readouts.arms.visibleImage 1 := by
  rw [visibleImage_material,D.readouts.arm_occurrence]
  change i.val.2.val.val∈armMarks d ↔ original _ (8*(1:ℝ)) (longOccurrence (n:=m) M.positive M.bound F M.rad i.val.2.val)∈
    original _ _ '' armMarks d
  rw [(original_injective _ _).mem_set_image]
  exact (longOccurrence_arm (n:=m) M.positive M.bound F M.rad i.val.2.val).symm

private theorem physical_iff (i : (leftP).Occurrence) :
    (base).map i.val.2.val∈tub ↔ -H.position i.val.1∈Retraction.finalTube d M.rad M.W (advance d) := by
  have hp : (base).map i.val.2.val= -H.position i.val.1 := i.property
  rw [hp]
  exact (congrArg (fun w : ℝ => -H.position i.val.1∈Retraction.finalTube d M.rad w (advance d)) (show 4*M.W/4=M.W by ring)).to_iff

theorem RealizedStage.left_marked (i : (leftP).Occurrence) :
    i.val.2.val∈marks ∧ (base).map i.val.2.val∈tub ↔ (embed).occurrenceMap i∈(src).regionSites cut := by
  let j := (embed).occurrenceMap i
  have pos : j.val.1=i.val.1 := rfl
  have hp := D.left_axial F i
  have hc : (5:ℝ)*M.W/4≥M.W := by linarith [M.positive]
  constructor
  · rintro ⟨hm,ht⟩
    have hI := (D.proximal_def i.val.1).mpr ⟨(physical_iff F i).mp ht,hp.trans hc⟩
    have hret : i.val.1∈retainedArmSites (S:=H) (W:=M.W) (r:=M.rad) m k :=
      Finset.mem_union_right _ (D.proximal_subset hI)
    apply ((src).mem_regionSites _ _).mpr
    exact ⟨(marked_iff D F i).mp hm,⟨i.val.1,hret,j.property.symm⟩⟩
  · intro hcut
    have hmat := ((src).mem_regionSites _ _).mp hcut
    have hret : i.val.1∈retainedArmSites (S:=H) (W:=M.W) (r:=M.rad) m k := by
      rw [←retainedCut_sites H M.positive M.bound D.path D.readouts hk]
      apply ((reflectedSystem H).mem_regionSites _ _ _).mpr
      exact ⟨j.val.2,hmat,j.property⟩
    have ho : i.val.1∈outputSites H M.W M.rad m k := by
      rcases Finset.mem_union.mp hret with h|h
      · have sub {J : Type u} [DecidableEq J] (s : Finset J) (f : ℕ→Finset J) (k : ℕ) : prefixSites ∅ f k⊆prefixSites s f k := by
          induction k with
          | zero => exact Finset.empty_subset _
          | succ j hj => exact Finset.union_subset_union hj (Finset.Subset.refl _)
        exact False.elim ((hp.trans hc).not_gt (prefix_is_distal H M.positive M.rad_gt hk _ (sub _ _ _ h)))
      · exact h
    exact ⟨(marked_iff D F i).mpr hmat.1,(physical_iff F i).mpr (Shape.output_in_final H M.positive hk ho hp)⟩

/-- The marked part uses exactly the retained proximal physical register.
Every other fixed-parent occurrence survives as its own spectator. -/
theorem RealizedStage.left_ownership (i : (leftP).Occurrence) :
    let h := i.val.2.val∈marks ∧ (base).map i.val.2.val∈tub
    (h → i.val.1∈D.proximalSites ∧ (embed).occurrenceMap i∈(src).regionSites cut) ∧
      (¬h → (embed).occurrenceMap i∈Z) := by
  dsimp only
  constructor
  · intro h
    exact ⟨(D.proximal_def _).mpr ⟨(physical_iff F i).mp h.2,
      (D.left_axial F i).trans (by linarith [M.positive])⟩,(D.left_marked F i).mp h⟩
  · intro h
    exact Finset.mem_sdiff.mpr ⟨((src).mem_regionSites _ _).mpr ⟨_,rfl⟩,fun ht => h ((D.left_marked F i).mpr ht)⟩

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.RealizedStage.left_ownership do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
