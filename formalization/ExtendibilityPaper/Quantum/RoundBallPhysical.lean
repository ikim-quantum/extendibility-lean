import ExtendibilityPaper.Quantum.RoundBallStateFamilyReference
import ExtendibilityPaper.Quantum.RoundBallUniqueness

/-!
# Round witnesses in physical spin coordinates

Physical consistency tests every contained open reference ball. Exact branch
coordinate changes connect these tests to source witnesses and round uniqueness.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.RoundBallPhysical
open Geometry Geometry.MicroRecipe ImmersedConstraints

universe u v
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {dataR r : ℝ}

/-- Every complete physical reference ball contained in the host has its
prescribed joint density matrix. -/
def IsConsistent (data : BallData H dataR) (r : ℝ) (hrR : r ≤ dataR)
    {W : Set (Ambient d)} (hW : Bornology.IsBounded W) (ρ : H.RegionState W hW) : Prop :=
  ∀ c (hcb : ball c r ⊆ W),
    (H.restriction isBounded_ball hW hcb).mapState ρ =
      data.reference r hrR c (subset_univ _)

omit [NeZero d] in
theorem IsConsistent.restrict {data : BallData H dataR} {hrR : r ≤ dataR}
    {V W : Set (Ambient d)} {hV : Bornology.IsBounded V} {hW : Bornology.IsBounded W}
    {ρ : H.RegionState W hW} (hρ : IsConsistent data r hrR hW ρ) (hVW : V ⊆ W) :
    IsConsistent data r hrR hV ((H.restriction hV hW hVW).mapState ρ) := by
  intro c hc
  rw [H.restriction_trans]
  exact hρ c (hc.trans hVW)

section Branch
variable {P : Type v} [TopologicalSpace P] [CompactSpace P]
variable {s : ImmersedConstraints.Source H P} {center : Ambient d} {q : ℝ}

/-- The section of a smaller physical ball obtained inside one fixed branch. -/
def subBall (b : BallSection s center q) (c : Ambient d) (r : ℝ)
    (hball : ball c r ⊆ ball center q) : BallSection s c r :=
  BallSection.ofContinuousSection s c r
    (fun x => b.section ⟨x.val, hball x.property⟩)
    (b.continuous_section.comp (continuous_subtype_val.subtype_mk _))
    (fun x => b.right_inverse ⟨x.val, hball x.property⟩)

omit [NeZero d] [CompactSpace P] in
theorem subBall_patch_subset (b : BallSection s center q) (c : Ambient d) (r : ℝ)
    (hball : ball c r ⊆ ball center q) : (subBall b c r hball).patch ⊆ b.patch := by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨x.val, hball x.property⟩, rfl⟩

omit [NeZero d] in
theorem branch_consistent_iff (b : BallSection s center q) (data : BallData H dataR)
    (hrR : r ≤ dataR) (ρ : s.RegionState b.patch) :
    IsConsistentOn s data b.patch r hrR ρ ↔
      IsConsistent data r hrR isBounded_ball (b.toPhysical.mapState ρ) := by
  constructor
  · intro hρ c hc
    let small := subBall b c r hc
    let test : ReferenceQuery s Set.univ b.patch dataR r :=
      ⟨c, small, subBall_patch_subset b c r hc, subset_univ _⟩
    have he := hρ.reference_equation s data test
    rw [b.nested_section_readout_state] at he
    exact he
  · intro hρ
    apply (isConsistentOn_iff_reference_equations s data b.patch hrR ρ).mpr
    intro test
    rw [b.nested_section_readout_state]
    exact hρ test.center (b.ball_subset_of_patch_subset test.branch test.patch_subset)

omit [NeZero d] in
theorem fromPhysical_consistent (b : BallSection s center q) (data : BallData H dataR)
    (hrR : r ≤ dataR) (ρ : H.RegionState (ball center q) isBounded_ball)
    (hρ : IsConsistent data r hrR isBounded_ball ρ) :
    IsConsistentOn s data b.patch r hrR (b.fromPhysical.mapState ρ) := by
  apply (branch_consistent_iff b data hrR _).mpr
  simpa only [b.toPhysical_fromPhysical] using hρ

end Branch

open RoundBallStateFamily

variable (data : BallData H dataR) (center : Ambient d) (S r : ℝ)
variable (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR)

/-- A positive source witness gives a positive physical density on the whole
strict outer ball, satisfying every contained physical reference test. -/
theorem exists_consistent_of_witness_nonempty
    (hnonempty : (witnessSet data center S r hr hrS hrR).Nonempty) :
    ∃ ρ : H.RegionState (ball center (S+2*r)) isBounded_ball,
      IsConsistent data r hrR isBounded_ball ρ := by
  obtain ⟨σ, hσ⟩ := hnonempty
  let b := witnessBranch H center S r hr hrS
  have hb : b.patch ⊆ witness r := (witnessBranch_patch H center S r hr hrS).subset
  let τ := ((source H center S r hr hrS).restriction hb).mapState σ
  refine ⟨b.toPhysical.mapState τ, ?_⟩
  apply (branch_consistent_iff b data hrR τ).mp
  exact IsConsistentOn.restrict _ data hσ hb

/-- The inverse coordinate transport of a physical outer density into the
literal round witness basis. -/
def physicalWitness (ρ : H.RegionState (ball center (S+2*r)) isBounded_ball) :
    QState (WitnessBasis H center S r hr hrS) :=
  ((source H center S r hr hrS).restriction (witness_subset_branch H center S r hr hrS)).mapState
    ((witnessBranch H center S r hr hrS).fromPhysical.mapState ρ)

theorem physicalWitness_isConsistent
    (ρ : H.RegionState (ball center (S+2*r)) isBounded_ball)
    (hρ : IsConsistent data r hrR isBounded_ball ρ) :
    physicalWitness center S r hr hrS ρ ∈ witnessSet data center S r hr hrS hrR :=
  IsConsistentOn.restrict _ data
    (fromPhysical_consistent (witnessBranch H center S r hr hrS) data hrR ρ hρ)
    (witness_subset_branch H center S r hr hrS)

include hr in
omit [NeZero d] in
theorem inner_subset_outer : ball center S ⊆ ball center (S+2*r) :=
  ball_subset_ball (by linarith)

def innerBranch : BallSection (source H center S r hr hrS) center S :=
  subBall (witnessBranch H center S r hr hrS) center S (inner_subset_outer center S r hr)

theorem innerBranch_subset_visible : (innerBranch (H := H) center S r hr hrS).patch ⊆ visible r := by
  intro p hp
  rw [visible_eq_physical H center S r hr hrS]
  exact ball_subset_closedBall ((innerBranch (H := H) center S r hr hrS).map_mem_ball hp)

theorem innerReadout_physicalWitness
    (ρ : H.RegionState (ball center (S+2*r)) isBounded_ball) :
    (innerBranch (H := H) center S r hr hrS).toPhysical.mapState
      (((source H center S r hr hrS).restriction
        (innerBranch_subset_visible (H := H) center S r hr hrS)).mapState
          ((visibleReadout center S r hr hrS).mapState (physicalWitness center S r hr hrS ρ))) =
      (H.restriction isBounded_ball isBounded_ball (inner_subset_outer center S r hr)).mapState ρ := by
  let s := source H center S r hr hrS
  let b := witnessBranch H center S r hr hrS
  let small := innerBranch (H := H) center S r hr hrS
  change small.toPhysical.mapState
    ((s.restriction (innerBranch_subset_visible (H := H) center S r hr hrS)).mapState
      ((s.restriction (visible_subset_witness hr)).mapState
        ((s.restriction (witness_subset_branch H center S r hr hrS)).mapState
          (b.fromPhysical.mapState ρ)))) = _
  rw [s.restriction_trans, s.restriction_trans, b.nested_section_readout_state,
    b.toPhysical_fromPhysical]

include hrS in
/-- Two physical outer witnesses have identical inner open-ball marginals.
The equality follows from the proved round information-convex uniqueness. -/
theorem inner_restriction_eq {micro : ℝ} (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (ρ : H.RegionState (ball center (S+2*r)) isBounded_ball)
    (hρ : IsConsistent data r hrR isBounded_ball ρ)
    (τ : H.RegionState (ball center (S+2*r)) isBounded_ball)
    (hτ : IsConsistent data r hrR isBounded_ball τ) :
    (H.restriction isBounded_ball isBounded_ball (inner_subset_outer center S r hr)).mapState ρ =
      (H.restriction isBounded_ball isBounded_ball (inner_subset_outer center S r hr)).mapState τ := by
  have hρmem := physicalWitness_isConsistent data center S r hr hrS hrR ρ hρ
  have hτmem := physicalWitness_isConsistent data center S r hr hrS hrR τ hτ
  have he := RoundBallUniqueness.rawSet_subsingleton_on data center S r hr hrS hrR
    hmicro hmicroMax (fun _ _ => subset_univ _) hdata
    (show (visibleReadout center S r hr hrS).mapState (physicalWitness center S r hr hrS ρ) ∈
      rawSet data center S r hr hrS hrR from ⟨_, hρmem, rfl⟩)
    (show (visibleReadout center S r hr hrS).mapState (physicalWitness center S r hr hrS τ) ∈
      rawSet data center S r hr hrS hrR from ⟨_, hτmem, rfl⟩)
  have hh := congrArg (fun z => (innerBranch (H := H) center S r hr hrS).toPhysical.mapState
    (((source H center S r hr hrS).restriction
      (innerBranch_subset_visible (H := H) center S r hr hrS)).mapState z)) he
  simpa only [innerReadout_physicalWitness] using hh

end ExtendibilityPaper.RoundBallPhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.RoundBallPhysical.IsConsistent.restrict,
      ``ExtendibilityPaper.RoundBallPhysical.branch_consistent_iff,
      ``ExtendibilityPaper.RoundBallPhysical.fromPhysical_consistent,
      ``ExtendibilityPaper.RoundBallPhysical.exists_consistent_of_witness_nonempty,
      ``ExtendibilityPaper.RoundBallPhysical.physicalWitness_isConsistent,
      ``ExtendibilityPaper.RoundBallPhysical.innerReadout_physicalWitness,
      ``ExtendibilityPaper.RoundBallPhysical.inner_restriction_eq] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
