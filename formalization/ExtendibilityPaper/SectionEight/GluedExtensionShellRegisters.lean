import ExtendibilityPaper.SectionEight.GluedExtensionShellWitness

/-! Both reconstruction identities used by merging follow from the oriented
physical shell rules, including the joint rule on an extra spectator. -/
noncomputable section
attribute [local irreducible] ExtendibilityPaper.ImmersedConstraints.Source.regionSites
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.SectionEight.BoundaryQuantum.Placement
open Set ImmersedConstraints FiniteSystem MarkovTensor
variable {E P Q X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r R : ℝ} {U : Set E}
  (g : Placement sL sR s VL WL VR WR V W r)
local notation "ML" => g.eL.map '' g.cutL
local notation "MR" => g.eR.map '' g.cutR
variable (data : BallDataOn H U R) (hr : r ≤ R)

section Left
variable (b : ShellContext g.eL WL (g.eL.map '' g.cutL) (g.eR.map '' g.cutR) g.B)
  (Φ : QChannel (sL.RegionBasis b.I) (sL.RegionBasis b.O))

def forwardChannel := forwardShellChannel g.split (b.physical rfl Φ)

theorem forward_rule (rule : b.Admitted data hr Φ (s.RegionBasis (ML \ MR))) (ρ : sL.RegionState WL)
    (hρ : IsConsistentOn sL data WL r hr ρ) :
    ForwardRecovers (g.forwardChannel b Φ) (relabel (Source.leftEquiv g.split) (g.leftWitness ρ)) := by
  apply forward_of_shell g.split b.half
  have hh := b.restricted_parent rfl (image_mono g.intoL) (s.regionSites_eq_sdiff_union_inter ML MR)
    (s.disjoint_regionSites_sdiff_inter ML MR) data hr g.embL Φ rule ((g.eL.toTarget WL).mapState ρ)
    ((g.eL.isConsistentOn_toTarget_iff g.embL data WL hr ρ).mp hρ)
  dsimp only at hh
  rw [g.eL.restriction_toTarget_state g.intoL] at hh
  exact hh

theorem forward_rule_with (Z : Type*) [Fintype Z] [DecidableEq Z]
    (rule : b.Admitted data hr Φ (Z × s.RegionBasis (ML \ MR))) (ρ : QState (Z × sL.RegionBasis WL))
    (hρ : IsConsistentOn sL data WL r hr (Source.ptQ Z ρ)) :
    ForwardRecovers (g.forwardChannel b Φ) (relabel (Source.leftEquivAnc g.split Z) (g.leftWitnessWith Z ρ)) := by
  apply forward_of_shell_with g.split b.half
  let w := ((g.eL.toTarget WL).ancilla Z).mapState ρ
  have hw : IsConsistentOn s data (g.eL.map '' WL) r hr (Source.ptQ Z w) :=
    (g.eL.witnessStatesWithAncilla_toTarget_iff g.embL data WL hr Z ρ).mp hρ
  have hh := b.restricted_parent_with rfl (image_mono g.intoL) (s.regionSites_eq_sdiff_union_inter ML MR)
    (s.disjoint_regionSites_sdiff_inter ML MR) data hr g.embL Φ Z rule w hw
  dsimp only [w] at hh
  rw [g.eL.restriction_toTarget_ancilla_state g.intoL] at hh
  exact hh
end Left

section Right
variable (b : ShellContext g.eR WR (g.eR.map '' g.cutR) (g.eL.map '' g.cutL) g.C)
  (Φ : QChannel (sR.RegionBasis b.I) (sR.RegionBasis b.O))

def backwardChannel := backwardShellChannel g.split (b.physical (inter_comm ML MR) Φ)

theorem backward_rule (rule : b.Admitted data hr Φ (s.RegionBasis (MR \ ML))) (σ : sR.RegionState WR)
    (hσ : IsConsistentOn sR data WR r hr σ) :
    BackwardRecovers (g.backwardChannel b Φ) (relabel (Source.rightEquiv g.split) (g.rightWitness σ)) := by
  apply backward_of_shell g.split (b.half.trans_eq (inter_comm MR ML))
  have hh := b.restricted_parent (inter_comm ML MR) (image_mono g.intoR)
    ((s.regionSites_eq_inter_union_sdiff ML MR).trans (Finset.union_comm _ _))
    (s.disjoint_regionSites_inter_sdiff ML MR).symm data hr g.embR Φ rule ((g.eR.toTarget WR).mapState σ)
    ((g.eR.isConsistentOn_toTarget_iff g.embR data WR hr σ).mp hσ)
  dsimp only at hh
  rw [g.eR.restriction_toTarget_state g.intoR] at hh
  exact hh
end Right
end ExtendibilityPaper.SectionEight.BoundaryQuantum.Placement
