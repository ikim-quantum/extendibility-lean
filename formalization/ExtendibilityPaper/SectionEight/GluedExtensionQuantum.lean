import ExtendibilityPaper.SectionEight.GluedExtensionProblem

/-! Boundary gluing of parent witnesses on the actual common extension.
Only the two oriented collar identities are needed for the Markov step. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionEight.BoundaryQuantum
open Set Topology ImmersedConstraints MarkovTensor MarkovGluing
variable {E P Q X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r R : ℝ} {U : Set E}
  (g : Placement sL sR s VL WL VR WR V W r)
local notation "CL" => (g.eL.map '' VL)
local notation "CR" => (g.eR.map '' VR)
local notation "ML" => (g.eL.map '' g.cutL)
local notation "MR" => (g.eR.map '' g.cutR)

namespace Placement
include g in
theorem visible_subset_witness : V ⊆ W := by
  exact g.visible.symm.subset.trans ((union_subset_union (image_mono g.deepL) (image_mono g.deepR)).trans g.witness.subset)

def leftWitness (ρ : sL.RegionState WL) : s.RegionState ML :=
  (g.eL.toTarget g.cutL).mapState ((sL.restriction g.intoL).mapState ρ)

def rightWitness (σ : sR.RegionState WR) : s.RegionState MR :=
  (g.eR.toTarget g.cutR).mapState ((sR.restriction g.intoR).mapState σ)

def leftVisible (ρ : sL.RegionState WL) : s.RegionState CL :=
  (g.eL.toTarget VL).mapState ((sL.restriction (g.deepL.trans g.intoL)).mapState ρ)

def rightVisible (σ : sR.RegionState WR) : s.RegionState CR :=
  (g.eR.toTarget VR).mapState ((sR.restriction (g.deepR.trans g.intoR)).mapState σ)

theorem read_left (ρ : sL.RegionState WL) :
    (s.restriction (image_mono g.deepL)).mapState (g.leftWitness ρ) = g.leftVisible ρ := by
  unfold leftWitness leftVisible
  rw [g.eL.restriction_toTarget_state g.deepL,sL.restriction_trans]

theorem read_right (σ : sR.RegionState WR) :
    (s.restriction (image_mono g.deepR)).mapState (g.rightWitness σ) = g.rightVisible σ := by
  unfold rightWitness rightVisible
  rw [g.eR.restriction_toTarget_state g.deepR,sR.restriction_trans]

theorem leftCore_subset : CL ⊆ V := subset_union_left.trans g.visible.subset
theorem rightCore_subset : CR ⊆ V := subset_union_right.trans g.visible.subset

def leftWitnessWith (Z : Type*) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × sL.RegionBasis WL)) :
    QState (Z × s.RegionBasis ML) :=
  ((g.eL.toTarget g.cutL).ancilla Z).mapState (((sL.restriction g.intoL).ancilla Z).mapState ρ)

def leftVisibleWith (Z : Type*) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × sL.RegionBasis WL)) :
    QState (Z × s.RegionBasis CL) :=
  ((g.eL.toTarget VL).ancilla Z).mapState (((sL.restriction (g.deepL.trans g.intoL)).ancilla Z).mapState ρ)

theorem read_leftWith (Z : Type*) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × sL.RegionBasis WL)) :
    ((s.restriction (image_mono g.deepL)).ancilla Z).mapState (g.leftWitnessWith Z ρ) = g.leftVisibleWith Z ρ := by
  unfold leftWitnessWith leftVisibleWith
  rw [show ((s.restriction (image_mono g.deepL)).ancilla Z).mapState
       (((g.eL.toTarget g.cutL).ancilla Z).mapState (((sL.restriction g.intoL).ancilla Z).mapState ρ)) =
       ((g.eL.toTarget VL).ancilla Z).mapState (((sL.restriction g.deepL).ancilla Z).mapState
         (((sL.restriction g.intoL).ancilla Z).mapState ρ)) from by
         apply QState.ext
         exact g.eL.restriction_toTarget_ancilla g.deepL Z ((((sL.restriction g.intoL).ancilla Z).mapState ρ).val),sL.restriction_trans_ancilla]
end Placement

private theorem visible_readout {L K X₀ Y₀ : Set X} (hL : X₀ ⊆ L) (hK : Y₀ ⊆ K)
    (hV : X₀ ∪ Y₀ = V) (hW : L ∪ K = W) (hVW : V ⊆ W) (hXV : X₀ ⊆ V) (hYV : Y₀ ⊆ V)
    (data : BallDataOn H U R) (hr : r ≤ R) (ρ : s.RegionState L) (σ : s.RegionState K)
    (τ : s.RegionState (L ∪ K)) (ht : IsConsistentOn s data (L ∪ K) r hr τ)
    (hl : (s.restriction (subset_union_left : L ⊆ L ∪ K)).mapState τ = ρ)
    (hk : (s.restriction (subset_union_right : K ⊆ L ∪ K)).mapState τ = σ) :
    ∃ ω : s.RegionState V, ω ∈ informationConvexOn s data V W hVW r hr ∧
      (s.restriction hXV).mapState ω = (s.restriction hL).mapState ρ ∧
      (s.restriction hYV).mapState ω = (s.restriction hK).mapState σ := by
  subst V W
  exact ⟨_,BoundaryGluingTame.glued_mem_informationConvexOn hL hK data hr ρ σ τ ht hl hk⟩

/-- Theorem 8.6 on the actual original and witness registers of a placement.
The full input density matrices are the specified consistent extensions.
Their visible readouts in the two original occurrence registers are obtained
by physical partial trace followed by the two occurrence relabelings. -/
theorem boundary_gluing (data : BallDataOn H U R) (hr : r ≤ R)
    (ρ : sL.RegionState WL) (σ : sR.RegionState WR)
    (hρ : IsConsistentOn sL data WL r hr ρ) (hσ : IsConsistentOn sR data WR r hr σ)
    (agree : s.SeamAgree ML MR (g.leftWitness ρ) (g.rightWitness σ))
    {F : QChannel (s.RegionBasis g.B) (s.RegionBasis g.B × s.RegionBasis g.C)}
    {G : QChannel (s.RegionBasis g.C) (s.RegionBasis g.C × s.RegionBasis g.B)}
    (forward : ForwardRecovers F (relabel (Source.leftEquiv g.split) (g.leftWitness ρ)))
    (backward : BackwardRecovers G (relabel (Source.rightEquiv g.split) (g.rightWitness σ))) :
    ∃ τ : s.RegionState V, τ ∈ informationConvexOn s data V W g.visible_subset_witness r hr ∧
      (s.restriction g.leftCore_subset).mapState τ = g.leftVisible ρ ∧
      (s.restriction g.rightCore_subset).mapState τ = g.rightVisible σ := by
  obtain ⟨ω,hw,hwL,hwR,_⟩ := ImmersedConstraints.boundary_gluing g.split data hr (g.balls U R)
    (g.leftWitness ρ) (g.rightWitness σ)
    (consistent_truncated_image g.eL g.embL g.intoL data hr ρ hρ)
    (consistent_truncated_image g.eR g.embR g.intoR data hr σ hσ)
    agree forward.cmi backward.cmi
  obtain ⟨τ,ht,h₁,h₂⟩ := visible_readout (image_mono g.deepL) (image_mono g.deepR)
    g.visible g.witness g.visible_subset_witness g.leftCore_subset g.rightCore_subset data hr _ _ ω hw hwL hwR
  exact ⟨τ,ht,h₁.trans (g.read_left ρ),h₂.trans (g.read_right σ)⟩

private theorem relative_visible_readout {L K X₀ Y₀ J : Set X} (hL : X₀ ⊆ L) (hK : Y₀ ⊆ K)
    (hJ : J ⊆ X₀) (hV : X₀ ∪ Y₀ = V) (hW : L ∪ K = W) (hVW : V ⊆ W) (hXV : X₀ ⊆ V) (hYV : Y₀ ⊆ V)
    (data : BallDataOn H U R) (hr : r ≤ R) (Z : Type*) [Fintype Z] [DecidableEq Z]
    (ρ : QState (Z × s.RegionBasis L)) (σ : s.RegionState K) (ref : QState (Z × s.RegionBasis J))
    (h : ∃ τ : QState (Z × s.RegionBasis (X₀ ∪ Y₀)), τ ∈
        (constraints s data (L ∪ K) r hr).informationConvexWithAncilla Z (s.regionSites_mono (union_subset_union hL hK)) ∧
      ((s.restriction (hJ.trans subset_union_left : J ⊆ X₀ ∪ Y₀)).ancilla Z).mapState τ = ref ∧
      ((s.restriction (subset_union_left : X₀ ⊆ X₀ ∪ Y₀)).ancilla Z).mapState τ =
        ((s.restriction hL).ancilla Z).mapState ρ ∧
      (s.restriction (subset_union_right : Y₀ ⊆ X₀ ∪ Y₀)).mapState (Source.ptQ Z τ) =
        (s.restriction hK).mapState σ) :
    ∃ τ : QState (Z × s.RegionBasis V), τ ∈
        (constraints s data W r hr).informationConvexWithAncilla Z (s.regionSites_mono hVW) ∧
      ((s.restriction (hJ.trans hXV)).ancilla Z).mapState τ = ref ∧
      ((s.restriction hXV).ancilla Z).mapState τ = ((s.restriction hL).ancilla Z).mapState ρ ∧
      (s.restriction hYV).mapState (Source.ptQ Z τ) = (s.restriction hK).mapState σ := by
  subst V W
  exact h

/-- Corollary 8.7, with an arbitrary spectator and the joint quantum readout
on every protected region of the visible left parent. -/
theorem relative_boundary_gluing (data : BallDataOn H U R) (hr : r ≤ R)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × sL.RegionBasis WL)) (σ : sR.RegionState WR)
    (hρ : IsConsistentOn sL data WL r hr (Source.ptQ Z ρ)) (hσ : IsConsistentOn sR data WR r hr σ)
    (agree : s.SeamAgree ML MR (Source.ptQ Z (g.leftWitnessWith Z ρ)) (g.rightWitness σ))
    {F : QChannel (s.RegionBasis g.B) (s.RegionBasis g.B × s.RegionBasis g.C)}
    {G : QChannel (s.RegionBasis g.C) (s.RegionBasis g.C × s.RegionBasis g.B)}
    (forward : ForwardRecovers F (relabel (Source.leftEquivAnc g.split Z) (g.leftWitnessWith Z ρ)))
    (backward : BackwardRecovers G (relabel (Source.rightEquiv g.split) (g.rightWitness σ)))
    {fixed : Set X} (hfixed : fixed ⊆ CL) :
    ∃ τ : QState (Z × s.RegionBasis V), τ ∈
        (constraints s data W r hr).informationConvexWithAncilla Z (s.regionSites_mono g.visible_subset_witness) ∧
      ((s.restriction (hfixed.trans g.leftCore_subset)).ancilla Z).mapState τ =
        ((s.restriction hfixed).ancilla Z).mapState (g.leftVisibleWith Z ρ) ∧
      ((s.restriction g.leftCore_subset).ancilla Z).mapState τ = g.leftVisibleWith Z ρ ∧
      (s.restriction g.rightCore_subset).mapState (Source.ptQ Z τ) = g.rightVisible σ := by
  let hL := image_mono (f := g.eL.map) g.deepL
  let hR := image_mono (f := g.eR.map) g.deepR
  have href : ((s.restriction (hfixed.trans hL)).ancilla Z).mapState (g.leftWitnessWith Z ρ) =
        ((s.restriction hfixed).ancilla Z).mapState (g.leftVisibleWith Z ρ) := by
    rw [←g.read_leftWith,s.restriction_trans_ancilla]
  have h := relative_gluing_fixed_collar g.split hL hR hfixed data hr (g.balls U R) Z
    (g.leftWitnessWith Z ρ) (g.rightWitness σ)
    (consistent_truncated_image_ancilla g.eL g.embL g.intoL data hr Z ρ hρ)
    (consistent_truncated_image g.eR g.embR g.intoR data hr σ hσ) agree forward.cmi backward.cmi _ href
  obtain ⟨τ,hτ,hfixed',h₁,h₂⟩ := relative_visible_readout hL hR hfixed g.visible g.witness
    g.visible_subset_witness g.leftCore_subset g.rightCore_subset data hr Z _ _ _ h
  exact ⟨τ,hτ,hfixed',h₁.trans (g.read_leftWith Z ρ),h₂.trans (g.read_right σ)⟩

end ExtendibilityPaper.SectionEight.BoundaryQuantum
