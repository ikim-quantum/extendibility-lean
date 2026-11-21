import ExtendibilityPaper.SectionEight.GluedExtensionPartitions

/-! Visible-channel identifications for boundary gluing. Both formulas
use the original visible density matrices. The outer witnesses certify
compatibility and supply the positive consistent extension. -/
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.SectionEight.BoundaryQuantum
open Set Topology ImmersedConstraints MarkovTensor MarkovGluing FiniteSystem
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
local notation "A₀" => s.RegionBasis (CL \ g.B)
local notation "D₀" => s.RegionBasis (CR \ g.C)
variable (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))
local notation "hVW" => g.visible_subset_witness.trans_eq g.witness.symm

private theorem witnessed {L : Set X} (h : L = W) (hV : V ⊆ W) (data : BallDataOn H U R) (hr : r ≤ R)
    (ω : s.RegionState L) (ho : IsConsistentOn s data L r hr ω) :
    (s.restriction (hV.trans_eq h.symm)).mapState ω ∈ informationConvexOn s data V W hV r hr := by
  subst W
  exact ⟨ω,ho,rfl⟩

private theorem witnessedWith {L : Set X} (h : L = W) (hV : V ⊆ W) (data : BallDataOn H U R) (hr : r ≤ R)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ω : QState (Z × s.RegionBasis L))
    (ho : IsConsistentOn s data L r hr (Source.ptQ Z ω)) :
    ((s.restriction (hV.trans_eq h.symm)).ancilla Z).mapState ω ∈
      (constraints s data W r hr).informationConvexWithAncilla Z (s.regionSites_mono hV) := by
  subst W
  exact ⟨ω,ho,rfl⟩

/-- Theorem 8.6, including both visible recovery channels on the same
density matrix in the original glued information convex. -/
theorem boundary_gluing_channels (data : BallDataOn H U R) (hr : r ≤ R)
    (ρ : sL.RegionState WL) (σ : sR.RegionState WR)
    (hρ : IsConsistentOn sL data WL r hr ρ) (hσ : IsConsistentOn sR data WR r hr σ)
    (agree : s.SeamAgree ML MR (g.leftWitness ρ) (g.rightWitness σ))
    {F : QChannel (s.RegionBasis g.B) (s.RegionBasis g.B × s.RegionBasis g.C)}
    {G : QChannel (s.RegionBasis g.C) (s.RegionBasis g.C × s.RegionBasis g.B)}
    (forward : ForwardRecovers F (relabel (Source.leftEquiv g.split) (g.leftWitness ρ)))
    (backward : BackwardRecovers G (relabel (Source.rightEquiv g.split) (g.rightWitness σ))) :
    ∃ τ : s.RegionState V, τ ∈ informationConvexOn s data V W g.visible_subset_witness r hr ∧
      (s.restriction g.leftCore_subset).mapState τ = g.leftVisible ρ ∧
      (s.restriction g.rightCore_subset).mapState τ = g.rightVisible σ ∧
      let ab := relabel g.leftCoordinates (g.leftVisible ρ)
      let cd := relabel g.rightCoordinates (g.rightVisible σ)
      let τ' := relabel (g.visibleCoordinates noSeam) τ
      τ' = ((fromVisibleRight G cd).ancilla A₀).mapState ab ∧
        groupLeft (groupLeft τ') = (amplifyLeft (C := D₀) (fromVisibleLeft F ab)).mapState cd := by
  obtain ⟨ω,hw,hwL,hwR,hM,hM',_⟩ := ImmersedConstraints.boundary_gluing g.split data hr (g.balls U R)
    (g.leftWitness ρ) (g.rightWitness σ)
    (consistent_truncated_image g.eL g.embL g.intoL data hr ρ hρ)
    (consistent_truncated_image g.eR g.embR g.intoR data hr σ hσ) agree forward.cmi backward.cmi
  let τ := (s.restriction hVW).mapState ω
  have hL : (s.restriction g.leftCore_subset).mapState τ = g.leftVisible ρ := by
    dsimp only [τ]; rw [←g.read_left,←hwL,s.restriction_trans,s.restriction_trans]
  have hR : (s.restriction g.rightCore_subset).mapState τ = g.rightVisible σ := by
    dsimp only [τ]; rw [←g.read_right,←hwR,s.restriction_trans,s.restriction_trans]
  refine ⟨τ,witnessed g.witness g.visible_subset_witness data hr ω hw,hL,hR,?_⟩
  let Ω := relabel (Source.glueEquiv g.split) ω
  have f : ForwardRecovers F (retainABCChannelTypes.mapState Ω) := by
    rw [←Source.relabel_restriction_left,hwL]; exact forward
  have m : BackwardRecovers G (discardLeftChannel.mapState Ω) := by
    rw [←Source.relabel_restriction_right,hwR]; exact backward
  have core := erased_visible_formulas (restriction (H := s.localBasis) (g.exterior_subset noSeam).1)
    (restriction (H := s.localBasis) (g.exterior_subset noSeam).2) Ω hM hM' f m
  have he := g.erasure_of_visible noSeam ω
  obtain ⟨hAB,hCD⟩ := g.visible_marginals noSeam τ
  rw [hL] at hAB
  rw [hR] at hCD
  change relabel (g.visibleCoordinates noSeam) τ = _ at he
  dsimp only at core ⊢
  rw [←he,hAB,hCD] at core
  exact core

/-- Corollary 8.7. The visible channel determined by the opposite parent
preserves the given joint readout on any protected left collar. -/
theorem relative_boundary_gluing_channel (data : BallDataOn H U R) (hr : r ≤ R)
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
      (s.restriction g.rightCore_subset).mapState (Source.ptQ Z τ) = g.rightVisible σ ∧
      relabel (g.visibleCoordinatesWith noSeam Z) τ =
        ((fromVisibleRight G (relabel g.rightCoordinates (g.rightVisible σ))).ancilla (Z × A₀)).mapState
          (relabel (g.leftCoordinatesWith Z) (g.leftVisibleWith Z ρ)) := by
  obtain ⟨_,channel⟩ := ImmersedConstraints.boundary_gluing_rel g.split data hr (g.balls U R)
    (g.rightWitness σ) (consistent_truncated_image g.eR g.embR g.intoR data hr σ hσ) backward.cmi
  obtain ⟨ω,hw,_,hwL,hwR,hM,hM'⟩ := channel Z (g.leftWitnessWith Z ρ)
    (consistent_truncated_image_ancilla g.eL g.embL g.intoL data hr Z ρ hρ) agree forward.cmi
  let τ := ((s.restriction hVW).ancilla Z).mapState ω
  have hL : ((s.restriction g.leftCore_subset).ancilla Z).mapState τ = g.leftVisibleWith Z ρ := by
    dsimp only [τ]; rw [←g.read_leftWith,←hwL,s.restriction_trans_ancilla,s.restriction_trans_ancilla]
  have hR : (s.restriction g.rightCore_subset).mapState (Source.ptQ Z τ) = g.rightVisible σ := by
    dsimp only [τ]; rw [←g.read_right,←hwR,Source.ptQ_ancilla,s.restriction_trans,s.restriction_trans]
  have hz : ((s.restriction (hfixed.trans g.leftCore_subset)).ancilla Z).mapState τ =
      ((s.restriction hfixed).ancilla Z).mapState (g.leftVisibleWith Z ρ) := by
    exact (s.restriction_trans_ancilla hfixed g.leftCore_subset Z τ).symm.trans (congrArg ((s.restriction hfixed).ancilla Z).mapState hL)
  refine ⟨τ,witnessedWith g.witness g.visible_subset_witness data hr Z ω hw,hz,hL,hR,?_⟩
  let Ω := relabel (Source.glueEquivAnc g.split Z) ω
  have f : ForwardRecovers F (retainABCChannelTypes.mapState Ω) := by
    rw [←Source.relabel_restriction_left_anc,hwL]; exact forward
  have m : BackwardRecovers G (discardLeftChannel.mapState Ω) := by
    rw [Source.discardLeft_glueEquivAnc,←Source.relabel_restriction_right,hwR]; exact backward
  have core := (erased_visible_formulas ((restriction (H := s.localBasis) (g.exterior_subset noSeam).1).ancilla Z)
    (restriction (H := s.localBasis) (g.exterior_subset noSeam).2) Ω hM hM' f m).1
  have he := g.erasure_of_visible_with noSeam Z ω
  obtain ⟨hAB,hCD⟩ := g.visible_marginals_with noSeam Z τ
  rw [hL] at hAB
  rw [hR] at hCD
  change relabel (g.visibleCoordinatesWith noSeam Z) τ = _ at he
  rw [←he,hAB,hCD] at core
  exact core

end ExtendibilityPaper.SectionEight.BoundaryQuantum
