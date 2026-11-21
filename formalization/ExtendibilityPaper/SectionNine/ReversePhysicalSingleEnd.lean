import ExtendibilityPaper.SectionNine.ReversePhysicalCapReference
import ExtendibilityPaper.SectionNine.BridgeHalfGeometry

/-! A vacuum on a single marked bridge end suffices for the whole signed
overlap of the cut cap. The Section 8 output simultaneously has the
explicit cap attachment channel, a positive witness, and the finite
purification on the protected cap occurrences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3000000
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open SectionEight SectionEight.BoundaryQuantum ImmersedConstraints FiniteEmbeddedWitness
open MarkovTensor MarkovGluing
variable {E L B X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace L] [CompactSpace L] [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [CompactSpace X]
  {sL : Source H L} {sB : Source H B} {s : Source H X}
  {VL WL : Set L} {VB WB : Set B} {V W : Set X} {r R : ℝ}
  (g : Placement sL sB s VL WL VB WB V W r)
local notation "CL" => g.eL.map '' VL
local notation "CR" => g.eR.map '' VB
local notation "ML" => g.eL.map '' g.cutL
local notation "MR" => g.eR.map '' g.cutR

/-- The preimage of the truncated witness overlap in the incoming bridge
parent. Its image is exactly the common occurrence register. -/
def bridgeOverlap : Set B := g.cutR ∩ g.eR.map ⁻¹' ML

theorem bridgeOverlap_image : g.eR.map '' bridgeOverlap g = ML ∩ MR := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hx⟩,rfl⟩
    exact ⟨hx,⟨y,hy,rfl⟩⟩
  · rintro ⟨hx,y,hy,rfl⟩
    exact ⟨y,⟨hy,hx⟩,rfl⟩

variable {D U : Set E} (hD : Bornology.IsBounded D) (hU : Bornology.IsBounded U) (hDU : D⊆U)
variable (hL : InjOn sL.map WL) (hLD : sL.map '' WL⊆D)
variable (σ : H.RegionState U hU)
universe z
variable (P : Type z) [Fintype P] [DecidableEq P] (ψ : QState (P × H.RegionBasis D hD))
  (hm : Source.ptQ P ψ=(H.restriction hD hU hDU).mapState σ)
local notation "ρ" => (((toSource sL hL hD hLD).ancilla P).mapState ψ)
variable (ω : sB.RegionState WB)
variable {A : Set B} (hAW : A⊆WB) (hA : InjOn sB.map A) (hAU : sB.map '' A⊆U)
  (hsigned : bridgeOverlap g ⊆ A)
  (hv : (sB.restriction hAW).mapState ω=(toSource sB hA hU hAU).mapState σ)

include hm hsigned hv in
/-- The vacuum on the whole chosen annular end implies seam agreement of
the input witnesses even when the other bridge end has the same image. -/
theorem seam_agree_of_single_end :
    s.SeamAgree ML MR (Source.ptQ P (g.leftWitnessWith P ρ)) (g.rightWitness ω) := by
  let K := bridgeOverlap g
  have hKR : K⊆g.cutR := inter_subset_left
  have hvK : (sB.restriction hKR).mapState ((sB.restriction g.intoR).mapState ω)=
      (toSource sB (hA.mono hsigned) hU ((image_mono hsigned).trans hAU)).mapState σ := by
    rw [sB.restriction_trans,←restriction_toSource sB hA hU hAU hsigned σ,←hv,sB.restriction_trans]
  have hright := BridgeAttachment.push_restriction_vacuum hU g.eR hKR (hA.mono hsigned)
    ((image_mono hsigned).trans hAU) σ ((sB.restriction g.intoR).mapState ω) hvK
  have hleft : Source.ptQ P (g.leftWitnessWith P ρ)=
      (toSource s (BridgeAttachment.push_injective g.eL (hL.mono g.intoL)) hU
        (BridgeAttachment.push_enclosed g.eL ((image_mono g.intoL).trans (hLD.trans hDU)))).mapState σ := by
    unfold Placement.leftWitnessWith
    rw [Source.ptQ_ancilla,Source.ptQ_ancilla,Source.ptQ_ancilla,hm,
      FiniteEmbeddedReferenceWindow.toSource_restrict]
    have hcut := BridgeAttachment.push_restriction_vacuum hU g.eL g.intoL (hL.mono g.intoL)
      ((image_mono g.intoL).trans (hLD.trans hDU)) σ ((toSource sL hL hU (hLD.trans hDU)).mapState σ)
      (restriction_toSource sL hL hU (hLD.trans hDU) g.intoL σ)
    rw [g.eL.restriction_toTarget_state] at hcut
    exact hcut
  apply BridgeAttachment.half_agreement_from_embedded_readouts hU inter_subset_left inter_subset_right
    (Subset.rfl : ML⊆ML) (image_mono hKR) (s.regionSites_mono inter_subset_left)
    (s.regionSites_mono (bridgeOverlap_image g).symm.subset)
    (BridgeAttachment.push_injective g.eL (hL.mono g.intoL))
    (BridgeAttachment.push_injective g.eR (hA.mono hsigned))
    (BridgeAttachment.push_enclosed g.eL ((image_mono g.intoL).trans (hLD.trans hDU)))
    (BridgeAttachment.push_enclosed g.eR ((image_mono hsigned).trans hAU)) σ _ _ ?_ hright
  apply Eq.trans _ hleft
  apply QState.ext
  exact FiniteSystem.restriction_self _

variable (hr : r≤R)
variable (F : QChannel (s.RegionBasis g.B) (s.RegionBasis g.B × s.RegionBasis g.C))
local notation "data" => (BallDataOn.ofFiniteState (R:=R) hU σ)
local notation "D₀" => s.RegionBasis (CR \ g.C)

include hm hsigned hv in
/-- A single bridge witness with its chosen vacuum end yields the actual
channel formula and the entire cap-plus-spectator density on the host. -/
theorem exists_single_end_gluing (noSeam : Disjoint (s.regionSites CL) (s.regionSites CR))
    (hglue : PurifiedCapGluingWith.{_,_,_,_,z,_} g noSeam data hr F)
    (hω : IsConsistentOn sB data WB r hr ω) :
    ∃ (γ : QState (P × s.RegionBasis V)) (hc : InjOn s.map CL) (hCD : s.map '' CL⊆D),
      γ∈(constraints s data W r hr).informationConvexWithAncilla P
        (s.regionSites_mono g.visible_subset_witness) ∧
      ((s.restriction g.leftCore_subset).ancilla P).mapState γ=
        ((toSource s hc hD hCD).ancilla P).mapState ψ ∧
      let cap := relabel (g.leftCoordinatesWith P) (g.leftVisibleWith P ρ)
      let bridge := relabel g.rightCoordinates (g.rightVisible ω)
      groupLeft (groupLeft (relabel (g.visibleCoordinatesWith noSeam P) γ)) =
        (amplifyLeft (C:=D₀) (fromVisibleLeft F cap)).mapState bridge := by
  have hρ := FiniteEmbeddedReferenceWindow.toSource_mem_witnessStatesWithAncilla sL hL hU hD hDU hLD σ hr P ψ hm
  have hag := seam_agree_of_single_end g hD hU hDU hL hLD σ P ψ hm ω hAW hA hAU hsigned hv
  obtain ⟨γ,hγ,_,hc,_,hform⟩ := hglue P ρ ω hρ hω hag (fixed:=CL) Subset.rfl
  obtain ⟨hi,hd,hlabel⟩ := cap_visible_with_reference g hD hL hLD P ψ
  exact ⟨γ,hi,hd,hγ,hc.trans hlabel,hform⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_single_end_gluing do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
