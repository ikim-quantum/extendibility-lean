import ExtendibilityPaper.SectionNine.ReversePhysicalCapGluing
import ExtendibilityPaper.SectionNine.ReversePhysicalNativeMarginal
import ExtendibilityPaper.Quantum.FiniteEmbeddedSourceNaturality

/-! The cap input to relative gluing is the pullback of the actual
finite purification. Its complete protected marginal is the physical
restriction on the glued host's cap occurrences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open SectionEight SectionEight.BoundaryQuantum ImmersedConstraints FiniteEmbeddedWitness
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {L B X : Type*} [TopologicalSpace L] [CompactSpace L]
  [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [CompactSpace X]
  {sL : Source H L} {sB : Source H B} {s : Source H X}
  {VL WL : Set L} {VB WB : Set B} {V W : Set X} {r : ℝ}
  (g : Placement sL sB s VL WL VB WB V W r)
local notation "CL" => (g.eL.map '' VL)

/-- A cap source factor and its image in the glued source have identical
physical spin labels, including multiplicities in the rest of the host. -/
theorem push_finite_cap_with (e : SourceEmbedding sL s) {K : Set L}
    (hi : InjOn s.map (e.map '' K)) {D : Set E} (hD : Bornology.IsBounded D)
    (hKD : s.map '' (e.map '' K)⊆D) (P : Type*) [Fintype P] [DecidableEq P]
    (ψ : QState (P × H.RegionBasis D hD)) :
    ((e.toTarget K).ancilla P).mapState
      (((toSource sL (FiniteEmbeddedSourceNaturality.source_injOn e K hi) hD
        (FiniteEmbeddedSourceNaturality.source_image_subset e K hKD)).ancilla P).mapState ψ)=
      ((toSource s hi hD hKD).ancilla P).mapState ψ := by
  have h := FiniteEmbeddedSourceNaturality.fromTarget_toSource_ancilla_state e K hi hD hKD P ψ
  exact (congrArg ((e.toTarget K).ancilla P).mapState h.symm).trans (e.toTarget_fromTarget_ancilla_state K P _)

/-- The protected cap of the actual Section 8 output has the full joint
density supplied by the finite exterior purification. -/
theorem cap_visible_with_reference {D : Set E} (hD : Bornology.IsBounded D)
    (hW : InjOn sL.map WL) (hWD : sL.map '' WL⊆D)
    (P : Type*) [Fintype P] [DecidableEq P] (ψ : QState (P × H.RegionBasis D hD)) :
    ∃ (hC : InjOn s.map CL) (hCD : s.map '' CL⊆D),
      g.leftVisibleWith P (((toSource sL hW hD hWD).ancilla P).mapState ψ)=
        ((toSource s hC hD hCD).ancilla P).mapState ψ := by
  have hVW : VL⊆WL := g.deepL.trans g.intoL
  have hC : InjOn s.map CL := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact congrArg g.eL.map (hW (hVW hx) (hVW hy) ((g.eL.physical _).symm.trans (he.trans (g.eL.physical _))))
  have hCD : s.map '' CL⊆D := by
    rw [FiniteEmbeddedSourceNaturality.physical_image]
    exact (image_mono hVW).trans hWD
  refine ⟨hC,hCD,?_⟩
  unfold Placement.leftVisibleWith
  rw [restriction_toSource_ancilla]
  exact push_finite_cap_with g.eL hC hD hCD P ψ
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.cap_visible_with_reference do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
