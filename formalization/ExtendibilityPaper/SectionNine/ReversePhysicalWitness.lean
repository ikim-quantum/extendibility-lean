import ExtendibilityPaper.SectionNine.ReversePhysicalReadout
import ExtendibilityPaper.Quantum.FiniteSelectedReferenceWindow

/-! Certify the two density operators compared by fixed-boundary uniqueness
from a finite correlated reference and a locally consistent glued extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative MicroRecipe WorkingCollar
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily ImmersedConstraints MarkovTensor
universe u
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {Q r : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U V : Set (Ambient d)}
variable (ref : Reference b Q fixed) (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*Q)
variable (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) (hV : Bornology.IsBounded V) (hVU : V⊆U)
variable (hW : InjOn (workingSource H ref.base (8*r) (by positivity)
  (MainScales.constants_working_width_lt hr hs)).map (selectedWitnessRegion b (8*r) fixed (2*r)))
variable (hWV : (workingSource H ref.base (8*r) (by positivity)
  (MainScales.constants_working_width_lt hr hs)).map '' selectedWitnessRegion b (8*r) fixed (2*r)⊆V)
variable {P X : Type*} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
variable (e : X ≃ (P × OriginalBasis (H:=H) ref.base))

/-- A finite-window purification supplies the comparison density in the
physical fiber, including its joint spectator/fixed-collar marginal. -/
theorem reference_mem_physicalFiber (ψ : QState (P × H.RegionBasis V hV))
    (hm : (QChannel.traceLeft P _).mapState ψ=(H.restriction hV hU hVU).mapState σ)
    (ρ : QState X) (hread : relabel e ρ =
      ((FiniteSelectedReference.channel ref.base (8*r) (by positivity)
        (MainScales.constants_working_width_lt hr hs) fixed r hV hW hWV).ancilla P).mapState ψ) :
    ρ ∈ physicalFiber ref (BallDataOn.ofFiniteState hU σ) hr hs e
      (((FiniteSelectedReference.collarChannel ref (Region.basePoint ref) (8*r) (by positivity)
         (MainScales.constants_working_width_lt hr hs) r hV hW hWV).ancilla P).mapState ψ) := by
  apply Set.mem_preimage.mpr
  rw [hread]
  exact FiniteSelectedReferenceWindow.channel_mem_relativeStateSetWithAncilla
    (8*r) (by positivity) (MainScales.constants_working_width_lt hr hs) r hU hV hVU σ ref
    (Region.basePoint ref) hW hWV hr (MainScales.constants_reference_le_data hr hs)
    (by linarith) P ψ hm

/-- A positive singly glued state that satisfies the ball tests and gives
the joint collar density puts its actual visible readout in the same fiber. -/
theorem glued_mem_physicalFiber (τ : QState (P × FixedBasis H ref)) (ρ : QState X)
    (η : QState (P × TameSelectedStateFamily.WitnessBasis (H:=H) (8*r) (by positivity)
      (MainScales.constants_working_width_lt hr hs) ref.base fixed r))
    (hη : IsConsistentOn (workingSource H ref.base (8*r) (by positivity)
         (MainScales.constants_working_width_lt hr hs)) (BallDataOn.ofFiniteState hU σ)
       (selectedWitnessRegion b (8*r) fixed (2*r)) r (MainScales.constants_reference_le_data hr hs)
       ((QChannel.traceLeft P _).mapState η))
    (hread : ((TameSelectedStateFamily.witnessReadout (8*r) (by positivity)
       (MainScales.constants_working_width_lt hr hs) fixed r ref.base).ancilla P).mapState η=relabel e ρ)
    (hfix : ((readout H ref (Region.basePoint ref)).ancilla P).mapState (relabel e ρ)=τ) :
    ρ ∈ physicalFiber ref (BallDataOn.ofFiniteState hU σ) hr hs e τ := by
  apply Set.mem_preimage.mpr
  rw [mem_stateSetWithAncilla_iff_witness]
  exact ⟨η,hη,hread,hread.symm ▸ hfix⟩

/-- The singly glued and purified readouts agree on their original physical
site labels. The two positive extensions can use different finite windows. -/
theorem glued_readout_eq_reference {c : Ambient d} {L : ℝ} {hQ : 0<Q} {hL : 4*Q≤L}
    (W : RoundTerminalPath ref c L hQ hL) {micro : ℝ} (hmicro : 0<micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hguard : closedBall 0 W.guard.radius⊆U)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
    (ψ : QState (P × H.RegionBasis V hV))
    (hm : (QChannel.traceLeft P _).mapState ψ=(H.restriction hV hU hVU).mapState σ)
    (ρ η : QState X) (href : relabel e ρ =
      ((FiniteSelectedReference.channel ref.base (8*r) (by positivity)
        (MainScales.constants_working_width_lt hr hs) fixed r hV hW hWV).ancilla P).mapState ψ)
    (γ : QState (P × TameSelectedStateFamily.WitnessBasis (H:=H) (8*r) (by positivity)
      (MainScales.constants_working_width_lt hr hs) ref.base fixed r))
    (hγ : IsConsistentOn (workingSource H ref.base (8*r) (by positivity)
         (MainScales.constants_working_width_lt hr hs)) (BallDataOn.ofFiniteState hU σ)
       (selectedWitnessRegion b (8*r) fixed (2*r)) r (MainScales.constants_reference_le_data hr hs)
       ((QChannel.traceLeft P _).mapState γ))
    (hread : ((TameSelectedStateFamily.witnessReadout (8*r) (by positivity)
       (MainScales.constants_working_width_lt hr hs) fixed r ref.base).ancilla P).mapState γ=relabel e η)
    (hfix : ((readout H ref (Region.basePoint ref)).ancilla P).mapState (relabel e η)=
       ((FiniteSelectedReference.collarChannel ref (Region.basePoint ref) (8*r) (by positivity)
         (MainScales.constants_working_width_lt hr hs) r hV hW hWV).ancilla P).mapState ψ) :
    η=ρ := by
  apply physicalFiber_subsingleton ref W hr hs hU σ hmicro hsmall hguard hσ e _
  · exact glued_mem_physicalFiber ref hr hs hU σ e _ η γ hγ hread hfix
  · exact reference_mem_physicalFiber ref hr hs hU σ hV hVU hW hWV e ψ hm ρ href
end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.reference_mem_physicalFiber,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.glued_mem_physicalFiber,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.glued_readout_eq_reference] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
