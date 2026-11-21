import ExtendibilityPaper.MainRelativeTransport
import ExtendibilityPaper.Quantum.FiniteSelectedReferenceWindow
import ExtendibilityPaper.Quantum.PhysicalFixedCollarReference

/-!
# Annular states from a reference window inside a larger data domain

The joint reference lives on the smaller physical window V, with marginal
obtained from the supplied density on U. Consistency is tested against the
original U-ball data and full U-buffered path. The same backward path channel
produces an actual positive selected annular state. No extension of the joint
reference or its purification to U is introduced; the purification window
and the spectator remain the supplied smaller ones.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.FiniteAnnulusReferenceWindow
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel ImmersedConstraints

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U V : Set (Ambient d)}
variable (F : Reference b R fixed) (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hV : Bornology.IsBounded V) (hVU : V⊆U)
variable (hr : 0<r) (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
private theorem eight_nonneg {t : ℝ} (h : 0<t) : 0≤8*t := by linarith
private theorem two_lt_eight {t : ℝ} (h : 0<t) : 2*t<8*t := by linarith
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ) (standardScheduledConfigurations d micro r))
variable {p q : BufferedRegion F (8*r) U} (γ : Path p q)
variable (hW : InjOn (workingSource H q.val.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale)).map
  (WorkingCollar.selectedWitnessRegion b (8*r) fixed (2*r)))
variable (hWV : (workingSource H q.val.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale)).map ''
  WorkingCollar.selectedWitnessRegion b (8*r) fixed (2*r) ⊆ V)

/-- One actual physical channel, chosen before the spectator and its joint
state, transports the finite endpoint reference to the initial annulus. -/
def channel : QChannel (H.RegionBasis V hV) (OriginalBasis (H:=H) p.val.val) :=
  (((TameSelectedTransport.bufferedTransport.{u,v,w,uA} (BallDataOn.ofFiniteState (R:=R) hU σ) F.base fixed
    hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
      (γ.map (TameRelativePointBridge.bufferedHomeomorph F (8*r) U).continuous)).backward).comp
    (FiniteSelectedReference.channel q.val.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) fixed r hV hW hWV)

/-- Actual relative-fiber membership comes from the endpoint finite density
and the backward transport, including every joint spectator correlation. -/
theorem channel_mem_relativeStateSetWithAncilla
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis V hV))
    (hρ : (QChannel.traceLeft A _).mapState ρ = (H.restriction hV hU hVU).mapState σ) :
    ((channel.{u,v,w,uA} F hU σ hV hr hmicro hsmall hscale hdata γ hW hWV).ancilla A).mapState ρ ∈
      TameRelativeStateFamily.stateSetWithAncilla F (BallDataOn.ofFiniteState (R:=R) hU σ) (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) hr (MainScales.constants_reference_le_data hr hscale) (two_lt_eight hr) A
        (((FiniteSelectedReference.collarChannel F q.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) r hV hW hWV).ancilla A).mapState ρ)
        p.val := by
  let τ := ((FiniteSelectedReference.collarChannel F q.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) r hV hW hWV).ancilla A).mapState ρ
  let T := TameRelativeTransport.bufferedRelativeTransport F (BallDataOn.ofFiniteState (R:=R) hU σ) hr hmicro hsmall hscale hdata A τ
  have hseed := FiniteSelectedReferenceWindow.channel_mem_relativeStateSetWithAncilla
    (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) r hU hV hVU σ F q.val hW hWV hr (MainScales.constants_reference_le_data hr hscale) (two_lt_eight hr) A ρ hρ
  have hmem := (T.transport.comparison γ).backward_mem _ hseed
  rw [TameRelativeTransport.bufferedRelativeTransport_backward] at hmem
  simpa only [channel,QChannel.mapState_ancilla_comp] using hmem

theorem channel_mem_stateSetWithAncilla
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis V hV))
    (hρ : (QChannel.traceLeft A _).mapState ρ = (H.restriction hV hU hVU).mapState σ) :
    ((channel.{u,v,w,uA} F hU σ hV hr hmicro hsmall hscale hdata γ hW hWV).ancilla A).mapState ρ ∈
      statesA (BallDataOn.ofFiniteState (R:=R) hU σ) fixed hr (MainScales.constants_working_width_lt hr hscale) (MainScales.constants_reference_le_data hr hscale) p.val.val A :=
  (channel_mem_relativeStateSetWithAncilla F hU σ hV hVU hr hmicro hsmall hscale hdata γ hW hWV A ρ hρ).1

/-- The complete fixed-collar density is exactly the original finite
endpoint readout; no replacement of the joint state is made. -/
theorem channel_fixed_readout
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis V hV))
    (hρ : (QChannel.traceLeft A _).mapState ρ = (H.restriction hV hU hVU).mapState σ) :
    ((TameRelativeStateFamily.readout H F p.val).ancilla A).mapState
      (((channel.{u,v,w,uA} F hU σ hV hr hmicro hsmall hscale hdata γ hW hWV).ancilla A).mapState ρ) =
      ((FiniteSelectedReference.collarChannel F q.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) r hV hW hWV).ancilla A).mapState ρ :=
  (channel_mem_relativeStateSetWithAncilla F hU σ hV hVU hr hmicro hsmall hscale hdata γ hW hWV A ρ hρ).2

/-- The retained physical joint collar state is the literal partial trace
inside the smaller reference window V, not a purification of the data on U. -/
theorem channel_physical_fixed_readout
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis V hV))
    (hρ : (QChannel.traceLeft A _).mapState ρ = (H.restriction hV hU hVU).mapState σ) :
    ((PhysicalFixedCollar.toPhysical H F).ancilla A).mapState
      (((TameRelativeStateFamily.readout H F p.val).ancilla A).mapState
        (((channel.{u,v,w,uA} F hU σ hV hr hmicro hsmall hscale hdata γ hW hWV).ancilla A).mapState ρ)) =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hV
        (PhysicalFixedCollarReference.physicalRegion_subset F q.val (8*r) (eight_nonneg hr)
          (MainScales.constants_working_width_lt hr hscale) r hWV)).ancilla A).mapState ρ := by
  rw [channel_fixed_readout F hU σ hV hVU hr hmicro hsmall hscale hdata γ hW hWV A ρ hρ]
  exact PhysicalFixedCollarReference.toPhysical_collarChannel_ancilla_state
    F q.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale)
    r hV hW hWV A ρ

include hmicro hsmall hdata γ in
/-- Every supplied finite joint extension therefore gives a nonempty actual
relative fiber at the immersed annulus. -/
theorem relativeStateSetWithAncilla_nonempty
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis V hV))
    (hρ : (QChannel.traceLeft A _).mapState ρ = (H.restriction hV hU hVU).mapState σ) :
    (TameRelativeStateFamily.stateSetWithAncilla F (BallDataOn.ofFiniteState (R:=R) hU σ) (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) hr (MainScales.constants_reference_le_data hr hscale) (two_lt_eight hr) A
      (((FiniteSelectedReference.collarChannel F q.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) r hV hW hWV).ancilla A).mapState ρ)
      p.val).Nonempty :=
  ⟨_,channel_mem_relativeStateSetWithAncilla F hU σ hV hVU hr hmicro hsmall hscale hdata γ hW hWV A ρ hρ⟩

/-- Extract a positive selected witness at X from the constructed state.
It is a consequence of the finite reference and transport, not an input. -/
theorem exists_selected_witness
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis V hV))
    (hρ : (QChannel.traceLeft A _).mapState ρ = (H.restriction hV hU hVU).mapState σ) :
    ∃ witness : QState (A × TameSelectedStateFamily.WitnessBasis (H:=H) (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) p.val.val fixed r),
      witness ∈ TameSelectedStateFamily.witnessSetWithAncilla (BallDataOn.ofFiniteState (R:=R) hU σ) (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) A fixed r (MainScales.constants_reference_le_data hr hscale) p.val.val ∧
      ((TameSelectedStateFamily.witnessReadout (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) fixed r p.val.val).ancilla A).mapState witness =
        ((channel.{u,v,w,uA} F hU σ hV hr hmicro hsmall hscale hdata γ hW hWV).ancilla A).mapState ρ := by
  exact (TameSelectedStateFamily.mem_stateSetWithAncilla_iff (BallDataOn.ofFiniteState (R:=R) hU σ) (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) A fixed hr (MainScales.constants_reference_le_data hr hscale) (two_lt_eight hr)
    p.val.val _).mp
      (channel_mem_stateSetWithAncilla F hU σ hV hVU hr hmicro hsmall hscale hdata γ hW hWV A ρ hρ)

include hmicro hsmall hdata γ in
/-- The canonical purification of its smaller-window marginal supplies an
actual nonempty joint relative fiber, without any additional quantum input. -/
theorem canonical_relativeStateSetWithAncilla_nonempty :
    (TameRelativeStateFamily.stateSetWithAncilla F (BallDataOn.ofFiniteState (R:=R) hU σ)
      (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (two_lt_eight hr)
      (H.RegionBasis V hV)
      (((FiniteSelectedReference.collarChannel F q.val (8*r) (eight_nonneg hr)
        (MainScales.constants_working_width_lt hr hscale) r hV hW hWV).ancilla
          (H.RegionBasis V hV)).mapState ((H.restriction hV hU hVU).mapState σ).purification) p.val).Nonempty := by
  apply relativeStateSetWithAncilla_nonempty F hU σ hV hVU hr hmicro hsmall hscale hdata γ hW hWV
    (H.RegionBasis V hV) ((H.restriction hV hU hVU).mapState σ).purification
  exact QState.ext (canonicalPurification_marginal ((H.restriction hV hU hVU).mapState σ))

end ExtendibilityPaper.FiniteAnnulusReferenceWindow

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteAnnulusReferenceWindow.channel,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.channel_mem_relativeStateSetWithAncilla,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.channel_mem_stateSetWithAncilla,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.channel_fixed_readout,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.channel_physical_fixed_readout,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.relativeStateSetWithAncilla_nonempty,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.exists_selected_witness,
      ``ExtendibilityPaper.FiniteAnnulusReferenceWindow.canonical_relativeStateSetWithAncilla_nonempty] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
