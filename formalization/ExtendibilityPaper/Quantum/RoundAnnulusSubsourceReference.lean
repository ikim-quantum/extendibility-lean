import ExtendibilityPaper.Quantum.RoundFiniteAnnulusReference
import ExtendibilityPaper.Quantum.FiniteAnnulusSubsourceReference

/-!
# Constructed round-window references agree on embedded subannuli

The round terminal supplies both its positive finite-window witness and its
admitted reconstruction circuit from proved geometry. Backward transport
therefore constructs an immersed X state whose embedded Y readout equals the
actual finite-window reference. No X state, terminal circuit, quantum witness,
or fixed-readout compatibility is an input to this comparison.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Topology Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.RoundAnnulusSubsourceReference
open Geometry Geometry.RoundAnnulus Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints Geometry.MicroRecipe
universe u uA
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (center : Ambient d) (L R : ℝ) (hR : 0<R) (hL : 4*R≤L)
variable {r : ℝ} (hr : 0<r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
private theorem eight_nonneg {t : ℝ} (ht : 0<t) : 0≤8*t := by linarith

variable {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hX0U : closedBall center L ⊆ U) {micro : ℝ} (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hbuffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8*r))
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
  (standardScheduledConfigurations d micro r))
variable (pX pY : BufferedRegion (terminalReference d center L R hR hL) (8*r) U)
variable (γX : Path pX ⟨Region.basePoint (terminalReference d center L R hR hL),hbuffer⟩)
variable (γY : Path pY ⟨Region.basePoint (terminalReference d center L R hR hL),hbuffer⟩)

/-- This is the existing round-window channel in visible occurrence
coordinates; the physical channel is chosen before the joint reference. -/
def hostChannel : QChannel (RoundFiniteAnnulusReference.WindowBasis H center L)
    (VisibleBasis (H:=H) (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale) pX.val.val) :=
  (fromOriginal (8*r) (eight_nonneg hr)
    (MainScales.constants_working_width_lt hr hscale) pX.val.val).comp
    (RoundFiniteAnnulusReference.channel.{u,uA} H center L R hR hL hr hscale
      hU σ hmicro hsmall hbuffer hdata pX γX)

variable (e : SourceEmbedding
  (workingSource H pY.val.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale))
  (workingSource H pX.val.val (8*r) (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale)))
variable (he : IsEmbedding e.map)
variable (hvisible : e.map '' visibleRegion (boundary d) (8*r) ⊆ visibleRegion (boundary d) (8*r))
variable (hwitness : e.map '' selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r) ⊆
  selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r))
variable (hcollar : PhysicalFixedCollarSubsource.hostCollar
    (terminalReference d center L R hR hL) pY.val e =
  original (boundary d) (8*r) '' (Region.collar (terminalReference d center L R hR hL) pX.val).region)
variable (hYW : InjOn (workingSource H pY.val.val (8*r) (eight_nonneg hr)
  (MainScales.constants_working_width_lt hr hscale)).map
  (selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r)))
variable (hYWV : (workingSource H pY.val.val (8*r) (eight_nonneg hr)
  (MainScales.constants_working_width_lt hr hscale)).map ''
    selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r) ⊆ closedBall center L)

include he hwitness hcollar γY in
/-- The constructed X state has the actual Y finite-window readout. All
terminal witness and circuit hypotheses are discharged by round geometry. -/
theorem subsource_eq_finite_reference
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × RoundFiniteAnnulusReference.WindowBasis H center L))
    (hm : (QChannel.traceLeft A _).mapState ρ =
      (H.restriction isBounded_closedBall hU hX0U).mapState σ) :
    ((SelectedSubsourceReadout.channel e hvisible).ancilla A).mapState
      (((hostChannel.{u,uA} H center L R hR hL hr hscale hU σ hmicro hsmall
        hbuffer hdata pX γX).ancilla A).mapState ρ) =
    ((FiniteSelectedReference.channel pY.val.val (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale) (fixedOuter d) r
      isBounded_closedBall hYW hYWV).ancilla A).mapState ρ := by
  obtain ⟨C,hC,hP⟩ := RoundAnnulusRecovery.exists_terminal_admittedCircuit
    H center L R hR hL hr (MainScales.constants_working_width_lt hr hscale)
    hmicro hsmall hscale hbuffer
  exact FiniteAnnulusSubsourceReference.subsource_eq_finite_reference
    (terminalReference d center L R hR hL) hU σ isBounded_closedBall hX0U
    hr hmicro hsmall hscale hdata γX γY
    (RoundFiniteAnnulusReference.terminal_selected_injOn H center L R hR hL hr hscale)
    (RoundFiniteAnnulusReference.terminal_selected_image_subset_window H center L R hR hL hr hscale)
    e he hvisible hwitness hcollar hYW hYWV hC hP A ρ hm

include he hwitness hcollar γY in
/-- The same equality uses the literal original-source inclusion and the
unchanged round-window backward channel. -/
theorem original_subsource_eq_finite_reference
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × RoundFiniteAnnulusReference.WindowBasis H center L))
    (hm : (QChannel.traceLeft A _).mapState ρ =
      (H.restriction isBounded_closedBall hU hX0U).mapState σ) :
    ((SelectedOriginalSubsource.channel e hvisible).ancilla A).mapState
      (((RoundFiniteAnnulusReference.channel.{u,uA} H center L R hR hL hr hscale
        hU σ hmicro hsmall hbuffer hdata pX γX).ancilla A).mapState ρ) =
    ((FiniteSelectedReference.channel pY.val.val (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale) (fixedOuter d) r
      isBounded_closedBall hYW hYWV).ancilla A).mapState ρ := by
  have hh := subsource_eq_finite_reference H center L R hR hL hr hscale hU σ hX0U
    hmicro hsmall hbuffer hdata pX pY γX γY e he hvisible hwitness hcollar hYW hYWV A ρ hm
  simpa only [hostChannel,QChannel.mapState_ancilla_comp,
    SelectedOriginalSubsource.selected_channel_fromOriginal_ancilla_state] using hh

end ExtendibilityPaper.RoundAnnulusSubsourceReference

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.RoundAnnulusSubsourceReference.hostChannel,
      ``ExtendibilityPaper.RoundAnnulusSubsourceReference.subsource_eq_finite_reference,
      ``ExtendibilityPaper.RoundAnnulusSubsourceReference.original_subsource_eq_finite_reference] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
