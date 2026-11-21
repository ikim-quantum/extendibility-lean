import ExtendibilityPaper.Quantum.FiniteAnnulusReferenceWindow
import ExtendibilityPaper.Quantum.RoundAnnulusRecovery

/-!
# A unique annular reference from an actual finite round window

The round terminal annulus has an embedded completed source, and its selected
witness lies inside the original closed radius-L ball. These geometric facts
are proved rather than supplied. A finite density on the larger data domain
then gives an actual annular state through backward relative transport. The
constructed round strip circuit proves uniqueness of its full joint collar
fiber. The canonical purification uses only the smaller closed-ball window.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Topology Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.RoundFiniteAnnulusReference
open Geometry Geometry.RoundAnnulus Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints Geometry.MicroRecipe
universe u uA
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (center : Ambient d) (L R : ℝ) (hR : 0<R) (hL : 4*R≤L)
variable {r : ℝ} (hr : 0<r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
private theorem eight_nonneg {t : ℝ} (ht : 0<t) : 0≤8*t := by linarith
private theorem two_lt_eight {t : ℝ} (ht : 0<t) : 2*t<8*t := by linarith

/-- The actual completed round annulus is physically embedded, so its
selected host has injective physical labels. -/
theorem terminal_selected_injOn :
    InjOn (workingSource H (terminalPoint d center L R hR hL) (8*r)
      (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale)).map
      (selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r)) := by
  have haR := MainScales.constants_working_width_lt hr hscale
  have he : IsEmbedding (workingSource H (terminalPoint d center L R hR hL) (8*r)
      (eight_nonneg hr) haR).map :=
    isEmbedding_completedPhysicalMap d center L (2*R) (by linarith) (by linarith)
      (8*r) (eight_nonneg hr) (by linarith)
  exact he.injective.injOn

/-- The whole positive selected witness, including the moving inner
exterior collar, stays in the original closed round reference window. -/
theorem terminal_selected_image_subset_window :
    (workingSource H (terminalPoint d center L R hR hL) (8*r)
      (eight_nonneg hr) (MainScales.constants_working_width_lt hr hscale)).map ''
      selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r) ⊆ closedBall center L := by
  have haR := MainScales.constants_working_width_lt hr hscale
  have himage : (workingSource H (terminalPoint d center L R hR hL) (8*r)
      (eight_nonneg hr) haR).map ''
      selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r) =
        {x | L-2*R-2*r < dist x center ∧ dist x center ≤ L} :=
    completedPhysicalMap_image_selectedWitnessRegion d center L (2*R) (8*r) (2*r)
      (by linarith) (by linarith) (by positivity) (by linarith) (by linarith)
  rw [himage]
  exact fun _ hx => mem_closedBall.mpr hx.2

/-- The original physical window, with no enlargement to the data domain. -/
abbrev WindowBasis := H.RegionBasis (closedBall center L) isBounded_closedBall

/-- The endpoint fixed-collar density is selected by this one physical
channel before a spectator or joint state is supplied. -/
def collarChannel : QChannel (WindowBasis H center L)
    (TameRelativeStateFamily.FixedBasis H (terminalReference d center L R hR hL)) :=
  FiniteSelectedReference.collarChannel (terminalReference d center L R hR hL)
    (Region.basePoint (terminalReference d center L R hR hL)) (8*r) (eight_nonneg hr)
    (MainScales.constants_working_width_lt hr hscale) r isBounded_closedBall
    (terminal_selected_injOn H center L R hR hL hr hscale)
    (terminal_selected_image_subset_window H center L R hR hL hr hscale)

variable {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hX0U : closedBall center L ⊆ U) {micro : ℝ} (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hbuffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8*r))
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
  (standardScheduledConfigurations d micro r))
variable (p : BufferedRegion (terminalReference d center L R hR hL) (8*r) U)
variable (γ : Path p ⟨Region.basePoint (terminalReference d center L R hR hL),hbuffer⟩)

/-- One actual channel carries the finite round-window reference back to
the immersed annulus, with the U-buffered path and original U-ball data. -/
def channel : QChannel (WindowBasis H center L) (OriginalBasis (H:=H) p.val.val) :=
  FiniteAnnulusReferenceWindow.channel.{u,0,0,uA} (terminalReference d center L R hR hL)
    hU σ isBounded_closedBall hr hmicro hsmall hscale hdata γ
    (terminal_selected_injOn H center L R hR hL hr hscale)
    (terminal_selected_image_subset_window H center L R hR hL hr hscale)

/-- Membership is derived from the supplied finite density and actual round
geometry, without an initial annular witness or a circuit premise. -/
theorem channel_mem_relativeStateSetWithAncilla
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × WindowBasis H center L))
    (hm : (QChannel.traceLeft A _).mapState ρ =
      (H.restriction isBounded_closedBall hU hX0U).mapState σ) :
    ((channel.{u,uA} H center L R hR hL hr hscale hU σ hmicro hsmall hbuffer hdata p γ).ancilla A).mapState ρ ∈
      TameRelativeStateFamily.stateSetWithAncilla (terminalReference d center L R hR hL)
        (BallDataOn.ofFiniteState (R:=R) hU σ) (8*r) (eight_nonneg hr)
        (MainScales.constants_working_width_lt hr hscale) hr
        (MainScales.constants_reference_le_data hr hscale) (two_lt_eight hr) A
        (((collarChannel H center L R hR hL hr hscale).ancilla A).mapState ρ) p.val :=
  FiniteAnnulusReferenceWindow.channel_mem_relativeStateSetWithAncilla
    (terminalReference d center L R hR hL) hU σ isBounded_closedBall hX0U
    hr hmicro hsmall hscale hdata γ
    (terminal_selected_injOn H center L R hR hL hr hscale)
    (terminal_selected_image_subset_window H center L R hR hL hr hscale) A ρ hm

include hmicro hsmall hbuffer hdata γ in
/-- The actual finite joint reference gives a nonempty joint relative fiber. -/
theorem relativeStateSetWithAncilla_nonempty
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × WindowBasis H center L))
    (hm : (QChannel.traceLeft A _).mapState ρ =
      (H.restriction isBounded_closedBall hU hX0U).mapState σ) :
    (TameRelativeStateFamily.stateSetWithAncilla (terminalReference d center L R hR hL)
      (BallDataOn.ofFiniteState (R:=R) hU σ) (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (two_lt_eight hr) A
      (((collarChannel H center L R hR hL hr hscale).ancilla A).mapState ρ) p.val).Nonempty :=
  ⟨_,channel_mem_relativeStateSetWithAncilla H center L R hR hL hr hscale hU σ hX0U
    hmicro hsmall hbuffer hdata p γ A ρ hm⟩

include hmicro hsmall hbuffer hdata γ in
/-- Existence comes from the finite reference; uniqueness comes from the
proved round strip circuit and the same actual relative path. -/
theorem existsUnique_relativeState
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × WindowBasis H center L))
    (hm : (QChannel.traceLeft A _).mapState ρ =
      (H.restriction isBounded_closedBall hU hX0U).mapState σ) :
    ∃! ψ, ψ ∈ TameRelativeStateFamily.stateSetWithAncilla (terminalReference d center L R hR hL)
      (BallDataOn.ofFiniteState (R:=R) hU σ) (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (two_lt_eight hr) A
      (((collarChannel H center L R hR hL hr hscale).ancilla A).mapState ρ) p.val := by
  refine ⟨((channel.{u,uA} H center L R hR hL hr hscale hU σ hmicro hsmall hbuffer hdata p γ).ancilla A).mapState ρ,
    channel_mem_relativeStateSetWithAncilla H center L R hR hL hr hscale hU σ hX0U
      hmicro hsmall hbuffer hdata p γ A ρ hm,?_⟩
  intro ψ hψ
  exact RoundAnnulusRecovery.relative_subsingleton_along_path H center L R hR hL hr
    (BallDataOn.ofFiniteState (R:=R) hU σ) hmicro hsmall hscale hbuffer hdata p γ A _ hψ
      (channel_mem_relativeStateSetWithAncilla H center L R hR hL hr hscale hU σ hX0U
        hmicro hsmall hbuffer hdata p γ A ρ hm)

include hmicro hsmall hbuffer hdata γ in
/-- Purifying only the original closed-ball marginal already supplies an
actual unique joint relative state; no quantum witness at the annulus is given. -/
theorem canonical_existsUnique_relativeState :
    ∃! ψ, ψ ∈ TameRelativeStateFamily.stateSetWithAncilla (terminalReference d center L R hR hL)
      (BallDataOn.ofFiniteState (R:=R) hU σ) (8*r) (eight_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (two_lt_eight hr)
      (WindowBasis H center L)
      (((collarChannel H center L R hR hL hr hscale).ancilla (WindowBasis H center L)).mapState
        ((H.restriction isBounded_closedBall hU hX0U).mapState σ).purification) p.val := by
  apply existsUnique_relativeState H center L R hR hL hr hscale hU σ hX0U
    hmicro hsmall hbuffer hdata p γ (WindowBasis H center L)
    ((H.restriction isBounded_closedBall hU hX0U).mapState σ).purification
  exact QState.ext (canonicalPurification_marginal
    ((H.restriction isBounded_closedBall hU hX0U).mapState σ))

end ExtendibilityPaper.RoundFiniteAnnulusReference

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.RoundFiniteAnnulusReference.terminal_selected_injOn,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.terminal_selected_image_subset_window,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.channel,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.channel_mem_relativeStateSetWithAncilla,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.relativeStateSetWithAncilla_nonempty,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.existsUnique_relativeState,
      ``ExtendibilityPaper.RoundFiniteAnnulusReference.canonical_existsUnique_relativeState] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
