import ExtendibilityPaper.Quantum.StateSet

/-!
# Nonnested replacement through a common positive witness

Visible states are images of one set of genuine density matrices. Two
readouts may overlap without either containing the other. Forward/backward
recovery gives an isomorphism, and three such readouts satisfy coherence on
the visible state set. All reconstruction identities remain explicit inputs;
geometric recovery circuits must establish them before applying this module.
-/

noncomputable section
namespace ExtendibilityPaper

variable {W A B C K : Type*}
variable [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]
variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
variable [Fintype K] [DecidableEq K]

/-- Visible states must have a single positive trace-one witness. -/
def visibleStates (S : StateSet W) (readout : QChannel W A) : StateSet A :=
  readout.mapState '' S

/-- A channel realizes a replacement on every admitted common witness. -/
def Realizes (S : StateSet W) (left : QChannel W A) (right : QChannel W B)
    (R : QChannel A B) : Prop :=
  ∀ σ ∈ S, R.mapState (left.mapState σ) = right.mapState σ

/-- Two actual recovery maps identify possibly nonnested visible regions. -/
def commonWitnessIso (S : StateSet W) (left : QChannel W A) (right : QChannel W B)
    (R : QChannel A B) (L : QChannel B A)
    (hR : Realizes S left right R) (hL : Realizes S right left L) :
    ChannelIso (visibleStates S left) (visibleStates S right) where
  forward := R
  backward := L
  forward_mem := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, (hR σ hσ).symm⟩
  backward_mem := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, (hL σ hσ).symm⟩
  backward_forward := by
    rintro _ ⟨σ, hσ, rfl⟩
    rw [hR σ hσ, hL σ hσ]
  forward_backward := by
    rintro _ ⟨σ, hσ, rfl⟩
    rw [hL σ hσ, hR σ hσ]

/-- Two realizations agree on all admissible visible inputs. -/
theorem Realizes.unique_on_visible {S : StateSet W} {left : QChannel W A}
    {right : QChannel W B} {R L : QChannel A B}
    (hR : Realizes S left right R) (hL : Realizes S left right L)
    (ρ : QState A) (hρ : ρ ∈ visibleStates S left) :
    R.mapState ρ = L.mapState ρ := by
  obtain ⟨σ, hσ, rfl⟩ := hρ
  exact (hR σ hσ).trans (hL σ hσ).symm

theorem Realizes.comp {S : StateSet W} {left : QChannel W A}
    {middle : QChannel W B} {right : QChannel W C}
    {R : QChannel A B} {L : QChannel B C}
    (hR : Realizes S left middle R) (hL : Realizes S middle right L) :
    Realizes S left right (L.comp R) := by
  intro σ hσ
  simp only [QChannel.mapState_comp]
  rw [hR σ hσ, hL σ hσ]

/-- The local triangle/coherence law compares induced actions, not ambient channels. -/
theorem commonWitness_coherence {S : StateSet W}
    {left : QChannel W A} {middle : QChannel W B} {right : QChannel W C}
    {R : QChannel A B} {L : QChannel B C} {T : QChannel A C}
    (hR : Realizes S left middle R) (hL : Realizes S middle right L)
    (hT : Realizes S left right T) (ρ : QState A) (hρ : ρ ∈ visibleStates S left) :
    L.mapState (R.mapState ρ) = T.mapState ρ :=
  (hR.comp hL).unique_on_visible hT ρ hρ

/-- Preserve a complete joint readout, e.g. the spectator together with its fixed collar. -/
theorem Realizes.preserves_readout {S : StateSet W}
    {left : QChannel W A} {right : QChannel W B} {R : QChannel A B}
    (hR : Realizes S left right R) (readA : QChannel A K) (readB : QChannel B K)
    (hread : ∀ σ ∈ S, readB.mapState (right.mapState σ) =
      readA.mapState (left.mapState σ))
    (ρ : QState A) (hρ : ρ ∈ visibleStates S left) :
    readB.mapState (R.mapState ρ) = readA.mapState ρ := by
  obtain ⟨σ, hσ, rfl⟩ := hρ
  rw [hR σ hσ, hread σ hσ]

end ExtendibilityPaper
