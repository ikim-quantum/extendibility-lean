import ExtendibilityPaper.Quantum.TameCollarReconstruction

/-! Algebraic rigidity for the actual tame information-convex family.
The physical channels are given before choosing a spectator. Membership and
deep-readout identities remain explicit premises: this file does not construct
nearby transport, a larger witness, or geometric overlap compatibility.
-/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameTransportRigidity
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe TameStateFamily
open TameCollarReconstruction
universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- The original scale and data hypotheses used by actual collar reconstruction. -/
structure Parameters (data : BallDataOn H U R) (r micro : ℝ) : Prop where
  positive : 0 < r
  scale : 512*r ≤ R
  micro_positive : 0 < micro
  micro_small : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)
  extendible : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)

variable {data : BallDataOn H U R} {r micro : ℝ} (h : Parameters data r micro)

namespace Parameters

/-- This is the actual witness-defined state family, with its correlated spectator. -/
abbrev states (p : Point b R) (A : Type*) [Fintype A] [DecidableEq A] :=
  stateSetWithAncilla data (8*r) (by have := h.positive; linarith)
    (by have := h.positive; have := h.scale; linarith) A h.positive
    (by have := h.positive; have := h.scale; linarith)
    (by have := h.positive; linarith) p

abbrev readout (p : Point b R) := deepReadout (H := H) p h.positive
  (by have := h.positive; have := h.scale; linarith)

/-- Positivity and normalization are supplied by `QState`; actual IC membership
is required independently for both candidate outputs. -/
theorem state_eq_of_deep_eq (p : Point b R) (hbuffer : p.HasDataBuffer U (8*r))
    (A : Type*) [Fintype A] [DecidableEq A]
    {ρ τ : QState (A × OriginalBasis (H := H) p)}
    (hρ : ρ ∈ h.states p A) (hτ : τ ∈ h.states p A)
    (heq : ((h.readout p).ancilla A).mapState ρ = ((h.readout p).ancilla A).mapState τ) :
    ρ = τ :=
  deepReadout_injOn_stateSetWithAncilla p data h.positive h.scale h.micro_positive
    h.micro_small hbuffer h.extendible A hρ hτ heq

/-- Arbitrary state-valued maps into the actual IC agree if their deep marginals
agree. No linearity or positivity assumptions are hidden in membership. -/
theorem maps_eqOn_of_deep_eq {I : Type*} (p : Point b R)
    (hbuffer : p.HasDataBuffer U (8*r))
    (A : Type*) [Fintype A] [DecidableEq A] (S : Set I)
    (f g : I → QState (A × OriginalBasis (H := H) p))
    (hf : MapsTo f S (h.states p A)) (hg : MapsTo g S (h.states p A))
    (heq : ∀ x ∈ S, ((h.readout p).ancilla A).mapState (f x) =
      ((h.readout p).ancilla A).mapState (g x)) : EqOn f g S := by
  intro x hx
  exact h.state_eq_of_deep_eq p hbuffer A (hf hx) (hg hx) (heq x hx)

/-- Actual CPTP representatives preserve positivity automatically; their IC
preservation and joint deep-readout agreement are separate hypotheses. -/
theorem channels_eqOn_of_deep_eq {B : Type*} [Fintype B] [DecidableEq B]
    (p : Point b R) (hbuffer : p.HasDataBuffer U (8*r))
    (F G : QChannel B (OriginalBasis (H := H) p))
    (A : Type*) [Fintype A] [DecidableEq A] (S : StateSet (A × B))
    (hF : MapsTo (F.ancilla A).mapState S (h.states p A))
    (hG : MapsTo (G.ancilla A).mapState S (h.states p A))
    (heq : ∀ ρ ∈ S, ((h.readout p).ancilla A).mapState ((F.ancilla A).mapState ρ) =
      ((h.readout p).ancilla A).mapState ((G.ancilla A).mapState ρ)) :
    EqOn (F.ancilla A).mapState (G.ancilla A).mapState S :=
  h.maps_eqOn_of_deep_eq p hbuffer A S _ _ hF hG heq

/-- A round trip is the identity on admitted joint states when it stays in the
actual IC and preserves its full deep joint marginal. -/
theorem inverse_on_of_deep_eq {B : Type*} [Fintype B] [DecidableEq B]
    (p : Point b R) (hbuffer : p.HasDataBuffer U (8*r))
    (F : QChannel (OriginalBasis (H := H) p) B)
    (G : QChannel B (OriginalBasis (H := H) p))
    (A : Type*) [Fintype A] [DecidableEq A] (T : StateSet (A × B))
    (hF : MapsTo (F.ancilla A).mapState (h.states p A) T)
    (hG : MapsTo (G.ancilla A).mapState T (h.states p A))
    (hdeep : ∀ ρ ∈ h.states p A,
      ((h.readout p).ancilla A).mapState
        ((G.ancilla A).mapState ((F.ancilla A).mapState ρ)) =
      ((h.readout p).ancilla A).mapState ρ) :
    ∀ ρ ∈ h.states p A, (G.ancilla A).mapState ((F.ancilla A).mapState ρ) = ρ := by
  intro ρ hρ
  exact h.state_eq_of_deep_eq p hbuffer A (hG (hF hρ)) hρ (hdeep ρ hρ)

/-- The direct and two-step comparison agree on the IC once actual preservation
and equality of the destination's deep readout have been established. -/
theorem triangle_on_of_deep_eq (p q z : Point b R)
    (hbuffer : z.HasDataBuffer U (8*r))
    (F : QChannel (OriginalBasis (H := H) p) (OriginalBasis (H := H) q))
    (G : QChannel (OriginalBasis (H := H) q) (OriginalBasis (H := H) z))
    (K : QChannel (OriginalBasis (H := H) p) (OriginalBasis (H := H) z))
    (A : Type*) [Fintype A] [DecidableEq A]
    (hF : MapsTo (F.ancilla A).mapState (h.states p A) (h.states q A))
    (hG : MapsTo (G.ancilla A).mapState (h.states q A) (h.states z A))
    (hK : MapsTo (K.ancilla A).mapState (h.states p A) (h.states z A))
    (hdeep : ∀ ρ ∈ h.states p A,
      ((h.readout z).ancilla A).mapState
        ((G.ancilla A).mapState ((F.ancilla A).mapState ρ)) =
      ((h.readout z).ancilla A).mapState ((K.ancilla A).mapState ρ)) :
    ∀ ρ ∈ h.states p A,
      ((G.comp F).ancilla A).mapState ρ = (K.ancilla A).mapState ρ := by
  intro ρ hρ
  rw [QChannel.mapState_ancilla_comp]
  exact h.state_eq_of_deep_eq z hbuffer A (hG (hF hρ)) (hK hρ) (hdeep ρ hρ)

/-- Package both proved inverse equations. The physical representatives F/G
are fixed before A, and no nonemptiness assumption is used. -/
def channelIso_of_deep_roundTrips (p q : Point b R)
    (hp : p.HasDataBuffer U (8*r)) (hq : q.HasDataBuffer U (8*r))
    (F : QChannel (OriginalBasis (H := H) p) (OriginalBasis (H := H) q))
    (G : QChannel (OriginalBasis (H := H) q) (OriginalBasis (H := H) p))
    (A : Type*) [Fintype A] [DecidableEq A]
    (hF : MapsTo (F.ancilla A).mapState (h.states p A) (h.states q A))
    (hG : MapsTo (G.ancilla A).mapState (h.states q A) (h.states p A))
    (hdeepP : ∀ ρ ∈ h.states p A,
      ((h.readout p).ancilla A).mapState
        ((G.ancilla A).mapState ((F.ancilla A).mapState ρ)) =
      ((h.readout p).ancilla A).mapState ρ)
    (hdeepQ : ∀ ρ ∈ h.states q A,
      ((h.readout q).ancilla A).mapState
        ((F.ancilla A).mapState ((G.ancilla A).mapState ρ)) =
      ((h.readout q).ancilla A).mapState ρ) : ChannelIso (h.states p A) (h.states q A) where
  forward := F.ancilla A
  backward := G.ancilla A
  forward_mem := fun _ hρ => hF hρ
  backward_mem := fun _ hρ => hG hρ
  backward_forward := h.inverse_on_of_deep_eq p hp F G A (h.states q A) hF hG hdeepP
  forward_backward := h.inverse_on_of_deep_eq q hq G F A (h.states p A) hG hF hdeepQ

end Parameters
end ExtendibilityPaper.TameTransportRigidity

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameTransportRigidity.Parameters.state_eq_of_deep_eq,
      ``ExtendibilityPaper.TameTransportRigidity.Parameters.maps_eqOn_of_deep_eq,
      ``ExtendibilityPaper.TameTransportRigidity.Parameters.channels_eqOn_of_deep_eq,
      ``ExtendibilityPaper.TameTransportRigidity.Parameters.inverse_on_of_deep_eq,
      ``ExtendibilityPaper.TameTransportRigidity.Parameters.triangle_on_of_deep_eq,
      ``ExtendibilityPaper.TameTransportRigidity.Parameters.channelIso_of_deep_roundTrips] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
