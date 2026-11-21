import ExtendibilityPaper.Quantum.TameSelectedEmbeddedReferencePath

/-! An embedded selected endpoint inside the original reference window
supplies one physical channel to the initial immersed host. Its backward
transport carries every correlated extension of the given finite reference.
No joint extension to the larger data domain or host nonemptiness is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedEmbeddedSeed
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel ImmersedConstraints
open TameSelectedQuantumChart TameSelectedEmbeddedReferencePath
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U X₀ : Set (Ambient d)}
variable (hU : Bornology.IsBounded U) (hX : Bornology.IsBounded X₀)
variable (σ : H.RegionState U hU) (f : Point b R) (K : Set N)
variable (hr : 0<r) (hmicro : 0<micro)
variable (hsmall : micro≤(MainScales.constants d).microscopic*r)
variable (hscale : r≤(MainScales.constants d).macroscopic*R) (hK : IsClopen K)
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) hU σ)
  (standardScheduledConfigurations d micro r))
variable {q s : BufferedRelativePoint f K (8*r) U} (γ : Path q s)
variable (hs : EmbeddedIn (H:=H) (X₀:=X₀) K hr
  (MainScales.constants_working_width_lt hr hscale) s.val)
local notation "data" => BallDataOn.ofFiniteState (R:=R) hU σ
local notation "hw" => MainScales.constants_working_width_lt hr hscale
local notation "hrR" => MainScales.constants_reference_le_data hr hscale

/-- A single physical channel is chosen before its correlated spectator. -/
def channel : QChannel (H.RegionBasis X₀ hX) (OriginalBasis (H:=H) q.val) :=
  ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data f K hr hmicro hsmall hscale hK hdata).comparison γ).backward.comp
    (reference hX K hr hw s.val hs)

variable (hXU : X₀⊆U) (A : Type uA) [Fintype A] [DecidableEq A]
variable (ρ : QState (A × H.RegionBasis X₀ hX))
variable (hρ : (QChannel.traceLeft A _).mapState ρ=(H.restriction hX hU hXU).mapState σ)

include hρ in
/-- The initial host has a positive selected witness for every correlated
finite reference. This constructs existence rather than assuming it. -/
theorem channel_mem :
    (((channel.{u,v,w,uA} hU hX σ f K hr hmicro hsmall hscale hK hdata γ hs).ancilla A).mapState ρ) ∈
      statesA data K hr hw hrR q.val A := by
  have he := reference_mem hU hX hXU σ K hr hw s.val hs A ρ hρ
  have hb := ((TameSelectedTransport.bufferedTransportWithAncilla data f K hr hmicro hsmall
    hscale hK hdata A).comparison γ).backward_mem _ he
  rw [TameSelectedTransport.bufferedTransportWithAncilla_backward] at hb
  simpa only [channel,QChannel.mapState_ancilla_comp] using hb

include hρ in
/-- Forward transport of the constructed host density recovers the exact
embedded endpoint reference, jointly with the same spectator. -/
theorem forward_channel :
    ((((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data f K hr hmicro hsmall hscale hK hdata).comparison γ).forward).ancilla A).mapState
      (((channel.{u,v,w,uA} hU hX σ f K hr hmicro hsmall hscale hK hdata γ hs).ancilla A).mapState ρ) =
      ((reference hX K hr hw s.val hs).ancilla A).mapState ρ := by
  have he := reference_mem hU hX hXU σ K hr hw s.val hs A ρ hρ
  have hh := ((TameSelectedTransport.bufferedTransportWithAncilla data f K hr hmicro hsmall
    hscale hK hdata A).comparison γ).forward_backward _ he
  rw [TameSelectedTransport.bufferedTransportWithAncilla_forward,
    TameSelectedTransport.bufferedTransportWithAncilla_backward] at hh
  simpa only [channel,QChannel.mapState_ancilla_comp] using hh

end ExtendibilityPaper.TameSelectedEmbeddedSeed
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameSelectedEmbeddedSeed.channel,
      ``ExtendibilityPaper.TameSelectedEmbeddedSeed.channel_mem,
      ``ExtendibilityPaper.TameSelectedEmbeddedSeed.forward_channel] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
