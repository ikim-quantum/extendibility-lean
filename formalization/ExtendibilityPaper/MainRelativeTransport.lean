import ExtendibilityPaper.Quantum.TameSelectedTransport
import ExtendibilityPaper.Quantum.TameRelativeAtlas
import ExtendibilityPaper.Transport.Physical

/-! # Fixed-boundary transport from microscopic extendibility

The reference is the full closed radius-R collar of any union of boundary
components. Exterior consistency witnesses are required only at moving
components. The physical path channels are chosen before any spectator or
prescribed joint collar state, and keep the complete joint readout.
The finite-domain theorem uses only the supplied admitted ball data.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameRelativeTransport
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel Transport
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (F : Reference b R fixed) (data : BallDataOn H U R)
variable (hr : 0 < r) (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))

/-- The selected-witness path assignment preserves the actual reference
readout, including its closed endpoint and every spectator correlation. -/
theorem buffered_preservesReadout (A : Type uA) [Fintype A] [DecidableEq A] :
    ((TameSelectedTransport.bufferedTransportWithAncilla data F.base fixed
      hr hmicro hsmall hscale F.fixed_clopen hdata A).pullback
        (TameRelativePointBridge.buffered F (8*r) U)
        (TameRelativePointBridge.bufferedHomeomorph F (8*r) U).continuous).PreservesReadout
      (fun p => (TameRelativeStateFamily.readout H F p.val).ancilla A) := by
  exact TameRelativeAtlas.quantumPullback_preservesReadout F data hr hmicro hsmall
    (MainScales.constants_transport_bound hr hscale) hdata A

/-- Before prescribing a density, retain the original physical forward and
backward channels and their exact spectator-extension identities. -/
def bufferedPhysicalTransport (A : Type uA) [Fintype A] [DecidableEq A] :
    PhysicalQuantumHomotopyTransport A
      (fun p : BufferedRegion F (8*r) U =>
        statesA data fixed hr (MainScales.constants_working_width_lt hr hscale)
          (MainScales.constants_reference_le_data hr hscale) p.val.val A)
      (fun p => (TameRelativeStateFamily.readout H F p.val).ancilla A) :=
  PhysicalQuantumHomotopyTransport.ofQuantum
    ((TameSelectedTransport.bufferedTransportWithAncilla data F.base fixed
      hr hmicro hsmall hscale F.fixed_clopen hdata A).pullback
        (TameRelativePointBridge.buffered F (8*r) U)
        (TameRelativePointBridge.bufferedHomeomorph F (8*r) U).continuous)
    (fun γ => ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data F.base fixed
      hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
        (γ.map (TameRelativePointBridge.bufferedHomeomorph F (8*r) U).continuous)).forward)
    (fun γ => ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data F.base fixed
      hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
        (γ.map (TameRelativePointBridge.bufferedHomeomorph F (8*r) U).continuous)).backward)
    (fun _γ => TameSelectedTransport.bufferedTransportWithAncilla_forward data F.base fixed
      hr hmicro hsmall hscale F.fixed_clopen hdata A _)
    (fun _γ => TameSelectedTransport.bufferedTransportWithAncilla_backward data F.base fixed
      hr hmicro hsmall hscale F.fixed_clopen hdata A _)
    (buffered_preservesReadout F data hr hmicro hsmall hscale hdata A)

/-- Relative transport on every joint prescribed-readout fiber. A fiber
may be empty; no compatibility or positive witness is assumed globally. -/
def bufferedRelativeTransport (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    PhysicalQuantumHomotopyTransport A
      (fun p : BufferedRegion F (8*r) U =>
        TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
          (MainScales.constants_working_width_lt hr hscale) hr
          (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p.val)
      (fun p => (TameRelativeStateFamily.readout H F p.val).ancilla A) :=
  (bufferedPhysicalTransport F data hr hmicro hsmall hscale hdata A).onFiber τ

/-- Exact forward-channel identity on every operator, with the physical
path assignment chosen before both A and τ. -/
theorem bufferedRelativeTransport_forward (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))
    {p q : BufferedRegion F (8*r) U} (γ : Path p q) :
    ((bufferedRelativeTransport F data hr hmicro hsmall hscale hdata A τ).transport.comparison γ).forward =
      ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data F.base fixed
        hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
        (γ.map (TameRelativePointBridge.bufferedHomeomorph F (8*r) U).continuous)).forward.ancilla A :=
  (bufferedRelativeTransport F data hr hmicro hsmall hscale hdata A τ).forward_eq γ

/-- The inverse uses the same retained physical path representative. -/
theorem bufferedRelativeTransport_backward (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))
    {p q : BufferedRegion F (8*r) U} (γ : Path p q) :
    ((bufferedRelativeTransport F data hr hmicro hsmall hscale hdata A τ).transport.comparison γ).backward =
      ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data F.base fixed
        hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
        (γ.map (TameRelativePointBridge.bufferedHomeomorph F (8*r) U).continuous)).backward.ancilla A :=
  (bufferedRelativeTransport F data hr hmicro hsmall hscale hdata A τ).backward_eq γ

include hmicro hsmall hdata in
/-- The finite-domain relative isomorphism theorem. All paths and homotopies
stay in the exact complete data buffer; no data is extended outside U. -/
theorem hasPhysicalQuantumHomotopyTransport_buffered
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    HasPhysicalQuantumHomotopyTransport A
      (fun p : BufferedRegion F (8*r) U =>
        TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
          (MainScales.constants_working_width_lt hr hscale) hr
          (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p.val)
      (fun p => (TameRelativeStateFamily.readout H F p.val).ancilla A) :=
  ⟨bufferedRelativeTransport F data hr hmicro hsmall hscale hdata A τ⟩

end ExtendibilityPaper.TameRelativeTransport

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameRelativeTransport.buffered_preservesReadout,
      ``ExtendibilityPaper.TameRelativeTransport.bufferedPhysicalTransport,
      ``ExtendibilityPaper.TameRelativeTransport.bufferedRelativeTransport,
      ``ExtendibilityPaper.TameRelativeTransport.bufferedRelativeTransport_forward,
      ``ExtendibilityPaper.TameRelativeTransport.bufferedRelativeTransport_backward,
      ``ExtendibilityPaper.TameRelativeTransport.hasPhysicalQuantumHomotopyTransport_buffered] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
