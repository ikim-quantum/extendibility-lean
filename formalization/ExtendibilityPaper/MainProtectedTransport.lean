import ExtendibilityPaper.MainTransportAncilla
import ExtendibilityPaper.Quantum.TameProtectedAtlas

/-!
# Full-witness transport with an arbitrary protected boundary subset

Stationarity on an open source neighborhood protects the complete closed
inner collar, jointly with every finite spectator. The state sets retain
the full exterior consistency witness, including beyond the protected part.
Their prescribed-readout fibers use precisely the physical path channels
already constructed by the main tame transport theorem.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameProtectedTransport
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameNearbyBidirectional TameQuantumChart Transport
open ProtectedInnerCollarReadout TameProtectedAtlas
universe u v w uX uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {X : Type uX} [TopologicalSpace X]
variable (data : BallDataOn H U R) (hr : 0 < r) (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
variable (F : X → BufferedPoint b R (8*r) U) (hF : Continuous F)
variable (x₀ : X) (K : Set N) {width : ℝ} (hw0 : 0 ≤ width) (hwidth : width < R)
variable {O : Set M} (hO : IsOpen O) (hKO : b.inclusion '' K ⊆ O)
variable (hfixed : ∀ x, EqOn (F x).val.f.map (F x₀).val.f.map O)
include hmicro hsmall hdata hF hw0

/-- The original ambient path assignment preserves the full joint collar
readout along every stationary family. The chosen channels have no
protected-subset, collar-width, or prescribed-state argument. -/
theorem buffered_preservesReadout (A : Type uA) [Fintype A] [DecidableEq A] :
    ((TameTransport.bufferedTransportWithAncilla data hr hmicro hsmall hscale hdata A).pullback F hF).PreservesReadout
        (fun x => (familyReadout H F x₀ K hwidth hO hKO hfixed x).ancilla A) := by
  let hm := MainScales.constants_transport_bound hr hscale
  exact (atlasWithAncilla data hr hmicro hsmall hm hdata A).quantumPullback_preservesReadout
    (atlasRepresentativeWithAncilla data hr hmicro hsmall hm hdata A)
    (atlasRepresentativeWithAncilla_toEquiv data hr hmicro hsmall hm hdata A)
    F hF (fun x => (familyReadout H F x₀ K hwidth hO hKO hfixed x).ancilla A)
    (locallyPreservesReadout data hr hmicro hsmall hm hdata F hF x₀ K hw0 hwidth hO hKO hfixed A)

/-- Coherent protected-fiber transport, using the existing ambient
physical assignment before choosing any protected data or spectator. -/
def bufferedProtectedTransport (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × CollarBasis H (F x₀).val K width)) :
    QuantumHomotopyTransport (fun x =>
      (statesA data hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) (F x).val A).fiber
        ((familyReadout H F x₀ K hwidth hO hKO hfixed x).ancilla A) τ) :=
  ((TameTransport.bufferedTransportWithAncilla data hr hmicro hsmall hscale hdata A).pullback F hF).onFiber
      (fun x => (familyReadout H F x₀ K hwidth hO hKO hfixed x).ancilla A)
      (buffered_preservesReadout data hr hmicro hsmall hscale hdata
        F hF x₀ K hw0 hwidth hO hKO hfixed A) τ

/-- Exact equality of physical channels on all operators: the protected
forward channel is the spectator extension of the original path channel. -/
theorem bufferedProtectedTransport_forward (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × CollarBasis H (F x₀).val K width))
    {x y : X} (γ : Path x y) :
    ((bufferedProtectedTransport data hr hmicro hsmall hscale hdata
      F hF x₀ K hw0 hwidth hO hKO hfixed A τ).comparison γ).forward =
      ((TameTransport.bufferedTransport.{u,v,w,uA} data hr hmicro hsmall hscale hdata).comparison (γ.map hF)).forward.ancilla A :=
  TameTransport.bufferedTransportWithAncilla_forward data hr hmicro hsmall hscale hdata A _

/-- The same identity holds for the chosen physical inverse channel. -/
theorem bufferedProtectedTransport_backward (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × CollarBasis H (F x₀).val K width))
    {x y : X} (γ : Path x y) :
    ((bufferedProtectedTransport data hr hmicro hsmall hscale hdata
      F hF x₀ K hw0 hwidth hO hKO hfixed A τ).comparison γ).backward =
      ((TameTransport.bufferedTransport.{u,v,w,uA} data hr hmicro hsmall hscale hdata).comparison (γ.map hF)).backward.ancilla A :=
  TameTransport.bufferedTransportWithAncilla_backward data hr hmicro hsmall hscale hdata A _

/-- The full-witness fixed-subset theorem over a finite data domain.
The exact complete buffer is encoded in the family of buffered points.
No assumed positive large-region witness or preservation law is needed. -/
theorem hasQuantumHomotopyTransport_buffered (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × CollarBasis H (F x₀).val K width)) :
    HasQuantumHomotopyTransport (fun x =>
      (statesA data hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) (F x).val A).fiber
        ((familyReadout H F x₀ K hwidth hO hKO hfixed x).ancilla A) τ) := by
  let T := bufferedProtectedTransport data hr hmicro hsmall hscale hdata
    F hF x₀ K hw0 hwidth hO hKO hfixed A τ
  exact ⟨{
    action := fun γ => (T.comparison γ).toEquiv
    action_refl := T.comparison_refl
    action_trans := T.comparison_trans
    action_symm := T.comparison_symm
    action_homotopic := T.comparison_homotopic },
    fun _ _ γ => ⟨T.comparison γ,rfl⟩⟩

end ExtendibilityPaper.TameProtectedTransport

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameProtectedTransport.buffered_preservesReadout,
      ``ExtendibilityPaper.TameProtectedTransport.bufferedProtectedTransport,
      ``ExtendibilityPaper.TameProtectedTransport.bufferedProtectedTransport_forward,
      ``ExtendibilityPaper.TameProtectedTransport.bufferedProtectedTransport_backward,
      ``ExtendibilityPaper.TameProtectedTransport.hasQuantumHomotopyTransport_buffered] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
