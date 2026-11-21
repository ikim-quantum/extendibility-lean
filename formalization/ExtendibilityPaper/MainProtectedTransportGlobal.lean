import ExtendibilityPaper.MainProtectedTransport

/-!
# Protected transport for globally defined ball data

Every tame point is automatically buffered for global data. The protected
transport below uses the same forward and backward channels as the original
global path assignment, uniformly in the protected subset and spectator.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameProtectedTransport
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameNearbyBidirectional Transport ProtectedInnerCollarReadout

universe u v w uX uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {X : Type uX} [TopologicalSpace X]

/-- The complete closed collar density, in the fixed original coordinates
of the chosen base family member. -/
def globalFamilyReadout (H : AmbientSpinSystem.{0,u} (Ambient d))
    (F : X → Point b R) (x₀ : X) (K : Set N) {width : ℝ} (hwidth : width < R)
    {O : Set M} (hO : IsOpen O) (hKO : b.inclusion '' K ⊆ O)
    (hfixed : ∀ x, EqOn (F x).f.map (F x₀).f.map O) (x : X) :
    QChannel (OriginalBasis (H := H) (F x)) (CollarBasis H (F x₀) K width) :=
  readout H (F x₀) (F x) K hwidth
    (physicalAgreement_of_stationary (F x) (F x₀) K hwidth hO hKO (hfixed x))

variable (D : BallData H R) (hr : 0 < r) (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r))
variable (F : X → Point b R) (hF : Continuous F)
variable (x₀ : X) (K : Set N) {width : ℝ} (hw0 : 0 ≤ width) (hwidth : width < R)
variable {O : Set M} (hO : IsOpen O) (hKO : b.inclusion '' K ⊆ O)
variable (hfixed : ∀ x, EqOn (F x).f.map (F x₀).f.map O)

include hmicro hsmall hD hF hw0

/-- The already chosen global path assignment preserves every complete
protected joint collar readout along the stationary family. -/
theorem preservesReadout (A : Type uA) [Fintype A] [DecidableEq A] :
    ((TameTransport.transportWithAncilla hr hmicro hsmall hscale D hD A).pullback F hF).PreservesReadout
      (fun x => (globalFamilyReadout H F x₀ K hwidth hO hKO hfixed x).ancilla A) :=
  buffered_preservesReadout D hr hmicro hsmall hscale hD
    (fun x => (⟨F x,(F x).hasDataBuffer_univ (8*r)⟩ : BufferedPoint b R (8*r) univ))
    (hF.subtype_mk _) x₀ K hw0 hwidth hO hKO hfixed A

/-- Protected-fiber transport with the unchanged global physical path
channels. The complete exterior consistency witness remains in each fiber. -/
def protectedTransport (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × CollarBasis H (F x₀) K width)) :
    QuantumHomotopyTransport (fun x =>
      (statesA D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) (F x) A).fiber
        ((globalFamilyReadout H F x₀ K hwidth hO hKO hfixed x).ancilla A) τ) :=
  bufferedProtectedTransport D hr hmicro hsmall hscale hD
    (fun x => (⟨F x,(F x).hasDataBuffer_univ (8*r)⟩ : BufferedPoint b R (8*r) univ))
    (hF.subtype_mk _) x₀ K hw0 hwidth hO hKO hfixed A τ

/-- Equality of the actual forward channels on all operators, with no
protected-data-dependent channel choice. -/
theorem protectedTransport_forward (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × CollarBasis H (F x₀) K width)) {x y : X} (γ : Path x y) :
    ((protectedTransport D hr hmicro hsmall hscale hD
      F hF x₀ K hw0 hwidth hO hKO hfixed A τ).comparison γ).forward =
      ((TameTransport.transport.{u,v,w,uA} hr hmicro hsmall hscale D hD).comparison
        (γ.map hF)).forward.ancilla A :=
  bufferedProtectedTransport_forward D hr hmicro hsmall hscale hD
    (fun x => (⟨F x,(F x).hasDataBuffer_univ (8*r)⟩ : BufferedPoint b R (8*r) univ))
    (hF.subtype_mk _) x₀ K hw0 hwidth hO hKO hfixed A τ γ

/-- The retained physical inverse is likewise the spectator extension of
the original global path channel. -/
theorem protectedTransport_backward (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × CollarBasis H (F x₀) K width)) {x y : X} (γ : Path x y) :
    ((protectedTransport D hr hmicro hsmall hscale hD
      F hF x₀ K hw0 hwidth hO hKO hfixed A τ).comparison γ).backward =
      ((TameTransport.transport.{u,v,w,uA} hr hmicro hsmall hscale D hD).comparison
        (γ.map hF)).backward.ancilla A :=
  bufferedProtectedTransport_backward D hr hmicro hsmall hscale hD
    (fun x => (⟨F x,(F x).hasDataBuffer_univ (8*r)⟩ : BufferedPoint b R (8*r) univ))
    (hF.subtype_mk _) x₀ K hw0 hwidth hO hKO hfixed A τ γ

/-- The fixed-subset transport theorem for arbitrary continuous tame
families and globally defined microscopic ball data. -/
theorem hasQuantumHomotopyTransport (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × CollarBasis H (F x₀) K width)) :
    HasQuantumHomotopyTransport (fun x =>
      (statesA D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) (F x) A).fiber
        ((globalFamilyReadout H F x₀ K hwidth hO hKO hfixed x).ancilla A) τ) :=
  hasQuantumHomotopyTransport_buffered D hr hmicro hsmall hscale hD
    (fun x => (⟨F x,(F x).hasDataBuffer_univ (8*r)⟩ : BufferedPoint b R (8*r) univ))
    (hF.subtype_mk _) x₀ K hw0 hwidth hO hKO hfixed A τ

end ExtendibilityPaper.TameProtectedTransport

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameProtectedTransport.globalFamilyReadout,
      ``ExtendibilityPaper.TameProtectedTransport.preservesReadout,
      ``ExtendibilityPaper.TameProtectedTransport.protectedTransport,
      ``ExtendibilityPaper.TameProtectedTransport.protectedTransport_forward,
      ``ExtendibilityPaper.TameProtectedTransport.protectedTransport_backward,
      ``ExtendibilityPaper.TameProtectedTransport.hasQuantumHomotopyTransport] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
