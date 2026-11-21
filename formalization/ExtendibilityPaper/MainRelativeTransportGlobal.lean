import ExtendibilityPaper.MainRelativeTransport

/-! # Relative transport for global ball data

The complete data buffer is automatic for globally defined ball data. Pulling
the constructed buffered transport back therefore gives transport on the entire
relative parameter space. Its physical channels are the original selected
path channels, chosen before the spectator and the prescribed joint state.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameRelativeTransport
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel Transport
universe u v w uA uX
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable (F : Reference b R fixed) (data : BallData H R)
variable (hr : 0 < r) (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))

/-- Transport on all relative parameters, for every prescribed joint
spectator–closed-collar state. No nonemptiness of the fibers is required. -/
def relativeTransport (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    PhysicalQuantumHomotopyTransport A
      (fun p : Region F =>
        TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
          (MainScales.constants_working_width_lt hr hscale) hr
          (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p)
      (fun p => (TameRelativeStateFamily.readout H F p).ancilla A) :=
  (bufferedRelativeTransport F data hr hmicro hsmall hscale hdata A τ).pullback
    (BufferedRegion.ofGlobal F (8*r)) (BufferedRegion.continuous_ofGlobal F (8*r))

/-- The physical representative is literally the original selected path
channel; it has no dependence on the prescribed joint state. -/
theorem relativeTransport_physicalForward (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))
    {p q : Region F} (γ : Path p q) :
    (relativeTransport F data hr hmicro hsmall hscale hdata A τ).physicalForward γ =
      ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data F.base fixed
        hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
        (γ.map (TameRelativePointBridge.continuous_global F (8*r)))).forward := rfl

/-- The inverse has the same physical representative as the selected
path assignment, before adjoining the spectator or restricting the fiber. -/
theorem relativeTransport_physicalBackward (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))
    {p q : Region F} (γ : Path p q) :
    (relativeTransport F data hr hmicro hsmall hscale hdata A τ).physicalBackward γ =
      ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data F.base fixed
        hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
        (γ.map (TameRelativePointBridge.continuous_global F (8*r)))).backward := rfl

/-- Exact equality of the full forward channels, on all operators. The
untensored channel on the right is independent of both A and τ. -/
theorem relativeTransport_forward (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))
    {p q : Region F} (γ : Path p q) :
    ((relativeTransport F data hr hmicro hsmall hscale hdata A τ).transport.comparison γ).forward =
      ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data F.base fixed
        hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
        (γ.map (TameRelativePointBridge.continuous_global F (8*r)))).forward.ancilla A :=
  (relativeTransport F data hr hmicro hsmall hscale hdata A τ).forward_eq γ

/-- Exact equality of the full backward channels, using the same original
physical inverse for every prescribed joint state. -/
theorem relativeTransport_backward (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))
    {p q : Region F} (γ : Path p q) :
    ((relativeTransport F data hr hmicro hsmall hscale hdata A τ).transport.comparison γ).backward =
      ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data F.base fixed
        hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
        (γ.map (TameRelativePointBridge.continuous_global F (8*r)))).backward.ancilla A :=
  (relativeTransport F data hr hmicro hsmall hscale hdata A τ).backward_eq γ

include hmicro hsmall hdata in
/-- Global ball data gives actual physical relative homotopy transport on
the whole relative parameter space, with no data-buffer hypothesis. -/
theorem hasPhysicalQuantumHomotopyTransport
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    HasPhysicalQuantumHomotopyTransport A
      (fun p : Region F =>
        TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
          (MainScales.constants_working_width_lt hr hscale) hr
          (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p)
      (fun p => (TameRelativeStateFamily.readout H F p).ancilla A) :=
  ⟨relativeTransport F data hr hmicro hsmall hscale hdata A τ⟩

include hmicro hsmall hdata in
/-- Relative isomorphism theorem with the same dimension-only scale constants
as the other main theorems. Boundary-stationary connected families are covered;
the full closed R-wide fixed collar and its entire joint spectator state are
retained. Every prescribed state is allowed, including empty relative fibers. -/
theorem relative_isomorphism_theorem :
    F.CoversFixedBoundaryFamilies.{v,w,uX} ∧
      ∀ (A : Type uA) [Fintype A] [DecidableEq A]
        (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)),
        HasPhysicalQuantumHomotopyTransport A
          (fun p : Region F =>
            TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
              (MainScales.constants_working_width_lt hr hscale) hr
              (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p)
          (fun p => (TameRelativeStateFamily.readout H F p).ancilla A) := by
  refine ⟨F.coversFixedBoundaryFamilies, ?_⟩
  intro A _ _ τ
  exact hasPhysicalQuantumHomotopyTransport F data hr hmicro hsmall hscale hdata A τ

end ExtendibilityPaper.TameRelativeTransport

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameRelativeTransport.relativeTransport,
      ``ExtendibilityPaper.TameRelativeTransport.relativeTransport_physicalForward,
      ``ExtendibilityPaper.TameRelativeTransport.relativeTransport_physicalBackward,
      ``ExtendibilityPaper.TameRelativeTransport.relativeTransport_forward,
      ``ExtendibilityPaper.TameRelativeTransport.relativeTransport_backward,
      ``ExtendibilityPaper.TameRelativeTransport.hasPhysicalQuantumHomotopyTransport,
      ``ExtendibilityPaper.TameRelativeTransport.relative_isomorphism_theorem] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
