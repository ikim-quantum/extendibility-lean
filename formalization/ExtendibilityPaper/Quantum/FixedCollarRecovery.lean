import ExtendibilityPaper.Quantum.TameRelativeStateFamily
import ExtendibilityPaper.Quantum.TameSelectedNearbyChannel

/-! # Recovery of an original relative reference from its full closed collar -/
noncomputable section
open Set Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.TameRelativeStateFamily
open Geometry Geometry.TameParameterSpace Geometry.TameRelative TameStateFamily
universe u uA
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {V : Set (Ambient d)}

/-- One channel recovers every selected original-source state from its
entire closed collar, uniformly over finite correlated spectators. -/
def HasFixedCollarRecovery (ref : Reference b R fixed) (data : BallDataOn H V R)
    {r : ℝ} (hr : 0<r) (hwide : 8*r<R) (hrR : r≤R) : Prop :=
  ∃ Φ : QChannel (FixedBasis H ref) (OriginalBasis (H:=H) ref.base),
    ∀ (A : Type uA) [Fintype A] [DecidableEq A],
      ∀ ρ ∈ TameSelectedNearbyChannel.statesA data fixed hr hwide hrR ref.base A,
        (Φ.ancilla A).mapState
          (((readout H ref (Region.basePoint ref)).ancilla A).mapState ρ)=ρ

variable (ref : Reference b R fixed) (data : BallDataOn H V R)
variable {r : ℝ} (hr : 0<r) (hwide : 8*r<R) (hrR : r≤R)

theorem HasFixedCollarRecovery.readout_injOn
    (h : HasFixedCollarRecovery.{u,uA} ref data hr hwide hrR)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    InjOn ((readout H ref (Region.basePoint ref)).ancilla A).mapState
      (TameSelectedNearbyChannel.statesA data fixed hr hwide hrR ref.base A) := by
  obtain ⟨Φ,hΦ⟩ := h
  intro ρ hρ τ hτ he
  exact (hΦ A ρ hρ).symm.trans ((congrArg (Φ.ancilla A).mapState he).trans (hΦ A τ hτ))

theorem HasFixedCollarRecovery.relative_subsingleton
    (h : HasFixedCollarRecovery.{u,uA} ref data hr hwide hrR)
    (A : Type uA) [Fintype A] [DecidableEq A] (τ : QState (A × FixedBasis H ref)) :
    (stateSetWithAncilla ref data (8*r) (by positivity) hwide hr hrR
      (by linarith) A τ (Region.basePoint ref)).Subsingleton := by
  intro ρ hρ σ hσ
  exact h.readout_injOn ref data hr hwide hrR A hρ.1 hσ.1 (hρ.2.trans hσ.2.symm)

end ExtendibilityPaper.TameRelativeStateFamily

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameRelativeStateFamily.HasFixedCollarRecovery,
      ``ExtendibilityPaper.TameRelativeStateFamily.HasFixedCollarRecovery.readout_injOn,
      ``ExtendibilityPaper.TameRelativeStateFamily.HasFixedCollarRecovery.relative_subsingleton] do
    unless (←getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
