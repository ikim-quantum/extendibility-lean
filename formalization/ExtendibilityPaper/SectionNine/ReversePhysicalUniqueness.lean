import ExtendibilityPaper.MainRoundTerminalPathRecovery
import ExtendibilityPaper.SectionNine.BridgeGluing

/-! Fixed-boundary uniqueness on each physical annular readout of the
doubly capped bridge, with its finite spectator kept throughout. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative MicroRecipe
open TameRelativeFiniteSource TameStateFamily TameRelativeStateFamily
universe u uA
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {Q : ℝ} {fixed : Set N}
variable {ref : Reference b Q fixed} {c : Ambient d} {L : ℝ}
variable {hQ : 0<Q} {hL : 4*Q≤L}

/-- The literal relative fiber on the original annulus is a singleton as
soon as a state in it is supplied. The guard is chosen by the geometry. -/
theorem terminal_relative_fiber_eq_singleton
    (W : RoundTerminalPath ref c L hQ hL) {r : ℝ} (hr : 0<r)
    (hscale : r≤(MainScales.constants d).macroscopic*Q)
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (V : Set (Ambient d)) (hV : Bornology.IsBounded V)
    (σ : H.RegionState V hV) {micro : ℝ} (hmicro : 0<micro)
    (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (hguard : closedBall 0 W.guard.radius⊆V)
    (hσ : FiniteSource.IsExtendible hV σ (standardScheduledConfigurations d micro r))
    (P : Type uA) [Fintype P] [DecidableEq P] (τ : QState (P × FixedBasis H ref)) :
    let data := BallDataOn.ofFiniteState (H:=H) (R:=Q) hV σ
    let S := stateSetWithAncilla ref data (8*r) (by positivity)
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith) P τ (Region.basePoint ref)
    ∀ ρ∈S, S={ρ} := by
  let data := BallDataOn.ofFiniteState (H:=H) (R:=Q) hV σ
  have hrec : HasFixedCollarRecovery.{u,uA} ref data hr
      (MainScales.constants_working_width_lt hr hscale)
      (MainScales.constants_reference_le_data hr hscale) :=
    W.hasFixedCollarRecovery hr hguard H hV σ hmicro hsmall hσ hscale
  have hS := hrec.relative_subsingleton ref data hr _ _ P τ
  dsimp only
  intro ρ hρ
  exact hS.eq_singleton_of_mem hρ

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.terminal_relative_fiber_eq_singleton do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
