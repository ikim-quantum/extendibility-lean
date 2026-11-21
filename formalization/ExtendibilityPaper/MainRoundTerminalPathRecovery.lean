import ExtendibilityPaper.Geometry.RoundTerminalPath
import ExtendibilityPaper.MainRoundPathRecovery
import ExtendibilityPaper.Quantum.TameReparametrizationRecovery
import ExtendibilityPaper.Quantum.FixedCollarRecovery

/-! # Finite guards for original-source round-terminal paths

All geometric choices precede finite quantum data. The native recovery is
attached to the same actual original-source path package.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.RoundTerminalPath
open TameParameterSpace TameRelative MicroRecipe
open TameRelativeFiniteSource TameStateFamily
universe u uA
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable {b : SmoothBoundary d M N} {Q : ℝ} {fixed : Set N}
variable {ref : Reference b Q fixed} {c : Ambient d} {L : ℝ}
variable {hQ : 0<Q} {hL : 4*Q≤L}
variable (W : RoundTerminalPath ref c L hQ hL)

/-- One geometry-only guard for the actual path and original outer ball. -/
def guard : UniformFamilyGuard (RoundAnnulus.terminalReference d c L Q hQ hL)
    W.path (closedBall c L) :=
  RoundPathRecovery.guard c L Q hQ hL W.initial W.path

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
@[simp] theorem guard_ceiling : W.guard.ceiling=(MainScales.constants d).macroscopic*Q :=
  RoundPathRecovery.guard_ceiling c L Q hQ hL W.initial W.path

variable {r : ℝ} (hr : 0<r) (hceiling : r≤W.guard.ceiling)
variable {V : Set (Ambient d)} (hguard : closedBall 0 W.guard.radius⊆V)
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (hV : Bornology.IsBounded V) (σ : H.RegionState V hV)
variable {micro : ℝ} (hmicro : 0<micro)
variable (hsmall : micro≤(MainScales.constants d).microscopic*r)
variable (hσ : FiniteSource.IsExtendible hV σ (standardScheduledConfigurations d micro r))

include hguard hmicro hsmall hσ in
omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
/-- The selected initial state is recovered in the actual native coordinates
of this path, for every finite spectator. -/
theorem exists_native_recovery :
    ∃ Φ : QChannel (TameRelativeStateFamily.FixedBasis H
        (RoundAnnulus.terminalReference d c L Q hQ hL))
        (OriginalBasis (H:=H) W.initial.val),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A],
        ∀ ρ ∈ TameSelectedNearbyChannel.statesA
          (BallDataOn.ofFiniteState (H:=H) (R:=Q) hV σ) (RoundAnnulus.fixedOuter d) hr
          (MainScales.constants_working_width_lt hr (hceiling.trans W.guard.scale_bound))
          (MainScales.constants_reference_le_data hr (hceiling.trans W.guard.scale_bound))
          W.initial.val A,
          (Φ.ancilla A).mapState
            (((TameRelativeStateFamily.readout H
              (RoundAnnulus.terminalReference d c L Q hQ hL) W.initial).ancilla A).mapState ρ)=ρ := by
  exact RoundPathRecovery.exists_recovery c L Q hQ hL W.initial W.path hr hceiling
    hguard H hV σ hmicro hsmall hσ

variable [CompactSpace M] [T2Space M]

include hguard hmicro hsmall hσ in
/-- Recovery in the original source and original fixed-collar labels,
at the unchanged common macroscopic scale. -/
theorem hasFixedCollarRecovery (hscale : r≤(MainScales.constants d).macroscopic*Q) :
    TameRelativeStateFamily.HasFixedCollarRecovery.{u,uA} ref
      (BallDataOn.ofFiniteState (H:=H) (R:=Q) hV σ) hr
      (MainScales.constants_working_width_lt hr hscale)
      (MainScales.constants_reference_le_data hr hscale) := by
  have hceil : r≤W.guard.ceiling := by simpa only [W.guard_ceiling] using hscale
  have hnative := W.exists_native_recovery hr hceil hguard H hV σ hmicro hsmall hσ
  exact TameReparametrization.exists_reference_recovery W.reparam (8*r)
    (by positivity) (MainScales.constants_working_width_lt hr hscale)
    (BallDataOn.ofFiniteState (H:=H) (R:=Q) hV σ) fixed hr
    (MainScales.constants_reference_le_data hr hscale) (by linarith)
    ref (RoundAnnulus.terminalReference d c L Q hQ hL) W.initial
    W.initial_val W.fixed_preimage (W.initial_collar_image ref c L hQ hL) hnative

end ExtendibilityPaper.Geometry.RoundTerminalPath

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundTerminalPath.guard,
      ``ExtendibilityPaper.Geometry.RoundTerminalPath.guard_ceiling,
      ``ExtendibilityPaper.Geometry.RoundTerminalPath.exists_native_recovery,
      ``ExtendibilityPaper.Geometry.RoundTerminalPath.hasFixedCollarRecovery] do
    unless (←getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
