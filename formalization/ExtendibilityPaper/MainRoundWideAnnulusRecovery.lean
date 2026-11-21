import ExtendibilityPaper.Geometry.RoundAnnulusRelativeWidthPath
import ExtendibilityPaper.MainRelativeFamilyGuard
import ExtendibilityPaper.Quantum.RoundAnnulusRecovery

/-! # Recovery for an actual wide concentric annulus

The native radial path and one finite physical guard are constructed from
geometry before the spin system, source density, or microscopic scales.
The terminal annulus circuit then supplies one recovery channel for every
correlated spectator, using the full closed radius-R outer collar. No
nonemptiness of the information convex is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.RoundWideAnnulusRecovery
open Geometry Geometry.RoundAnnulus Geometry.TameRelative Geometry.MicroRecipe
open TameRelativeFiniteSource TameStateFamily
universe u uA

variable {d : ℕ} [NeZero d]
variable (center : Ambient d) (L R w : ℝ)
variable (hR : 0 < R) (hw : 2*R ≤ w) (hinner : R ≤ L-w) (hL : 4*R ≤ L)

/-- The wide-shell point is chosen using only the actual radial family. -/
def endpoint : Region (terminalReference d center L R hR hL) :=
  Classical.choose (exists_relative_width_path d center L R w hR hw hinner hL)

theorem endpoint_map (x : Source d) :
    (endpoint center L R w hR hw hinner hL).val.f.map x = physicalMap d center L w x :=
  (Classical.choose_spec (exists_relative_width_path d center L R w hR hw hinner hL)).1 x

/-- The actual geometric path from the terminal shell to the wide shell. -/
def path : Path (Region.basePoint (terminalReference d center L R hR hL))
    (endpoint center L R w hR hw hinner hL) :=
  Classical.choose
    (Classical.choose_spec (exists_relative_width_path d center L R w hR hw hinner hL)).2

theorem path_map (t : unitInterval) (x : Source d) :
    (path center L R w hR hw hinner hL t).val.f.map x =
      physicalMap d center L (interpolatedWidth R w t.val) x :=
  Classical.choose_spec
    (Classical.choose_spec (exists_relative_width_path d center L R w hR hw hinner hL)).2 t x

/-- The guard and positive scale ceiling have no quantum or microscopic
parameters. It controls every point of every working completion on the path. -/
def guard : UniformFamilyGuard (terminalReference d center L R hR hL)
    (path center L R w hR hw hinner hL) (closedBall center L) :=
  uniformFamilyGuard _ _ (path center L R w hR hw hinner hL).continuous
    (closedBall center L) isBounded_closedBall

variable {r : ℝ} (hr : 0 < r)
variable (hceiling : r ≤ (guard center L R w hR hw hinner hL).ceiling)
variable {V : Set (Ambient d)}
variable (hguard : closedBall 0 (guard center L R w hR hw hinner hL).radius ⊆ V)

include hr hceiling hguard in
theorem endpoint_buffer :
    (endpoint center L R w hR hw hinner hL).val.HasDataBuffer V (8*r) := by
  have hh := ((guard center L R w hR hw hinner hL).buffer hr hceiling
    (1 : unitInterval)).mono hguard
  simpa only [Path.target] using hh

include hr hceiling hguard in
theorem terminal_buffer :
    (terminalPoint d center L R hR hL).HasDataBuffer V (8*r) := by
  have hh := ((guard center L R w hR hw hinner hL).buffer hr hceiling
    (0 : unitInterval)).mono hguard
  change ((path center L R w hR hw hinner hL) 0).val.HasDataBuffer V (8*r) at hh
  rw [(path center L R w hR hw hinner hL).source] at hh
  simpa only [Region.basePoint, terminalReference] using hh

/-- Reversal of the constructed radial path in the actual full data buffer. -/
def bufferedReversePath :
    Path
      (⟨endpoint center L R w hR hw hinner hL,
        endpoint_buffer center L R w hR hw hinner hL hr hceiling hguard⟩ :
        BufferedRegion (terminalReference d center L R hR hL) (8*r) V)
      ⟨Region.basePoint (terminalReference d center L R hR hL),
        terminal_buffer center L R w hR hw hinner hL hr hceiling hguard⟩ :=
  (show Path
      (⟨Region.basePoint (terminalReference d center L R hR hL),
        terminal_buffer center L R w hR hw hinner hL hr hceiling hguard⟩ :
        BufferedRegion (terminalReference d center L R hR hL) (8*r) V)
      ⟨endpoint center L R w hR hw hinner hL,
        endpoint_buffer center L R w hR hw hinner hL hr hceiling hguard⟩ from {
    toFun := fun t => ⟨path center L R w hR hw hinner hL t,
      ((guard center L R w hR hw hinner hL).buffer hr hceiling t).mono hguard⟩
    continuous_toFun := (path center L R w hR hw hinner hL).continuous.subtype_mk _
    source' := Subtype.ext (path center L R w hR hw hinner hL).source
    target' := Subtype.ext (path center L R w hR hw hinner hL).target }).symm

variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (hV : Bornology.IsBounded V) (σ : H.RegionState V hV)
variable {micro : ℝ} (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hσ : FiniteSource.IsExtendible hV σ (standardScheduledConfigurations d micro r))

include hguard hmicro hsmall hσ in
/-- One actual channel recovers every positive selected wide-annulus state
from its complete closed-R-collar marginal, uniformly over all spectators.
The geometric path and finite guard were chosen before all these data. -/
theorem exists_recovery :
    ∃ Φ : QChannel (TameRelativeStateFamily.FixedBasis H
        (terminalReference d center L R hR hL))
        (OriginalBasis (H:=H) (endpoint center L R w hR hw hinner hL).val),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A],
        ∀ ρ ∈ TameSelectedNearbyChannel.statesA
          (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ) (fixedOuter d) hr
          (MainScales.constants_working_width_lt hr
            (hceiling.trans (guard center L R w hR hw hinner hL).scale_bound))
          (MainScales.constants_reference_le_data hr
            (hceiling.trans (guard center L R w hR hw hinner hL).scale_bound))
          (endpoint center L R w hR hw hinner hL).val A,
          (Φ.ancilla A).mapState
            (((TameRelativeStateFamily.readout H (terminalReference d center L R hR hL)
              (endpoint center L R w hR hw hinner hL)).ancilla A).mapState ρ) = ρ := by
  exact RoundAnnulusRecovery.exists_recovery_along_path H center L R hR hL hr
    (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ) hmicro hsmall
    (hceiling.trans (guard center L R w hR hw hinner hL).scale_bound)
    (terminal_buffer center L R w hR hw hinner hL hr hceiling hguard)
    (hσ.ofFiniteState R)
    ⟨endpoint center L R w hR hw hinner hL,
      endpoint_buffer center L R w hR hw hinner hL hr hceiling hguard⟩
    (bufferedReversePath center L R w hR hw hinner hL hr hceiling hguard)

end ExtendibilityPaper.RoundWideAnnulusRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.RoundWideAnnulusRecovery.endpoint,
      ``ExtendibilityPaper.RoundWideAnnulusRecovery.endpoint_map,
      ``ExtendibilityPaper.RoundWideAnnulusRecovery.path,
      ``ExtendibilityPaper.RoundWideAnnulusRecovery.path_map,
      ``ExtendibilityPaper.RoundWideAnnulusRecovery.guard,
      ``ExtendibilityPaper.RoundWideAnnulusRecovery.endpoint_buffer,
      ``ExtendibilityPaper.RoundWideAnnulusRecovery.terminal_buffer,
      ``ExtendibilityPaper.RoundWideAnnulusRecovery.bufferedReversePath,
      ``ExtendibilityPaper.RoundWideAnnulusRecovery.exists_recovery] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
