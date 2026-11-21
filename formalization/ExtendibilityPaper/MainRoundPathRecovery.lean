import ExtendibilityPaper.MainRelativeFamilyGuardScale
import ExtendibilityPaper.Quantum.RoundAnnulusRecovery

/-! # Finite-source recovery along a constructed path to a round terminal

The path, finite guard, and positive scale ceiling depend only on geometry.
Every later finite source admitted on that guard has one recovery channel,
uniform over correlated spectators, for the path's original endpoint.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.RoundPathRecovery
open Geometry Geometry.RoundAnnulus Geometry.TameRelative Geometry.MicroRecipe
open TameRelativeFiniteSource TameStateFamily
universe u uA

variable {d : ℕ} [NeZero d]
variable (center : Ambient d) (L R : ℝ) (hR : 0<R) (hL : 4*R≤L)
variable (p : Region (terminalReference d center L R hR hL))
variable (γ : Path p (Region.basePoint (terminalReference d center L R hR hL)))

/-- A geometric guard for the entire actual path and its outer ball. -/
def guard : UniformFamilyGuard (terminalReference d center L R hR hL)
    γ (closedBall center L) :=
  uniformFamilyGuardAtScale _ _ γ.continuous (closedBall center L) isBounded_closedBall

@[simp] theorem guard_ceiling :
    (guard center L R hR hL p γ).ceiling=(MainScales.constants d).macroscopic*R :=
  uniformFamilyGuardAtScale_ceiling _ _ γ.continuous _ isBounded_closedBall

variable {r : ℝ} (hr : 0<r)
variable (hceiling : r≤(guard center L R hR hL p γ).ceiling)
variable {V : Set (Ambient d)}
variable (hguard : closedBall 0 (guard center L R hR hL p γ).radius⊆V)

include hr hceiling hguard in
theorem source_buffer : p.val.HasDataBuffer V (8*r) := by
  have hh := ((guard center L R hR hL p γ).buffer hr hceiling (0 : unitInterval)).mono hguard
  simpa only [Path.source] using hh

include hr hceiling hguard in
theorem terminal_buffer : (terminalPoint d center L R hR hL).HasDataBuffer V (8*r) := by
  have hh := ((guard center L R hR hL p γ).buffer hr hceiling (1 : unitInterval)).mono hguard
  change (γ 1).val.HasDataBuffer V (8*r) at hh
  rw [γ.target] at hh
  simpa only [Region.basePoint,terminalReference] using hh

/-- The same geometric path lifted to the supplied finite data buffer. -/
def bufferedPath :
    Path
      (⟨p,source_buffer center L R hR hL p γ hr hceiling hguard⟩ :
        BufferedRegion (terminalReference d center L R hR hL) (8*r) V)
      ⟨Region.basePoint (terminalReference d center L R hR hL),
        terminal_buffer center L R hR hL p γ hr hceiling hguard⟩ where
  toFun t := ⟨γ t,((guard center L R hR hL p γ).buffer hr hceiling t).mono hguard⟩
  continuous_toFun := γ.continuous.subtype_mk _
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

@[simp] theorem bufferedPath_val (t : unitInterval) :
    (bufferedPath center L R hR hL p γ hr hceiling hguard t).val=γ t := rfl

variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (hV : Bornology.IsBounded V) (σ : H.RegionState V hV)
variable {micro : ℝ} (hmicro : 0<micro)
variable (hsmall : micro≤(MainScales.constants d).microscopic*r)
variable (hσ : FiniteSource.IsExtendible hV σ (standardScheduledConfigurations d micro r))

include hguard hmicro hsmall hσ in
/-- One channel recovers all selected states at the original endpoint from
the complete closed radius-R collar, with any correlated spectator. -/
theorem exists_recovery :
    ∃ Φ : QChannel (TameRelativeStateFamily.FixedBasis H
        (terminalReference d center L R hR hL)) (OriginalBasis (H:=H) p.val),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A],
        ∀ ρ ∈ TameSelectedNearbyChannel.statesA
          (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ) (fixedOuter d) hr
          (MainScales.constants_working_width_lt hr
            (hceiling.trans (guard center L R hR hL p γ).scale_bound))
          (MainScales.constants_reference_le_data hr
            (hceiling.trans (guard center L R hR hL p γ).scale_bound)) p.val A,
          (Φ.ancilla A).mapState
            (((TameRelativeStateFamily.readout H (terminalReference d center L R hR hL)
              p).ancilla A).mapState ρ)=ρ := by
  exact RoundAnnulusRecovery.exists_recovery_along_path H center L R hR hL hr
    (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ) hmicro hsmall
    (hceiling.trans (guard center L R hR hL p γ).scale_bound)
    (terminal_buffer center L R hR hL p γ hr hceiling hguard)
    (hσ.ofFiniteState R)
    ⟨p,source_buffer center L R hR hL p γ hr hceiling hguard⟩
    (bufferedPath center L R hR hL p γ hr hceiling hguard)

include hguard hmicro hsmall hσ in
/-- The complete joint spectator-collar marginal determines the selected
state at the original endpoint. -/
theorem readout_injOn (A : Type uA) [Fintype A] [DecidableEq A] :
    InjOn ((TameRelativeStateFamily.readout H
        (terminalReference d center L R hR hL) p).ancilla A).mapState
      (TameSelectedNearbyChannel.statesA
        (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ) (fixedOuter d) hr
        (MainScales.constants_working_width_lt hr
          (hceiling.trans (guard center L R hR hL p γ).scale_bound))
        (MainScales.constants_reference_le_data hr
          (hceiling.trans (guard center L R hR hL p γ).scale_bound)) p.val A) := by
  obtain ⟨Φ,hΦ⟩ := exists_recovery center L R hR hL p γ hr hceiling hguard
    H hV σ hmicro hsmall hσ
  intro ρ hρ τ hτ he
  exact (hΦ A ρ hρ).symm.trans ((congrArg (Φ.ancilla A).mapState he).trans (hΦ A τ hτ))

include hguard hmicro hsmall hσ in
/-- Every prescribed joint spectator-collar density has at most one
extension along the constructed path; no existence premise is hidden. -/
theorem relative_subsingleton (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H
      (terminalReference d center L R hR hL))) :
    (TameRelativeStateFamily.stateSetWithAncilla
      (terminalReference d center L R hR hL)
      (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ) (8*r) (by positivity)
      (MainScales.constants_working_width_lt hr
        (hceiling.trans (guard center L R hR hL p γ).scale_bound)) hr
      (MainScales.constants_reference_le_data hr
        (hceiling.trans (guard center L R hR hL p γ).scale_bound))
      (by linarith) A τ p).Subsingleton := by
  exact RoundAnnulusRecovery.relative_subsingleton_along_path H center L R hR hL hr
    (BallDataOn.ofFiniteState (H:=H) (R:=R) hV σ) hmicro hsmall
    (hceiling.trans (guard center L R hR hL p γ).scale_bound)
    (terminal_buffer center L R hR hL p γ hr hceiling hguard)
    (hσ.ofFiniteState R)
    ⟨p,source_buffer center L R hR hL p γ hr hceiling hguard⟩
    (bufferedPath center L R hR hL p γ hr hceiling hguard) A τ

end ExtendibilityPaper.RoundPathRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.RoundPathRecovery.guard,
      ``ExtendibilityPaper.RoundPathRecovery.guard_ceiling,
      ``ExtendibilityPaper.RoundPathRecovery.source_buffer,
      ``ExtendibilityPaper.RoundPathRecovery.terminal_buffer,
      ``ExtendibilityPaper.RoundPathRecovery.bufferedPath,
      ``ExtendibilityPaper.RoundPathRecovery.bufferedPath_val,
      ``ExtendibilityPaper.RoundPathRecovery.exists_recovery,
      ``ExtendibilityPaper.RoundPathRecovery.readout_injOn,
      ``ExtendibilityPaper.RoundPathRecovery.relative_subsingleton] do
    unless (←getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
