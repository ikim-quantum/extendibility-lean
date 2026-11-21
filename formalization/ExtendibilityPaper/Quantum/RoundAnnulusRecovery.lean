import ExtendibilityPaper.Geometry.RoundAnnulusRelativeReference
import ExtendibilityPaper.Geometry.RoundAnnulusSelectedRegions
import ExtendibilityPaper.Quantum.EmbeddedCircuitProvenance
import ExtendibilityPaper.Quantum.FixedAnnulusRelativeUniqueness
import ExtendibilityPaper.Quantum.FixedAnnulusBufferedUniqueness
import ExtendibilityPaper.MainAnnulusScales
import ExtendibilityPaper.Geometry.RoundAnnulusStripCircuit

/-! # Actual recovery of a round terminal annulus from its fixed collar

The physical strip circuit is pulled back along the proved embedded completed
annulus. The supplied data retain their original radius and finite domain.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.RoundAnnulusRecovery
open Geometry Geometry.RoundAnnulus Geometry.WorkingCollar Geometry.MicroRecipe
open Geometry.TameRelative TameStateFamily ImmersedConstraints
universe u uA
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (center : Ambient d) (L R : ℝ) (hR : 0 < R) (hL : 4*R ≤ L)
variable {r : ℝ} (hr : 0 < r) (haR : 8*r < R)

private theorem terminal_collar_image :
    let p := terminalPoint d center L R hR hL
    let F := terminalReference d center L R hR hL
    let s := workingSource H p (8*r) (by positivity) haR
    s.map '' (original (boundary d) (8*r) '' F.collar.region) = shell d center L R := by
  dsimp only
  rw [image_image]
  change (fun x => completedPhysicalMap d center L (2*R) _ _ (8*r)
    (original (boundary d) (8*r) x)) '' _ = _
  simp only [completedPhysicalMap_original]
  exact terminal_collar_physical_image d center L R hR hL

/-- A geometrically constructed ambient circuit has literal admitted source
provenance. This internal adapter is separate from the public existence theorem. -/
theorem admittedCircuit_of_physical {U : Set (Ambient d)} {micro : ℝ}
    (hbuffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8*r))
    {C : Circuit (Ambient d)}
    (hC : C.Transforms (shell d center L R) (shell d center L (2*R)))
    (hP : ∀ K ∈ C, ∀ j, HostedStandardGate micro r
      {x | L-2*R-2*r < dist x center ∧ dist x center ≤ L} (K.gate j)) :
    let p := terminalPoint d center L R hR hL
    let F := terminalReference d center L R hR hL
    let s := workingSource H p (8*r) (by positivity) haR
    ∃ D : Circuit (Completion (boundary d) (8*r)),
      D.Transforms (original (boundary d) (8*r) '' F.collar.region)
        (visibleRegion (boundary d) (8*r)) ∧
      HasAdmittedRecipeProvenance s (U:=U) (R:=R)
        (selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r)) r
        (standardScheduledConfigurations d micro r) D := by
  let p := terminalPoint d center L R hR hL
  let F := terminalReference d center L R hR hL
  let s := workingSource H p (8*r) (by positivity) haR
  have haL : 8*r < L-2*R := by linarith
  have he : IsEmbedding s.map :=
    isEmbedding_completedPhysicalMap d center L (2*R) (by linarith) (by linarith)
      (8*r) (by positivity) haL
  have hI := terminal_collar_image H center L R hR hL hr haR
  have hV : s.map '' visibleRegion (boundary d) (8*r) = shell d center L (2*R) :=
    completedPhysicalMap_image_visibleRegion d center L (2*R) (8*r)
      (by linarith) (by linarith)
  have hW : s.map '' selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r) =
      {x | L-2*R-2*r < dist x center ∧ dist x center ≤ L} :=
    completedPhysicalMap_image_selectedWitnessRegion d center L (2*R) (8*r) (2*r)
      (by linarith) (by linarith) (by positivity) (by linarith) haL
  refine ⟨C.pullback s.map,?_,?_⟩
  · have hh := hC.pullback s.map
    rw [← hI,← hV,preimage_image_eq _ he.injective,preimage_image_eq _ he.injective] at hh
    exact hh
  · apply hasAdmittedRecipeProvenance_pullback_of_embedding s he
    intro K hK j
    obtain ⟨cfg,hcfg,hgate,c,hc,henc,hball⟩ := hP K hK j
    have hhost : ball c r ⊆ s.map ''
        selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r) := by
      rwa [hW]
    obtain ⟨z,hz,hzc⟩ := hhost (Metric.mem_ball_self hr)
    refine ⟨cfg,hcfg,hgate.symm,c,henc,hhost,?_⟩
    rw [← hzc]
    exact hbuffer z

/-- The admitted terminal circuit is constructed from raw geometry, using
only the original-radius buffer on the whole terminal completion. -/
theorem exists_terminal_admittedCircuit {U : Set (Ambient d)} {micro : ℝ}
    (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R)
    (hbuffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8*r)) :
    let p := terminalPoint d center L R hR hL
    let F := terminalReference d center L R hR hL
    let s := workingSource H p (8*r) (by positivity) haR
    ∃ D : Circuit (Completion (boundary d) (8*r)),
      D.Transforms (original (boundary d) (8*r) '' F.collar.region)
        (visibleRegion (boundary d) (8*r)) ∧
      HasAdmittedRecipeProvenance s (U:=U) (R:=R)
        (selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r)) r
        (standardScheduledConfigurations d micro r) D := by
  obtain ⟨C,hC,hP⟩ := exists_standard_terminal_circuit d center L R hR hL
    hr hmicro hsmall hscale
  exact admittedCircuit_of_physical H center L R hR hL hr haR hbuffer hC hP

variable {U : Set (Ambient d)} (data : BallDataOn H U R) {micro : ℝ}
  (hmicro : 0 < micro)
  (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
  (hscale : r ≤ (MainScales.constants d).macroscopic*R)
  (hbuffer : (terminalPoint d center L R hR hL).HasDataBuffer U (8*r))
  (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))

include hmicro hsmall hbuffer hdata

omit haR in
/-- One physical recovery reconstructs every admitted terminal state with
every spectator from its full closed fixed-R-collar marginal. -/
theorem exists_terminal_recovery :
    let F := terminalReference d center L R hR hL
    let p := Region.basePoint F
    ∃ Φ : QChannel (TameRelativeStateFamily.FixedBasis H F) (OriginalBasis (H:=H) p.val),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A],
        ∀ ρ ∈ TameSelectedStateFamily.stateSetWithAncilla data (8*r) (by positivity)
          (MainScales.constants_working_width_lt hr hscale) A (fixedOuter d) hr
          (MainScales.constants_reference_le_data hr hscale) (by linarith) p.val,
          (Φ.ancilla A).mapState
            (((TameRelativeStateFamily.readout H F p).ancilla A).mapState ρ) = ρ := by
  let F := terminalReference d center L R hR hL
  let p := Region.basePoint F
  obtain ⟨C,hC,hP⟩ := exists_terminal_admittedCircuit H center L R hR hL hr
    (MainScales.constants_working_width_lt hr hscale) hmicro hsmall hscale hbuffer
  exact FixedAnnulusRelativeUniqueness.exists_original_recovery_of_admittedCircuit
    F data p (8*r) (by positivity) (MainScales.constants_working_width_lt hr hscale)
    hr (MainScales.constants_reference_le_data hr hscale) (by linarith) hC hP hdata

omit haR in
/-- The whole joint fixed-collar readout is injective on the actual positive IC. -/
theorem terminal_readout_injOn (A : Type uA) [Fintype A] [DecidableEq A] :
    let F := terminalReference d center L R hR hL
    let p := Region.basePoint F
    InjOn ((TameRelativeStateFamily.readout H F p).ancilla A).mapState
      (TameSelectedStateFamily.stateSetWithAncilla data (8*r) (by positivity)
        (MainScales.constants_working_width_lt hr hscale) A (fixedOuter d) hr
        (MainScales.constants_reference_le_data hr hscale) (by linarith) p.val) := by
  obtain ⟨Φ,hΦ⟩ := exists_terminal_recovery H center L R hR hL hr data
    hmicro hsmall hscale hbuffer hdata
  dsimp only
  intro ρ hρ σ hσ he
  exact (hΦ A ρ hρ).symm.trans ((congrArg (Φ.ancilla A).mapState he).trans (hΦ A σ hσ))

omit haR in
/-- Every prescribed joint spectator–closed-collar density has at most one
terminal extension. No nonemptiness is assumed or inferred. -/
theorem terminal_relative_subsingleton (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H
      (terminalReference d center L R hR hL))) :
    let F := terminalReference d center L R hR hL
    (TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by positivity)
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith) A τ
      (Region.basePoint F)).Subsingleton := by
  dsimp only
  intro ρ hρ σ hσ
  exact terminal_readout_injOn H center L R hR hL hr data hmicro hsmall hscale hbuffer hdata A
    hρ.1 hσ.1 (hρ.2.trans hσ.2.symm)

omit haR in
/-- The same constructed terminal recovery transports back along any actual
fixed-boundary path that remains in the supplied finite data buffer. -/
theorem exists_recovery_along_path
    (p : BufferedRegion (terminalReference d center L R hR hL) (8*r) U)
    (γ : Path p ⟨Region.basePoint (terminalReference d center L R hR hL),hbuffer⟩) :
    ∃ Φ : QChannel (TameRelativeStateFamily.FixedBasis H
        (terminalReference d center L R hR hL)) (OriginalBasis (H:=H) p.val.val),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A],
        ∀ ρ ∈ TameSelectedNearbyChannel.statesA data (fixedOuter d) hr
          (MainScales.constants_working_width_lt hr hscale)
          (MainScales.constants_reference_le_data hr hscale) p.val.val A,
          (Φ.ancilla A).mapState
            (((TameRelativeStateFamily.readout H (terminalReference d center L R hR hL)
              p.val).ancilla A).mapState ρ) = ρ := by
  obtain ⟨C,hC,hP⟩ := exists_terminal_admittedCircuit H center L R hR hL hr
    (MainScales.constants_working_width_lt hr hscale) hmicro hsmall hscale hbuffer
  exact FixedAnnulusBufferedUniqueness.exists_recovery_along_path
    (terminalReference d center L R hR hL) data hr hmicro hsmall hscale hdata hC hP γ

omit haR in
/-- Fixed-collar readout injectivity along the actual buffered path. -/
theorem readout_injOn_along_path
    (p : BufferedRegion (terminalReference d center L R hR hL) (8 * r) U)
    (γ : Path p ⟨Region.basePoint (terminalReference d center L R hR hL), hbuffer⟩)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    InjOn ((TameRelativeStateFamily.readout H (terminalReference d center L R hR hL)
      p.val).ancilla A).mapState
      (TameSelectedNearbyChannel.statesA data (fixedOuter d) hr
        (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p.val.val A) := by
  obtain ⟨Φ, hΦ⟩ := exists_recovery_along_path H center L R hR hL hr data
    hmicro hsmall hscale hbuffer hdata p γ
  intro ρ hρ σ hσ he
  exact (hΦ A ρ hρ).symm.trans ((congrArg (Φ.ancilla A).mapState he).trans (hΦ A σ hσ))

omit haR in
/-- The round-terminal specialization of fixed-annulus uniqueness, including
arbitrary correlated spectators and every prescribed joint collar state. -/
theorem relative_subsingleton_along_path
    (p : BufferedRegion (terminalReference d center L R hR hL) (8 * r) U)
    (γ : Path p ⟨Region.basePoint (terminalReference d center L R hR hL), hbuffer⟩)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H
      (terminalReference d center L R hR hL))) :
    (TameRelativeStateFamily.stateSetWithAncilla (terminalReference d center L R hR hL)
      data (8 * r) (by positivity) (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith) A τ p.val).Subsingleton := by
  obtain ⟨C, hC, hP⟩ := exists_terminal_admittedCircuit H center L R hR hL hr
    (MainScales.constants_working_width_lt hr hscale) hmicro hsmall hscale hbuffer
  exact FixedAnnulusBufferedUniqueness.relative_fiber_subsingleton_along_path
    (terminalReference d center L R hR hL) data hr hmicro hsmall hscale hdata hC hP γ A τ

omit haR in
/-- Existence and uniqueness in the prescribed joint fixed-collar fiber.

`σ` is a positive consistent witness and `hτ` identifies its collar marginal
with `τ`. The buffered path ends at the round terminal collar. -/
theorem existsUnique_relative_state_along_path
    (p : BufferedRegion (terminalReference d center L R hR hL) (8 * r) U)
    (γ : Path p ⟨Region.basePoint (terminalReference d center L R hR hL), hbuffer⟩)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H
      (terminalReference d center L R hR hL)))
    (σ : QState (A × TameSelectedStateFamily.WitnessBasis (H := H) (8 * r)
      (by positivity) (MainScales.constants_working_width_lt hr hscale) p.val.val (fixedOuter d) r))
    (hσ : σ ∈ TameSelectedStateFamily.witnessSetWithAncilla data (8 * r)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hr.le)
      (MainScales.constants_working_width_lt hr hscale) A (fixedOuter d) r
      (MainScales.constants_reference_le_data hr hscale) p.val.val)
    (hτ : ((TameRelativeStateFamily.readout H (terminalReference d center L R hR hL)
      p.val).ancilla A).mapState
      (((TameSelectedStateFamily.witnessReadout (8 * r) (by positivity)
        (MainScales.constants_working_width_lt hr hscale) (fixedOuter d) r
        p.val.val).ancilla A).mapState σ) = τ) :
    ∃! ρ, ρ ∈ TameRelativeStateFamily.stateSetWithAncilla
      (terminalReference d center L R hR hL) data (8 * r) (by positivity)
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith) A τ p.val := by
  obtain ⟨C, hC, hP⟩ := exists_terminal_admittedCircuit H center L R hR hL hr
    (MainScales.constants_working_width_lt hr hscale) hmicro hsmall hscale hbuffer
  exact FixedAnnulusBufferedUniqueness.existsUnique_relative_state_along_path
    (terminalReference d center L R hR hL) data hr hmicro hsmall hscale hdata hC hP γ A τ σ hσ hτ

end ExtendibilityPaper.RoundAnnulusRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.RoundAnnulusRecovery.exists_terminal_admittedCircuit,
      ``ExtendibilityPaper.RoundAnnulusRecovery.exists_terminal_recovery,
      ``ExtendibilityPaper.RoundAnnulusRecovery.terminal_readout_injOn,
      ``ExtendibilityPaper.RoundAnnulusRecovery.terminal_relative_subsingleton,
      ``ExtendibilityPaper.RoundAnnulusRecovery.exists_recovery_along_path,
      ``ExtendibilityPaper.RoundAnnulusRecovery.readout_injOn_along_path,
      ``ExtendibilityPaper.RoundAnnulusRecovery.relative_subsingleton_along_path,
      ``ExtendibilityPaper.RoundAnnulusRecovery.existsUnique_relative_state_along_path] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
