import ExtendibilityPaper.Quantum.FixedAnnulusRelativeUniqueness

/-!
# Fixed-annulus reconstruction within a supplied finite data domain

The path stays in the actual complete data buffer. A terminal admitted
reconstruction circuit is transported back to one physical recovery channel,
chosen before the spectator or its fixed joint collar state. This theorem
does not extend the supplied local data beyond their domain. Construction
of the terminal long collar circuit remains a geometric obligation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.FixedAnnulusBufferedUniqueness
open Geometry Geometry.TameParameterSpace Geometry.TameRelative Geometry.MicroRecipe
open TameStateFamily TameSelectedNearbyChannel ImmersedConstraints
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (F : Reference b R fixed) (data : BallDataOn H U R)
variable (hr : 0<r) (hmicro : 0<micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
variable {p q : BufferedRegion F (8*r) U}
variable {C : Geometry.Circuit (WorkingCollar.Completion b (8*r))}
variable (hC : C.Transforms
  (WorkingCollar.original b (8*r) '' (Region.collar F q.val).region)
  (WorkingCollar.visibleRegion b (8*r)))
variable (hp : HasAdmittedRecipeProvenance
  (workingSource H q.val.val (8*r) (by linarith only [hr])
    (MainScales.constants_working_width_lt hr hscale))
  (U:=U) (R:=R) (WorkingCollar.selectedWitnessRegion b (8*r) fixed (2*r)) r
  (standardScheduledConfigurations d micro r) C)
include hmicro hsmall hdata hC hp

/-- Compose the terminal recovery with the existing physical backward path
channel. Both are fixed before choosing any correlated spectator. -/
theorem exists_recovery_along_path (γ : Path p q) :
    ∃ Φ : QChannel (TameRelativeStateFamily.FixedBasis H F) (OriginalBasis (H:=H) p.val.val),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A],
        ∀ ρ ∈ statesA data fixed hr (MainScales.constants_working_width_lt hr hscale)
          (MainScales.constants_reference_le_data hr hscale) p.val.val A,
          (Φ.ancilla A).mapState
            (((TameRelativeStateFamily.readout H F p.val).ancilla A).mapState ρ) = ρ := by
  obtain ⟨Φ,hΦ⟩ := FixedAnnulusRelativeUniqueness.exists_original_recovery_of_admittedCircuit
    F data q.val (8*r) (by linarith only [hr])
    (MainScales.constants_working_width_lt hr hscale) hr
    (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) hC hp hdata
  let Ψ := ((TameSelectedTransport.bufferedTransport.{u,v,w,uA} data F.base fixed
    hr hmicro hsmall hscale F.fixed_clopen hdata).comparison
      (γ.map (TameRelativePointBridge.bufferedHomeomorph F (8*r) U).continuous)).backward
  refine ⟨Ψ.comp Φ,?_⟩
  intro A _ _ ρ hρ
  let T := TameRelativeTransport.bufferedPhysicalTransport F data hr hmicro hsmall hscale hdata A
  let e := T.transport.comparison γ
  have hread : ((TameRelativeStateFamily.readout H F q.val).ancilla A).mapState
      (e.forward.mapState ρ) =
      ((TameRelativeStateFamily.readout H F p.val).ancilla A).mapState ρ :=
    T.preservesReadout p q γ ρ hρ
  have hback : e.backward = Ψ.ancilla A := T.backward_eq γ
  rw [QChannel.mapState_ancilla_comp,← hread,hΦ A _ (e.forward_mem ρ hρ),← hback]
  exact e.backward_forward ρ hρ

theorem fixed_readout_injOn_along_path (γ : Path p q)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    InjOn ((TameRelativeStateFamily.readout H F p.val).ancilla A).mapState
      (statesA data fixed hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p.val.val A) := by
  obtain ⟨Φ,hΦ⟩ := exists_recovery_along_path F data hr hmicro hsmall hscale hdata hC hp γ
  intro ρ hρ σ hσ heq
  exact (hΦ A ρ hρ).symm.trans
    ((congrArg (Φ.ancilla A).mapState heq).trans (hΦ A σ hσ))

theorem relative_fiber_subsingleton_along_path (γ : Path p q)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F)) :
    (TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p.val).Subsingleton := by
  intro ρ hρ σ hσ
  exact fixed_readout_injOn_along_path F data hr hmicro hsmall hscale hdata hC hp γ A
    hρ.1 hσ.1 (hρ.2.trans hσ.2.symm)

/-- Nonemptiness is certified by this actual positive selected witness,
with exactly the prescribed joint spectator/collar marginal. -/
theorem existsUnique_relative_state_along_path (γ : Path p q)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (τ : QState (A × TameRelativeStateFamily.FixedBasis H F))
    (σ : QState (A × TameSelectedStateFamily.WitnessBasis (H:=H) (8*r)
      (by linarith only [hr]) (MainScales.constants_working_width_lt hr hscale) p.val.val fixed r))
    (hσ : σ ∈ TameSelectedStateFamily.witnessSetWithAncilla data (8*r)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hr.le) (MainScales.constants_working_width_lt hr hscale) A fixed r
      (MainScales.constants_reference_le_data hr hscale) p.val.val)
    (hτ : ((TameRelativeStateFamily.readout H F p.val).ancilla A).mapState
      (((TameSelectedStateFamily.witnessReadout (8*r) (by linarith only [hr])
        (MainScales.constants_working_width_lt hr hscale) fixed r p.val.val).ancilla A).mapState σ) = τ) :
    ∃! ρ, ρ ∈ TameRelativeStateFamily.stateSetWithAncilla F data (8*r) (by linarith only [hr])
      (MainScales.constants_working_width_lt hr hscale) hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) A τ p.val := by
  refine ⟨_,⟨?_,hτ⟩,?_⟩
  · exact (TameSelectedStateFamily.mem_stateSetWithAncilla_iff data (8*r) (by linarith only [hr])
      (MainScales.constants_working_width_lt hr hscale) A fixed hr
      (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) p.val.val _).mpr
        ⟨σ,hσ,rfl⟩
  · intro ψ hψ
    exact relative_fiber_subsingleton_along_path F data hr hmicro hsmall hscale hdata hC hp γ A τ hψ
      ⟨(TameSelectedStateFamily.mem_stateSetWithAncilla_iff data (8*r) (by linarith only [hr])
        (MainScales.constants_working_width_lt hr hscale) A fixed hr
        (MainScales.constants_reference_le_data hr hscale) (by linarith only [hr]) p.val.val _).mpr
          ⟨σ,hσ,rfl⟩,hτ⟩

end ExtendibilityPaper.FixedAnnulusBufferedUniqueness

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FixedAnnulusBufferedUniqueness.exists_recovery_along_path,
      ``ExtendibilityPaper.FixedAnnulusBufferedUniqueness.fixed_readout_injOn_along_path,
      ``ExtendibilityPaper.FixedAnnulusBufferedUniqueness.relative_fiber_subsingleton_along_path,
      ``ExtendibilityPaper.FixedAnnulusBufferedUniqueness.existsUnique_relative_state_along_path] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
