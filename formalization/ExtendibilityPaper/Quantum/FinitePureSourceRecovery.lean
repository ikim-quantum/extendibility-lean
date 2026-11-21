import ExtendibilityPaper.Quantum.FiniteReadout
import ExtendibilityPaper.Quantum.PureReferenceRecovery

/-!
# An actual finite source as the reference purification

Regroup the unused physical factors together with the original purifier.
The resulting state is pure and has exactly the original support marginal.
Recovery on this enlarged spectator therefore tests the canonical local
recovery property, with the same channel and without changing the reference.
-/

noncomputable section
namespace ExtendibilityPaper.FiniteSystem
open Matrix LocalPurifiabilityEntropy

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {V L : Finset Ω}
variable (A : Type*) [Fintype A] [DecidableEq A]

/-- Discarding the entire enlarged spectator gives the literal physical
support marginal. This is an equality on every operator. -/
theorem regroup_physical_marginal (h : L ⊆ V) (X : Operator (A × Basis H V)) :
    partialTraceLeft ((QChannel.reindex (regroup (H:=H) A h)).toLinearMap X) =
      (restriction h).toLinearMap (partialTraceLeft X) := by
  have ht := ancilla_traceLeft (restriction (H:=H) h) X
  ext l m
  change (∑ a : A × Basis H (V \ L),
      X (a.1,paste h l a.2) (a.1,paste h m a.2)) = _
  rw [Fintype.sum_prod_type]
  exact congrFun (congrFun ht l) m

/-- Any actual pure extension of a finite source becomes a purification
of its chosen support after adjoining the unused sites to the spectator. -/
theorem regroup_is_purification (h : L ⊆ V) (σ : QState (Basis H V))
    (ρ : QState (A × Basis H V)) (hρ : IsPure ρ)
    (hm : partialTraceLeft ρ.val = σ.val) :
    IsPure ((QChannel.reindex (regroup (H:=H) A h)).mapState ρ) ∧
      partialTraceLeft ((QChannel.reindex (regroup (H:=H) A h)).mapState ρ).val =
        (restrictState h σ).val := by
  refine ⟨regroup_preserves_purity A h ρ hρ,?_⟩
  change partialTraceLeft ((QChannel.reindex (regroup (H:=H) A h)).toLinearMap ρ.val) = _
  rw [regroup_physical_marginal,hm]
  rfl

variable {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- The physical recovery tested on the actual finite source's pure
extension is exactly recovery for its original support marginal. -/
theorem recoveryFor_iff_on_regrouped_pure_source (h : L ⊆ V)
    (σ : QState (Basis H V)) (input : QChannel (Basis H L) B)
    (output : QChannel (Basis H L) C) (Φ : QChannel B C)
    (ρ : QState (A × Basis H V)) (hρ : IsPure ρ)
    (hm : partialTraceLeft ρ.val = σ.val) :
    RecoveryFor (restrictState h σ) input output Φ ↔
      (Φ.ancilla (A × Basis H (V \ L))).mapState
        ((input.ancilla (A × Basis H (V \ L))).mapState
          ((QChannel.reindex (regroup (H:=H) A h)).mapState ρ)) =
      (output.ancilla (A × Basis H (V \ L))).mapState
        ((QChannel.reindex (regroup (H:=H) A h)).mapState ρ) := by
  obtain ⟨hp,hm'⟩ := regroup_is_purification A h σ ρ hρ hm
  exact PureReferenceRecovery.recoveryFor_iff_on_pure_extension
    (restrictState h σ) input output Φ _ hp hm'

theorem locallyRecoverable_iff_on_regrouped_pure_source (h : L ⊆ V)
    (σ : QState (Basis H V)) (input : QChannel (Basis H L) B)
    (output : QChannel (Basis H L) C)
    (ρ : QState (A × Basis H V)) (hρ : IsPure ρ)
    (hm : partialTraceLeft ρ.val = σ.val) :
    LocallyRecoverable (restrictState h σ) input output ↔
      ∃ Φ : QChannel B C, (Φ.ancilla (A × Basis H (V \ L))).mapState
        ((input.ancilla (A × Basis H (V \ L))).mapState
          ((QChannel.reindex (regroup (H:=H) A h)).mapState ρ)) =
      (output.ancilla (A × Basis H (V \ L))).mapState
        ((QChannel.reindex (regroup (H:=H) A h)).mapState ρ) := by
  apply exists_congr
  intro Φ
  exact recoveryFor_iff_on_regrouped_pure_source A h σ input output Φ ρ hρ hm

end ExtendibilityPaper.FiniteSystem

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteSystem.regroup_physical_marginal,
      ``ExtendibilityPaper.FiniteSystem.regroup_is_purification,
      ``ExtendibilityPaper.FiniteSystem.recoveryFor_iff_on_regrouped_pure_source,
      ``ExtendibilityPaper.FiniteSystem.locallyRecoverable_iff_on_regrouped_pure_source] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
