import ExtendibilityPaper.Quantum.ImmersedStateRecovery
import ExtendibilityPaper.Quantum.RecoveryRelabel

/-!
# Testing recovery on an arbitrary actual purification

The purifying system need not be minimal or canonically chosen. In the
annular construction it includes the external purifier and the shared outer
shell. Recovery on this actual pure state is equivalent to the canonical
test defining local extendibility, with exactly the same physical channel.
-/

noncomputable section
open scoped ComplexOrder
namespace ExtendibilityPaper.PureReferenceRecovery
open Matrix MarkovTensor LocalPurifiabilityEntropy

variable {A B X Y Z : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable [Fintype Z] [DecidableEq Z]

/-- Purifications of the same physical marginal are related by a channel
acting only on their purifying systems, without any dimension inequality. -/
theorem exists_left_channel_between_purifications (ρ : QState (A × X))
    (τ : QState (B × X)) (hρ : IsPure ρ) (hτ : IsPure τ)
    (hm : partialTraceLeft ρ.val = partialTraceLeft τ.val) :
    ∃ Φ : QChannel A B, (amplifyLeft Φ).mapState ρ = τ := by
  let ρ' := relabel (Equiv.prodComm A X) ρ
  let τ' := relabel (Equiv.prodComm B X) τ
  have hm' : partialTraceRight ρ'.val = partialTraceRight τ'.val := hm
  obtain ⟨Φ,hΦ⟩ := ImmersedStateRecovery.exists_channel_between_purifications
    ρ' τ' (hρ.relabel _) (hτ.relabel _) hm'
  refine ⟨Φ,QState.ext ?_⟩
  have h := congrArg QState.val hΦ
  ext ⟨b,x⟩ ⟨c,y⟩
  exact congrFun (congrFun h (x,b)) (y,c)

theorem ancilla_amplifyLeft (Φ : QChannel A B) (Ψ : QChannel X Y)
    (ρ : QState (A × X)) :
    (Ψ.ancilla B).mapState ((amplifyLeft Φ).mapState ρ) =
      (amplifyLeft Φ).mapState ((Ψ.ancilla A).mapState ρ) :=
  QState.ext (MarkovTensor.interchange Φ.toLinearMap Ψ.toLinearMap ρ.val)

/-- The same recovery channel can be tested on any pure correlated
extension of the reference, including a singular or nonminimal purification. -/
theorem recoveryFor_iff_on_pure_extension (σ : QState X)
    (input : QChannel X Y) (output : QChannel X Z) (Φ : QChannel Y Z)
    (ρ : QState (A × X)) (hρ : IsPure ρ) (hm : partialTraceLeft ρ.val = σ.val) :
    RecoveryFor σ input output Φ ↔
      (Φ.ancilla A).mapState ((input.ancilla A).mapState ρ) =
        (output.ancilla A).mapState ρ := by
  constructor
  · exact fun h => h.on_state ρ hm
  · intro h
    obtain ⟨Ψ,hΨ⟩ := exists_left_channel_between_purifications ρ σ.purification hρ
      ⟨purificationVector (σ.positive.isHermitian.cfc Real.sqrt),rfl⟩
      (hm.trans (canonicalPurification_marginal σ).symm)
    rw [recoveryFor_iff_on_purification,← hΨ]
    rw [ancilla_amplifyLeft,ancilla_amplifyLeft,ancilla_amplifyLeft,h]

theorem locallyRecoverable_iff_on_pure_extension (σ : QState X)
    (input : QChannel X Y) (output : QChannel X Z)
    (ρ : QState (A × X)) (hρ : IsPure ρ) (hm : partialTraceLeft ρ.val = σ.val) :
    LocallyRecoverable σ input output ↔
      ∃ Φ : QChannel Y Z, (Φ.ancilla A).mapState ((input.ancilla A).mapState ρ) =
        (output.ancilla A).mapState ρ := by
  apply exists_congr
  intro Φ
  exact recoveryFor_iff_on_pure_extension σ input output Φ ρ hρ hm

variable {C D E : Type*}
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable [Fintype E] [DecidableEq E]

/-- The doubled-state criterion applies to the actual pure reference
used by the annular proof, including its full joint outer-shell spectator. -/
theorem locallyExtendible_iff_doubled_of_purification
    (σ : QState (B × (C × (D × E))))
    (ρ : QState (A × (B × (C × (D × E)))))
    (hρ : IsPure ρ) (hm : partialTraceLeft ρ.val = σ.val) :
    LocallyExtendible σ ↔
      ∃ τ : QState (A × (B × (C × (C × D)))),
        ImmersedStateRecovery.doubledABC.mapState τ = (readBC.ancilla A).mapState ρ ∧
        ImmersedStateRecovery.doubledACD.mapState τ = ImmersedStateRecovery.originalACD.mapState ρ := by
  exact (locallyRecoverable_iff_on_pure_extension σ readBE readBC ρ hρ hm).trans
    (ImmersedStateRecovery.recovery_iff_doubled ρ hρ)

end ExtendibilityPaper.PureReferenceRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.PureReferenceRecovery.exists_left_channel_between_purifications,
      ``ExtendibilityPaper.PureReferenceRecovery.ancilla_amplifyLeft,
      ``ExtendibilityPaper.PureReferenceRecovery.recoveryFor_iff_on_pure_extension,
      ``ExtendibilityPaper.PureReferenceRecovery.locallyRecoverable_iff_on_pure_extension,
      ``ExtendibilityPaper.PureReferenceRecovery.locallyExtendible_iff_doubled_of_purification] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
