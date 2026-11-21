import ExtendibilityPaper.Quantum.Purification

/-!
# Local recovery, with an arbitrary spectator

Source: Definition `def:loc_extend` and Proposition `prop:extendible-match`.
The input and output may be arbitrary channel readouts of one reference
system. In particular, the manuscript's BE → BC recovery may discard E.
`RecoveryFor.on_extension` shows that the channel tested on a purification
works for every correlated extension of the same reference state.
-/

noncomputable section
open scoped ComplexOrder
open Matrix

namespace ExtendibilityPaper

variable {A B C D : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- `R` recovers the output readout from the input readout on the canonical
purification of `σ`, retaining all correlations with the purifying factor. -/
def RecoveryFor (σ : QState A) (input : QChannel A B) (output : QChannel A C)
    (R : QChannel B C) : Prop :=
  idTensorMap (R.comp input).toLinearMap (canonicalPurification σ) =
    idTensorMap output.toLinearMap (canonicalPurification σ)

/-- Some channel recovers the output from the input in the purification test. -/
def LocallyRecoverable (σ : QState A) (input : QChannel A B)
    (output : QChannel A C) : Prop :=
  ∃ R, RecoveryFor σ input output R

/-- The fixed recovery `R` works for every positive extension of `σ` and every
finite spectator `D`. No full-rank or product-state hypothesis is required. -/
theorem RecoveryFor.on_extension {σ : QState A} {input : QChannel A B}
    {output : QChannel A C} {R : QChannel B C} (h : RecoveryFor σ input output R)
    (ρ : Operator (D × A)) (hρ : ρ.PosSemidef)
    (hmargin : partialTraceLeft ρ = σ.val) :
    idTensorMap R.toLinearMap (idTensorMap input.toLinearMap ρ) =
      idTensorMap output.toLinearMap ρ := by
  have hh := purification_test_on_extension σ (R.comp input).toLinearMap
    output.toLinearMap h ρ hρ hmargin
  change idTensorMapLM (R.toLinearMap.comp input.toLinearMap) ρ = _ at hh
  rw [idTensorMapLM_comp] at hh
  exact hh

/-- Density-matrix form of `RecoveryFor.on_extension`: the same physical
channel acts beside every finite spectator, preserving its correlations. -/
theorem RecoveryFor.on_state {σ : QState A} {input : QChannel A B}
    {output : QChannel A C} {R : QChannel B C} (h : RecoveryFor σ input output R)
    (ρ : QState (D × A)) (hmargin : partialTraceLeft ρ.val = σ.val) :
    (R.ancilla D).mapState ((input.ancilla D).mapState ρ) =
      (output.ancilla D).mapState ρ := by
  apply QState.ext
  exact h.on_extension ρ.val ρ.positive hmargin

/-- Matching retained inputs and the full reference marginal forces matching outputs.

This is Proposition `prop:extendible-match`, generalized to arbitrary channel readouts. -/
theorem LocallyRecoverable.outputs_eq {σ : QState A} {input : QChannel A B}
    {output : QChannel A C} (h : LocallyRecoverable σ input output)
    (ρ τ : QState (D × A))
    (hρ : partialTraceLeft ρ.val = σ.val) (hτ : partialTraceLeft τ.val = σ.val)
    (hin : (input.ancilla D).mapState ρ = (input.ancilla D).mapState τ) :
    (output.ancilla D).mapState ρ = (output.ancilla D).mapState τ := by
  obtain ⟨R, hR⟩ := h
  rw [← hR.on_state ρ hρ, ← hR.on_state τ hτ, hin]

end ExtendibilityPaper
