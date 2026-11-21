import ExtendibilityPaper.Quantum.Basic
import ExtendibilityPaper.Quantum.MarkovEntropy
import QICLean.Channel.Schwarz.SSAEqualityPetzRecovery

/-!
# Concrete recovery channels for a quantum Markov chain

Both endpoint recovery channels are completely positive and trace preserving.
The completed Petz channel handles singular density matrices as well.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace ExtendibilityPaper

variable {dA dB dC : ℕ}

/-- The completed Petz channel recovering the right endpoint. -/
def rightPetz (ρ : QState (Fin dA × Fin dB × Fin dC)) :
    QChannel (Fin dB) (Fin dB × Fin dC) where
  toLinearMap := partialTraceRightPetzChannel (traceA_ABC ρ.val)
    (traceLeftA_posSemidef ρ.positive)
  cptp := partialTraceRightPetzChannel_traceA_ABC_isKrausCPTP
    ρ.val ⟨ρ.positive, ρ.trace_one⟩

/-- Equality in SSA gives exact right recovery. -/
theorem rightPetz_recovers (ρ : QState (Fin dA × Fin dB × Fin dC))
    (hSSA : IsSSAEquality ρ.val ρ.positive.isHermitian) :
    idTensorMapLM (δ := Fin dA) (rightPetz ρ).toLinearMap
      (traceC_ABC ρ.val) = ρ.val :=
  idTensor_partialTraceRightPetzChannel_traceC_ABC_eq_of_isSSAEquality
    ρ.val ⟨ρ.positive, ρ.trace_one⟩ hSSA

/-- Reversing the endpoint order preserves the density-matrix conditions. -/
def reverseState (ρ : QState (Fin dA × Fin dB × Fin dC)) :
    QState (Fin dC × Fin dB × Fin dA) where
  val := reverseTripartite ρ.val
  positive := ρ.positive.submatrix (reverseEndpoints (Fin dA) (Fin dB) (Fin dC))
  trace_one := by
    change (ρ.val.submatrix (reverseEndpoints (Fin dA) (Fin dB) (Fin dC))
      (reverseEndpoints (Fin dA) (Fin dB) (Fin dC))).trace = 1
    rw [Matrix.trace_submatrix_equiv, ρ.trace_one]

/-- Recover the left endpoint by reversing the Markov chain and swapping the
output factors of its completed Petz channel. -/
def leftPetz (ρ : QState (Fin dA × Fin dB × Fin dC)) :
    QChannel (Fin dB) (Fin dA × Fin dB) where
  toLinearMap := (equivReindexMap (Equiv.prodComm (Fin dB) (Fin dA))).comp
    (rightPetz (reverseState ρ)).toLinearMap
  cptp := isKrausCPTP_comp (rightPetz (reverseState ρ)).cptp
    (equivReindexMap_isKrausCPTP (Equiv.prodComm (Fin dB) (Fin dA)))

/-- The left recovery equation, with `A B` grouped as the output of a channel. -/
theorem leftPetz_recovers (ρ : QState (Fin dA × Fin dB × Fin dC))
    (hSSA : IsSSAEquality ρ.val ρ.positive.isHermitian) :
    tensorMapIdLM (δ := Fin dC) (leftPetz ρ).toLinearMap
      (traceA_ABC ρ.val) =
      ρ.val.submatrix (Equiv.prodAssoc (Fin dA) (Fin dB) (Fin dC))
        (Equiv.prodAssoc (Fin dA) (Fin dB) (Fin dC)) := by
  have hrev := rightPetz_recovers (reverseState ρ)
    (isSSAEquality_reverseTripartite ρ.val ρ.positive.isHermitian hSSA)
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  have hentry := congrFun (congrFun hrev (c, b, a)) (c', b', a')
  simp only [idTensorMapLM_apply, idTensorMap_apply] at hentry
  change ((rightPetz (reverseState ρ)).toLinearMap
    (bipartiteSlice (traceA_ABC ρ.val) c c')) (b, a) (b', a') = _
  convert hentry using 1 <;> rfl

/-- Existence form used by the overlapping-state gluing argument. -/
theorem exists_left_recovery (ρ : QState (Fin dA × Fin dB × Fin dC))
    (hSSA : IsSSAEquality ρ.val ρ.positive.isHermitian) :
    ∃ α : QChannel (Fin dB) (Fin dA × Fin dB),
      tensorMapIdLM (δ := Fin dC) α.toLinearMap (traceA_ABC ρ.val) =
        ρ.val.submatrix (Equiv.prodAssoc (Fin dA) (Fin dB) (Fin dC))
          (Equiv.prodAssoc (Fin dA) (Fin dB) (Fin dC)) :=
  ⟨leftPetz ρ, leftPetz_recovers ρ hSSA⟩

end ExtendibilityPaper
