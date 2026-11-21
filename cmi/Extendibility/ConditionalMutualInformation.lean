import QuantumInfo.Finite.Entropy.SSA

/-!
# Nonnegativity of quantum conditional mutual information

For an arbitrary finite-dimensional tripartite density matrix ρ on A ⊗ B ⊗ C,
I(A:C|B) = S(AB) + S(BC) - S(B) - S(ABC) ≥ 0.

Strong subadditivity is an imported theorem, not a hypothesis or an axiom.
`MState` packages positivity and trace one. No full-rank assumption is needed.
-/

noncomputable section

namespace Extendibility

variable {A B C : Type*}
variable [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- I(A:C|B), in its four-entropy form (natural logarithms). -/
def conditionalMutualInformation (ρ : MState (A × B × C)) : ℝ :=
  Sᵥₙ ρ.assoc'.traceRight + Sᵥₙ ρ.traceLeft -
    Sᵥₙ ρ.traceLeft.traceRight - Sᵥₙ ρ

/-- The four-entropy definition agrees with the library's S(A|B) - S(A|BC). -/
theorem conditionalMutualInformation_eq_qcmi (ρ : MState (A × B × C)) :
    conditionalMutualInformation ρ = qcmi ρ := by
  simp only [conditionalMutualInformation, qcmi, qConditionalEnt,
    MState.traceRight_left_assoc']
  ring

/-- Strong subadditivity implies I(A:C|B) ≥ 0 for every tripartite state. -/
theorem conditionalMutualInformation_nonneg (ρ : MState (A × B × C)) :
    0 ≤ conditionalMutualInformation ρ := by
  have hSSA := Sᵥₙ_strong_subadditivity ρ
  dsimp at hSSA
  unfold conditionalMutualInformation
  linarith

/-- The same result stated using the upstream library's conditional mutual information. -/
theorem qcmi_nonnegative (ρ : MState (A × B × C)) : 0 ≤ qcmi ρ := by
  rw [← conditionalMutualInformation_eq_qcmi]
  exact conditionalMutualInformation_nonneg ρ

end Extendibility
