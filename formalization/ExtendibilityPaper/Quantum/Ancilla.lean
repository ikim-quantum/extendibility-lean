import ExtendibilityPaper.Quantum.Basic

noncomputable section
namespace ExtendibilityPaper.QChannel
variable {A B C D : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

@[simp] theorem mapState_ancilla_comp (Ψ : QChannel B C) (Φ : QChannel A B)
    (ρ : QState (D × A)) :
    ((Ψ.comp Φ).ancilla D).mapState ρ =
      (Ψ.ancilla D).mapState ((Φ.ancilla D).mapState ρ) := by
  apply QState.ext
  change Matrix.idTensorMapLM (Ψ.toLinearMap.comp Φ.toLinearMap) ρ.val = _
  rw [Matrix.idTensorMapLM_comp]
  rfl

end ExtendibilityPaper.QChannel
