import ExtendibilityPaper.Quantum.MarkovTensor

/-! The algebraic heart of Markov gluing. Two recoveries act on disjoint
factors of the *joint* overlap state. Their commutation preserves both parents. -/

noncomputable section

namespace ExtendibilityPaper.MarkovGluing

open MarkovTensor

variable {A B C D : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- Erase `A` from the left parent, retaining the full joint `BC` state. -/
def leftOverlap (ρ : Operator ((A × B) × C)) : Operator (B × C) :=
  Matrix.tensorMapIdLM discardLeft ρ

/-- Erase `D` from the right parent, retaining the full joint `BC` state. -/
def rightOverlap (σ : Operator (B × (C × D))) : Operator (B × C) :=
  Matrix.idTensorMapLM Matrix.partialTraceRightLM σ

/-- Erase `D` from the merged state. -/
def retainABC (τ : Operator ((A × B) × (C × D))) : Operator ((A × B) × C) :=
  Matrix.idTensorMapLM Matrix.partialTraceRightLM τ

/-- Erase `A` from the merged state. -/
def retainBCD (τ : Operator ((A × B) × (C × D))) : Operator (B × (C × D)) :=
  Matrix.tensorMapIdLM discardLeft τ

/-- Apply the right parent's recovery channel to the left parent. -/
def gluedState (β : QChannel C (C × D)) (ρ : QState ((A × B) × C)) :
    QState ((A × B) × (C × D)) :=
  (β.ancilla (A × B)).mapState ρ

@[simp] theorem gluedState_val (β : QChannel C (C × D))
    (ρ : QState ((A × B) × C)) :
    (gluedState β ρ).val = Matrix.idTensorMapLM β.toLinearMap ρ.val := rfl

/-- The two construction orders give exactly the same positive state. -/
theorem gluedState_eq_leftRecovery
    (α : QChannel B (A × B)) (β : QChannel C (C × D))
    (ρ : QState ((A × B) × C)) (σ : QState (B × (C × D)))
    (hleft : Matrix.tensorMapIdLM α.toLinearMap (leftOverlap ρ.val) = ρ.val)
    (hright : Matrix.idTensorMapLM β.toLinearMap (leftOverlap ρ.val) = σ.val) :
    (gluedState β ρ).val = Matrix.tensorMapIdLM α.toLinearMap σ.val := by
  rw [gluedState_val, ← hleft, interchange, hright]

/-- Full joint overlap and recovery of each parent suffice for both marginal
identities. Positivity and normalization are carried by `gluedState`. -/
theorem gluedState_marginals
    (α : QChannel B (A × B)) (β : QChannel C (C × D))
    (ρ : QState ((A × B) × C)) (σ : QState (B × (C × D)))
    (hoverlap : leftOverlap ρ.val = rightOverlap σ.val)
    (hleft : Matrix.tensorMapIdLM α.toLinearMap (leftOverlap ρ.val) = ρ.val)
    (hright : Matrix.idTensorMapLM β.toLinearMap (rightOverlap σ.val) = σ.val) :
    retainABC (gluedState β ρ).val = ρ.val ∧
      retainBCD (gluedState β ρ).val = σ.val := by
  have hright' : Matrix.idTensorMapLM β.toLinearMap (leftOverlap ρ.val) = σ.val := by
    rw [hoverlap, hright]
  constructor
  · rw [gluedState_eq_leftRecovery α β ρ σ hleft hright']
    unfold retainABC
    rw [interchange]
    change Matrix.tensorMapIdLM α.toLinearMap (rightOverlap σ.val) = ρ.val
    rw [← hoverlap, hleft]
  · change Matrix.tensorMapIdLM discardLeft
        (Matrix.idTensorMapLM β.toLinearMap ρ.val) = σ.val
    rw [← interchange]
    exact hright'

end ExtendibilityPaper.MarkovGluing
