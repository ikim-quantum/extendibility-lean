import QICLean.Analysis.Entropy

/-!
# Reversing the endpoints of a quantum Markov chain

The condition `I(A:C | B) = 0` is symmetric in the two endpoints.  Here the
symmetry is proved for QICLean's exact SSA equality predicate, including the
index changes in all three marginals.  No positivity or invertibility is
needed for this entropy symmetry; Hermiticity suffices.
-/

noncomputable section

open Matrix

namespace ExtendibilityPaper

/-- Read a tripartite index in the opposite order, preserving the middle. -/
def reverseEndpoints (A B C : Type*) : (C × B × A) ≃ (A × B × C) where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem reverseEndpoints_apply {A B C : Type*} (c : C) (b : B) (a : A) :
    reverseEndpoints A B C (c, b, a) = (a, b, c) := rfl

variable {dA dB dC : ℕ}

/-- The same operator on `C ⊗ B ⊗ A` instead of `A ⊗ B ⊗ C`. -/
def reverseTripartite
    (ρ : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ) :
    Matrix (Fin dC × Fin dB × Fin dA)
      (Fin dC × Fin dB × Fin dA) ℂ :=
  ρ.submatrix (reverseEndpoints (Fin dA) (Fin dB) (Fin dC))
    (reverseEndpoints (Fin dA) (Fin dB) (Fin dC))

@[simp]
theorem reverseTripartite_reverseTripartite
    (ρ : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ) :
    reverseTripartite (reverseTripartite ρ) = ρ := rfl

/-- The new first marginal is the old last marginal, with its factors swapped. -/
theorem traceA_reverseTripartite
    (ρ : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ) :
    traceA_ABC (reverseTripartite ρ) =
      (traceC_ABC ρ).submatrix (Equiv.prodComm (Fin dB) (Fin dA))
        (Equiv.prodComm (Fin dB) (Fin dA)) := rfl

/-- The new last marginal is the old first marginal, with its factors swapped. -/
theorem traceC_reverseTripartite
    (ρ : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ) :
    traceC_ABC (reverseTripartite ρ) =
      (traceA_ABC ρ).submatrix (Equiv.prodComm (Fin dC) (Fin dB))
        (Equiv.prodComm (Fin dC) (Fin dB)) := rfl

/-- Reversing the endpoints leaves the middle marginal unchanged. -/
theorem traceAC_reverseTripartite
    (ρ : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ) :
    traceAC_ABC (reverseTripartite ρ) = traceAC_ABC ρ := by
  ext b b'
  change (∑ c, ∑ a, ρ (a, b, c) (a, b', c)) =
    ∑ a, ∑ c, ρ (a, b, c) (a, b', c)
  exact Finset.sum_comm

theorem reverseTripartite_isHermitian
    {ρ : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ}
    (hρ : ρ.IsHermitian) : (reverseTripartite ρ).IsHermitian :=
  hρ.submatrix (reverseEndpoints (Fin dA) (Fin dB) (Fin dC))

/-- Equality in strong subadditivity is symmetric in its two endpoints. -/
theorem isSSAEquality_reverseTripartite
    (ρ : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ)
    (hρ : ρ.IsHermitian) (hEq : IsSSAEquality ρ hρ) :
    IsSSAEquality (reverseTripartite ρ) (reverseTripartite_isHermitian hρ) := by
  have hABC :
      vonNeumannEntropy (reverseTripartite ρ) (reverseTripartite_isHermitian hρ) =
        vonNeumannEntropy ρ hρ := by
    exact vonNeumannEntropy_submatrix_equiv
      (reverseEndpoints (Fin dA) (Fin dB) (Fin dC)) ρ hρ
  have hB :
      vonNeumannEntropy (traceAC_ABC (reverseTripartite ρ))
          (traceAC_ABC_isHermitian (reverseTripartite_isHermitian hρ)) =
        vonNeumannEntropy (traceAC_ABC ρ) (traceAC_ABC_isHermitian hρ) :=
    vonNeumannEntropy_congr (traceAC_reverseTripartite ρ) _ _
  have hCB :
      vonNeumannEntropy (traceC_ABC (reverseTripartite ρ))
          (traceC_ABC_isHermitian (reverseTripartite_isHermitian hρ)) =
        vonNeumannEntropy (traceA_ABC ρ) (traceA_ABC_isHermitian hρ) := by
    calc
      _ = vonNeumannEntropy
          ((traceA_ABC ρ).submatrix (Equiv.prodComm (Fin dC) (Fin dB))
            (Equiv.prodComm (Fin dC) (Fin dB)))
          ((traceA_ABC_isHermitian hρ).submatrix
            (Equiv.prodComm (Fin dC) (Fin dB))) :=
        vonNeumannEntropy_congr (traceC_reverseTripartite ρ) _ _
      _ = _ := vonNeumannEntropy_submatrix_equiv
        (Equiv.prodComm (Fin dC) (Fin dB)) _ _
  have hBA :
      vonNeumannEntropy (traceA_ABC (reverseTripartite ρ))
          (traceA_ABC_isHermitian (reverseTripartite_isHermitian hρ)) =
        vonNeumannEntropy (traceC_ABC ρ) (traceC_ABC_isHermitian hρ) := by
    calc
      _ = vonNeumannEntropy
          ((traceC_ABC ρ).submatrix (Equiv.prodComm (Fin dB) (Fin dA))
            (Equiv.prodComm (Fin dB) (Fin dA)))
          ((traceC_ABC_isHermitian hρ).submatrix
            (Equiv.prodComm (Fin dB) (Fin dA))) :=
        vonNeumannEntropy_congr (traceA_reverseTripartite ρ) _ _
      _ = _ := vonNeumannEntropy_submatrix_equiv
        (Equiv.prodComm (Fin dB) (Fin dA)) _ _
  unfold IsSSAEquality at hEq ⊢
  rw [hABC, hB, hCB, hBA]
  exact hEq.trans (add_comm _ _)

theorem isSSAEquality_reverseTripartite_iff
    (ρ : Matrix (Fin dA × Fin dB × Fin dC)
      (Fin dA × Fin dB × Fin dC) ℂ)
    (hρ : ρ.IsHermitian) :
    IsSSAEquality (reverseTripartite ρ) (reverseTripartite_isHermitian hρ) ↔
      IsSSAEquality ρ hρ := by
  constructor
  · intro h
    exact isSSAEquality_reverseTripartite (reverseTripartite ρ)
      (reverseTripartite_isHermitian hρ) h
  · exact isSSAEquality_reverseTripartite ρ hρ

end ExtendibilityPaper
