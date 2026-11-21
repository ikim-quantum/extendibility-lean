import QICLean.Algebra.MatrixAux

/-!
# Isometric matching of rectangular Gram factors

Two rectangular matrices with the same column Gram matrix are related by an
isometry when the first matrix has full row rank.  The isometry is constructed
explicitly using the inverse of its row Gram matrix.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace ExtendibilityPaper

variable {E F G : Type*}
variable [Fintype E] [DecidableEq E] [Fintype F] [Fintype G]

/-- Equal column Gram matrices admit an isometric matching when the first
factor's row Gram matrix is invertible. -/
theorem exists_isometry_of_gram_eq_of_isUnit
    (X : Matrix E F ℂ) (Y : Matrix G F ℂ)
    (hgram : Xᴴ * X = Yᴴ * Y) (hX : IsUnit (X * Xᴴ)) :
    ∃ V : Matrix G E ℂ, Vᴴ * V = 1 ∧ V * X = Y := by
  let K := (X * Xᴴ)⁻¹
  have hdet : IsUnit (X * Xᴴ).det := (X * Xᴴ).isUnit_iff_isUnit_det.mp hX
  have hK : Kᴴ = K := (isHermitian_mul_conjTranspose_self X).inv.eq
  have hKleft : K * (X * Xᴴ) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hKright : (X * Xᴴ) * K = 1 := Matrix.mul_nonsing_inv _ hdet
  let V : Matrix G E ℂ := Y * Xᴴ * K
  have hVY : Vᴴ * Y = X := by
    calc
      _ = K * X * (Yᴴ * Y) := by
        simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hK, Matrix.mul_assoc]
      _ = K * X * (Xᴴ * X) := by rw [← hgram]
      _ = (K * (X * Xᴴ)) * X := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hKleft, Matrix.one_mul]
  have hYV : Yᴴ * V = Xᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hVY
  have hVV : Vᴴ * V = 1 := by
    calc
      _ = (Vᴴ * Y) * Xᴴ * K := by simp only [V, Matrix.mul_assoc]
      _ = 1 := by rw [hVY, hKright]
  have hzero : (Y - V * X)ᴴ * (Y - V * X) = 0 := by
    calc
      _ = Yᴴ * Y - (Yᴴ * V) * X - Xᴴ * (Vᴴ * Y) +
          Xᴴ * (Vᴴ * V) * X := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      _ = 0 := by
        rw [← hgram, hYV, hVY, hVV, Matrix.mul_one]
        abel
  exact ⟨V, hVV, (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hzero)).symm⟩

/-- Equal column Gram matrices admit an isometric matching whenever
`X X†` is positive definite (equivalently, `X` has full row rank). -/
theorem exists_isometry_of_gram_eq
    (X : Matrix E F ℂ) (Y : Matrix G F ℂ)
    (hgram : Xᴴ * X = Yᴴ * Y) (hX : (X * Xᴴ).PosDef) :
    ∃ V : Matrix G E ℂ, Vᴴ * V = 1 ∧ V * X = Y :=
  exists_isometry_of_gram_eq_of_isUnit X Y hgram hX.isUnit

end ExtendibilityPaper
