import ExtendibilityPaper.Quantum.Basic
import Mathlib.Data.Matrix.Basis

/-! Tensor identities used in Markov gluing. All identities hold for arbitrary
linear maps; complete positivity enters only when constructing the glued state. -/

noncomputable section

open scoped Matrix Kronecker

namespace ExtendibilityPaper.MarkovTensor

variable {A B C D E : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem single_prod (a a' : A) (b b' : B) (z : ℂ) :
    Matrix.single (a, b) (a', b') z =
      Matrix.single a a' z ⊗ₖ Matrix.single b b' (1 : ℂ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.single_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- It suffices to check a linear identity on product matrices. -/
theorem linearMap_eq_of_kronecker
    (F G : Operator (A × B) →ₗ[ℂ] Operator E)
    (h : ∀ X Y, F (X ⊗ₖ Y) = G (X ⊗ₖ Y)) : F = G := by
  apply LinearMap.ext
  intro X
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => simp [hX, hY]
  | h_std_basis i j z =>
      rcases i with ⟨a, b⟩
      rcases j with ⟨a', b'⟩
      rw [single_prod]
      exact h _ _

/-- Operations on disjoint tensor factors commute. -/
theorem interchange
    (F : Operator A →ₗ[ℂ] Operator B)
    (G : Operator C →ₗ[ℂ] Operator D) (X : Operator (A × C)) :
    Matrix.idTensorMapLM G (Matrix.tensorMapIdLM F X) =
      Matrix.tensorMapIdLM F (Matrix.idTensorMapLM G X) := by
  have h : (Matrix.idTensorMapLM G).comp (Matrix.tensorMapIdLM F) =
      (Matrix.tensorMapIdLM F).comp (Matrix.idTensorMapLM G) := by
    apply linearMap_eq_of_kronecker
    intro X Y
    simp only [LinearMap.comp_apply, Matrix.tensorMapIdLM_apply,
      Matrix.idTensorMapLM_apply, Matrix.tensorMapId_kronecker,
      Matrix.idTensorMap_kronecker]
  exact LinearMap.congr_fun h X

/-- The left partial trace, packaged as a linear map. -/
def discardLeft : Operator (A × B) →ₗ[ℂ] Operator B where
  toFun := Matrix.partialTraceLeft
  map_add' X Y := by
    ext i j
    simp [Matrix.partialTraceLeft_apply, Finset.sum_add_distrib]
  map_smul' z X := by
    ext i j
    simp [Matrix.partialTraceLeft_apply, Finset.mul_sum]

@[simp] theorem discardLeft_apply (X : Operator (A × B)) :
    discardLeft X = Matrix.partialTraceLeft X := rfl

/-- Left amplification of a quantum channel, with a right spectator. -/
def amplifyLeft (F : QChannel A B) : QChannel (A × C) (B × C) where
  toLinearMap := Matrix.tensorMapIdLM F.toLinearMap
  cptp := Matrix.tensorMapIdLM_isKrausCPTP F.cptp

theorem discardLeft_isKrausCPTP :
    IsKrausCPTP (discardLeft (A := A) (B := B)) := by
  have h : (discardLeft (A := A) (B := B)) =
      Matrix.partialTraceRightLM.comp
        (Matrix.equivReindexMap (Equiv.prodComm A B)) := by
    ext X i j
    simp [discardLeft, Matrix.partialTraceLeft_apply,
      Matrix.partialTraceRightLM, Matrix.partialTraceRight_apply,
      Matrix.equivReindexMap,
      Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [h]
  exact isKrausCPTP_comp (Matrix.equivReindexMap_isKrausCPTP _)
    Matrix.partialTraceRightLM_isKrausCPTP

/-- Change only the finite basis labels of a density matrix. -/
def relabel (e : A ≃ B) (ρ : QState A) : QState B :=
  (QChannel.mk (Matrix.equivReindexMap e)
    (Matrix.equivReindexMap_isKrausCPTP e)).mapState ρ

@[simp] theorem relabel_val (e : A ≃ B) (ρ : QState A) :
    (relabel e ρ).val = ρ.val.submatrix e.symm e.symm := rfl

/-- Parenthesize the first two tensor factors together. -/
def groupLeft (ρ : QState (A × B × C)) : QState ((A × B) × C) :=
  relabel (Equiv.prodAssoc A B C).symm ρ

@[simp] theorem groupLeft_val (ρ : QState (A × B × C)) :
    (groupLeft ρ).val =
      ρ.val.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) := rfl

/-- Discard the first factor using a genuine CPTP map. -/
def discardLeftChannel : QChannel (A × B) B where
  toLinearMap := discardLeft
  cptp := discardLeft_isKrausCPTP

/-- Discard the last factor using a genuine CPTP map. -/
def discardRightChannel : QChannel (A × B) A where
  toLinearMap := Matrix.partialTraceRightLM
  cptp := Matrix.partialTraceRightLM_isKrausCPTP

/-- The full joint first-two-factor marginal. -/
def marginalAB (ρ : QState (A × B × C)) : QState (A × B) :=
  (discardRightChannel.ancilla A).mapState ρ

/-- The full joint last-two-factor marginal. -/
def marginalBC (ρ : QState (A × B × C)) : QState (B × C) :=
  discardLeftChannel.mapState ρ

theorem marginalAB_val (ρ : QState (A × B × C)) :
    (marginalAB ρ).val = Matrix.partialTraceRight (groupLeft ρ).val := rfl

theorem marginalBC_val (ρ : QState (A × B × C)) :
    (marginalBC ρ).val = Matrix.partialTraceLeft ρ.val := rfl

theorem discardLeft_groupLeft (ρ : QState (A × B × C)) :
    Matrix.tensorMapIdLM discardLeft (groupLeft ρ).val = (marginalBC ρ).val := rfl

theorem discardRight_rightPair (ρ : QState (A × B × C)) :
    Matrix.idTensorMapLM Matrix.partialTraceRightLM ρ.val = (marginalAB ρ).val := rfl

end ExtendibilityPaper.MarkovTensor
