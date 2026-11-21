import ExtendibilityPaper.Quantum.RecoveryRelabel
import ExtendibilityPaper.Quantum.LocalExtendibility
import ExtendibilityPaper.Quantum.ProductStateExtendible
import ExtendibilityPaper.Quantum.SupportRecovery
import ExtendibilityPaper.Quantum.MarkovTensor
import QICLean.Analysis.MatrixSqrt

/-!
# Local extendibility and tensor products

Manuscript proposition in the "additional miscellaneous properties of local
extendibility" paragraph (after `thm:circuit-invariance`): for states `ρ` on
`BCDE` and `ρ'` on `B'C'D'E'`, `ρ ⊗ ρ'` is `(BB', CC', DD', EE')`-extendible iff
`ρ` is `(B,C,D,E)`-extendible and `ρ'` is `(B',C',D',E')`-extendible.

* `locallyRecoverable_tensor_iff`: the abstract statement for arbitrary readout
  channels `i, o` and `i', o'` (product readouts `i ⊗ i'`, `o ⊗ o'`), both directions.
  The forward direction builds the factor recovery `tr_{C'} ∘ R ∘ (· ⊗ i'(σ'))`
  (the manuscript's "tensor with the other system, then apply the joint recovery");
  the reverse direction uses `R ⊗ R'` and the support-corner form of the purification
  test.
* `locallyExtendible_stack_iff`: the concrete `BCDE` statement, after regrouping the
  stacked coordinates (`stackEquiv`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open scoped ComplexOrder Matrix Kronecker
open Matrix ExtendibilityPaper.MarkovTensor

namespace ExtendibilityPaper.TensorExtendible

variable {A A' B B' C C' : Type*}
variable [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
variable [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
variable [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']

/-- The product state `σ ⊗ σ'`. -/
def tensorState (σ : QState A) (σ' : QState A') : QState (A × A') where
  val := σ.val ⊗ₖ σ'.val
  positive := σ.positive.kronecker σ'.positive
  trace_one := by rw [Matrix.trace_kronecker, σ.trace_one, σ'.trace_one, one_mul]

/-- The product channel `Φ ⊗ Φ'`. -/
def tensorChannel (Φ : QChannel A B) (Φ' : QChannel A' B') : QChannel (A × A') (B × B') :=
  (Φ'.ancilla B).comp
    ⟨tensorMapIdLM Φ.toLinearMap, tensorMapIdLM_isKrausCPTP Φ.cptp⟩

theorem tensorChannel_kronecker (Φ : QChannel A B) (Φ' : QChannel A' B')
    (X : Operator A) (Y : Operator A') :
    (tensorChannel Φ Φ').toLinearMap (X ⊗ₖ Y) = Φ.toLinearMap X ⊗ₖ Φ'.toLinearMap Y := by
  change idTensorMap Φ'.toLinearMap (tensorMapId Φ.toLinearMap (X ⊗ₖ Y)) = _
  rw [tensorMapId_kronecker, idTensorMap_kronecker]

theorem partialTraceRight_kronecker' (X : Operator A) (Y : Operator A') :
    partialTraceRight (X ⊗ₖ Y) = Y.trace • X := by
  ext i j
  simp [partialTraceRight_apply, kroneckerMap_apply, Matrix.trace, ← Finset.mul_sum, mul_comm]

theorem partialTraceLeft_kronecker' (X : Operator A) (Y : Operator A') :
    partialTraceLeft (X ⊗ₖ Y) = X.trace • Y := by
  ext i j
  simp [partialTraceLeft_apply, kroneckerMap_apply, Matrix.trace, ← Finset.sum_mul]


/-- Append a fixed state: `Z ↦ Z ⊗ τ`. -/
def appendChannel (A : Type*) [Fintype A] [DecidableEq A] (τ : QState B) :
    QChannel A (A × B) :=
  (((QChannel.replace Unit τ).ancilla A)).comp (QChannel.reindex (Equiv.prodPUnit A).symm)

theorem appendChannel_apply (τ : QState B) (Z : Operator A) :
    (appendChannel A τ).toLinearMap Z = Z ⊗ₖ τ.val := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [appendChannel, QChannel.comp, QChannel.ancilla, QChannel.reindex, QChannel.replace,
    equivReindexMap, replaceMap, kroneckerMap_apply, Matrix.coe_reindexLinearEquiv,
    Matrix.reindex_apply, Matrix.trace]


/-- Prepend a fixed state: `Z ↦ τ ⊗ Z`. -/
def prependChannel (A : Type*) [Fintype A] [DecidableEq A] (τ : QState B) :
    QChannel A (B × A) :=
  (QChannel.reindex (Equiv.prodComm A B)).comp (appendChannel A τ)

theorem prependChannel_apply (τ : QState B) (Z : Operator A) :
    (prependChannel A τ).toLinearMap Z = τ.val ⊗ₖ Z := by
  ext ⟨k, i⟩ ⟨l, j⟩
  change (appendChannel A τ).toLinearMap Z (i, k) (j, l) = _
  rw [appendChannel_apply]
  simp [kroneckerMap_apply, mul_comm]

theorem supportProj_tensorState (σ : QState A) (σ' : QState A') :
    (tensorState σ σ').positive.supportProj =
      σ.positive.supportProj ⊗ₖ σ'.positive.supportProj :=
  Matrix.PosSemidef.supportProj_kronecker σ.positive σ'.positive

/-- Recoveries for the factors combine into a recovery for the product. -/
theorem recoveryFor_tensor {σ : QState A} {σ' : QState A'}
    {i : QChannel A B} {i' : QChannel A' B'} {o : QChannel A C} {o' : QChannel A' C'}
    {R : QChannel B C} {R' : QChannel B' C'}
    (h : RecoveryFor σ i o R) (h' : RecoveryFor σ' i' o' R') :
    RecoveryFor (tensorState σ σ') (tensorChannel i i') (tensorChannel o o')
      (tensorChannel R R') := by
  unfold RecoveryFor at h h' ⊢
  rw [purification_test_iff_support] at h h' ⊢
  intro X hX
  set P := σ.positive.supportProj
  set P' := σ'.positive.supportProj
  have hPP : P * P = P := σ.positive.supportProj_idem
  have hPP' : P' * P' = P' := σ'.positive.supportProj_idem
  rw [supportProj_tensorState] at hX
  let conj : Operator (A × A') →ₗ[ℂ] Operator (A × A') :=
    (LinearMap.mulLeft ℂ (P ⊗ₖ P')).comp (LinearMap.mulRight ℂ (P ⊗ₖ P'))
  have hconj : ∀ Z, conj Z = (P ⊗ₖ P') * Z * (P ⊗ₖ P') := fun Z => by
    simp [conj, Matrix.mul_assoc]
  have key : ((tensorChannel R R').comp (tensorChannel i i')).toLinearMap ∘ₗ conj =
      (tensorChannel o o').toLinearMap ∘ₗ conj := by
    apply linearMap_eq_of_kronecker
    intro U V
    simp only [LinearMap.comp_apply, hconj, ← Matrix.mul_kronecker_mul]
    have e1 := h (P * U * P) (by
      calc P * (P * U * P) * P = (P * P) * U * (P * P) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPP])
    have e2 := h' (P' * V * P') (by
      calc P' * (P' * V * P') * P' = (P' * P') * V * (P' * P') := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPP'])
    change (tensorChannel R R').toLinearMap ((tensorChannel i i').toLinearMap _) = _
    rw [tensorChannel_kronecker, tensorChannel_kronecker, tensorChannel_kronecker]
    change (R.comp i).toLinearMap (P * U * P) ⊗ₖ (R'.comp i').toLinearMap (P' * V * P') =
      o.toLinearMap (P * U * P) ⊗ₖ o'.toLinearMap (P' * V * P')
    rw [e1, e2]
  have := LinearMap.congr_fun key X
  simp only [LinearMap.comp_apply, hconj] at this
  rw [hX] at this
  exact this


/-- The recovery channel for the first factor: prepare the second factor's
input, apply the joint recovery, and discard the second output. -/
def leftFactorRecovery (R : QChannel (B × B') (C × C')) (τ : QState B') : QChannel B C :=
  (QChannel.traceRight C C').comp (R.comp (appendChannel B τ))

/-- The recovery channel for the second factor. -/
def rightFactorRecovery (R : QChannel (B × B') (C × C')) (τ : QState B) : QChannel B' C' :=
  (QChannel.traceLeft C C').comp (R.comp (prependChannel B' τ))

theorem trace_mapState_val (Φ : QChannel A B) (σ : QState A) :
    (Φ.toLinearMap σ.val).trace = 1 := by
  rw [Φ.cptp.trace_map, σ.trace_one]

theorem recoveryFor_left {σ : QState A} {σ' : QState A'}
    {i : QChannel A B} {i' : QChannel A' B'} {o : QChannel A C} {o' : QChannel A' C'}
    {R : QChannel (B × B') (C × C')}
    (h : RecoveryFor (tensorState σ σ') (tensorChannel i i') (tensorChannel o o') R) :
    RecoveryFor σ i o (leftFactorRecovery R (i'.mapState σ')) := by
  unfold RecoveryFor at h ⊢
  rw [purification_test_iff_support] at h ⊢
  intro X hX
  set P := σ.positive.supportProj
  set P' := σ'.positive.supportProj
  have hPσ' : P' * σ'.val * P' = σ'.val := by
    rw [σ'.positive.supportProj_mul_self, σ'.positive.mul_supportProj_self]
  have hsupp : (tensorState σ σ').positive.supportProj * (X ⊗ₖ σ'.val) *
      (tensorState σ σ').positive.supportProj = X ⊗ₖ σ'.val := by
    rw [supportProj_tensorState, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hX, hPσ']
  have h1 := h _ hsupp
  change R.toLinearMap ((tensorChannel i i').toLinearMap (X ⊗ₖ σ'.val)) =
    (tensorChannel o o').toLinearMap (X ⊗ₖ σ'.val) at h1
  rw [tensorChannel_kronecker, tensorChannel_kronecker] at h1
  change partialTraceRight (R.toLinearMap ((appendChannel B (i'.mapState σ')).toLinearMap
    (i.toLinearMap X))) = o.toLinearMap X
  rw [appendChannel_apply]
  change partialTraceRight (R.toLinearMap (i.toLinearMap X ⊗ₖ i'.toLinearMap σ'.val)) = _
  have h2 := congrArg partialTraceRight h1
  rw [partialTraceRight_kronecker'] at h2
  rw [h2, trace_mapState_val, one_smul]

theorem recoveryFor_right {σ : QState A} {σ' : QState A'}
    {i : QChannel A B} {i' : QChannel A' B'} {o : QChannel A C} {o' : QChannel A' C'}
    {R : QChannel (B × B') (C × C')}
    (h : RecoveryFor (tensorState σ σ') (tensorChannel i i') (tensorChannel o o') R) :
    RecoveryFor σ' i' o' (rightFactorRecovery R (i.mapState σ)) := by
  unfold RecoveryFor at h ⊢
  rw [purification_test_iff_support] at h ⊢
  intro X hX
  set P := σ.positive.supportProj
  set P' := σ'.positive.supportProj
  have hPσ : P * σ.val * P = σ.val := by
    rw [σ.positive.supportProj_mul_self, σ.positive.mul_supportProj_self]
  have hsupp : (tensorState σ σ').positive.supportProj * (σ.val ⊗ₖ X) *
      (tensorState σ σ').positive.supportProj = σ.val ⊗ₖ X := by
    rw [supportProj_tensorState, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hX, hPσ]
  have h1 := h _ hsupp
  change R.toLinearMap ((tensorChannel i i').toLinearMap (σ.val ⊗ₖ X)) =
    (tensorChannel o o').toLinearMap (σ.val ⊗ₖ X) at h1
  rw [tensorChannel_kronecker, tensorChannel_kronecker] at h1
  change partialTraceLeft (R.toLinearMap ((prependChannel B' (i.mapState σ)).toLinearMap
    (i'.toLinearMap X))) = o'.toLinearMap X
  rw [prependChannel_apply]
  change partialTraceLeft (R.toLinearMap (i.toLinearMap σ.val ⊗ₖ i'.toLinearMap X)) = _
  have h2 := congrArg partialTraceLeft h1
  rw [partialTraceLeft_kronecker'] at h2
  rw [h2, trace_mapState_val, one_smul]

/-- **Tensor products and local recoverability.**  A product state is locally
recoverable (for product readouts) if and only if both factors are. -/
theorem locallyRecoverable_tensor_iff {σ : QState A} {σ' : QState A'}
    {i : QChannel A B} {i' : QChannel A' B'} {o : QChannel A C} {o' : QChannel A' C'} :
    LocallyRecoverable (tensorState σ σ') (tensorChannel i i') (tensorChannel o o') ↔
      LocallyRecoverable σ i o ∧ LocallyRecoverable σ' i' o' := by
  constructor
  · rintro ⟨R, hR⟩
    exact ⟨⟨_, recoveryFor_left hR⟩, ⟨_, recoveryFor_right hR⟩⟩
  · rintro ⟨⟨R, hR⟩, ⟨R', hR'⟩⟩
    exact ⟨_, recoveryFor_tensor hR hR'⟩


section Concrete

variable {D D' E E' : Type*}
variable [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

theorem readBE_apply (X : Operator (B × (C × (D × E)))) (b b' : B) (e e' : E) :
    (readBE (B := B) (C := C) (D := D) (E := E)).toLinearMap X (b, e) (b', e') =
      ∑ c, ∑ d, X (b, c, d, e) (b', c, d, e') := by
  simp [readBE, QChannel.comp, QChannel.ancilla, QChannel.traceLeft, QChannel.traceRight,
    QChannel.reindex, equivReindexMap, partialTraceRightLM, partialTraceRight,
    Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]
  exact Finset.sum_comm

theorem readBC_apply (X : Operator (B × (C × (D × E)))) (b b' : B) (c c' : C) :
    (readBC (B := B) (C := C) (D := D) (E := E)).toLinearMap X (b, c) (b', c') =
      ∑ d, ∑ e, X (b, c, d, e) (b', c', d, e) := by
  simp [readBC, QChannel.comp, QChannel.traceRight,
    QChannel.reindex, equivReindexMap, partialTraceRightLM, partialTraceRight,
    Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Fintype.sum_prod_type]

/-- Regroup two stacked `B(CD E)` configurations into a single one. -/
def stackEquiv : (B × (C × (D × E))) × (B' × (C' × (D' × E'))) ≃
    (B × B') × ((C × C') × ((D × D') × (E × E'))) where
  toFun x := ((x.1.1, x.2.1), ((x.1.2.1, x.2.2.1), ((x.1.2.2.1, x.2.2.2.1),
    (x.1.2.2.2, x.2.2.2.2))))
  invFun x := ((x.1.1, x.2.1.1, x.2.2.1.1, x.2.2.2.1),
    (x.1.2, x.2.1.2, x.2.2.1.2, x.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def stackEquivBE : (B × E) × (B' × E') ≃ (B × B') × (E × E') where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def stackEquivBC : (B × C) × (B' × C') ≃ (B × B') × (C × C') where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem hre {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A ≃ B) (X : Operator A) (i j : B) :
    (QChannel.reindex e).toLinearMap X i j = X (e.symm i) (e.symm j) := rfl

theorem readBE_stack_natural (X : Operator ((B × (C × (D × E))) × (B' × (C' × (D' × E'))))) :
    (readBE (B := B × B') (C := C × C') (D := D × D') (E := E × E')).toLinearMap
        ((QChannel.reindex stackEquiv).toLinearMap X) =
      (QChannel.reindex stackEquivBE).toLinearMap
        ((tensorChannel (readBE (B := B) (C := C) (D := D) (E := E))
          (readBE (B := B') (C := C') (D := D') (E := E'))).toLinearMap X) := by
  have key : (readBE (B := B × B') (C := C × C') (D := D × D') (E := E × E')).toLinearMap ∘ₗ
        (QChannel.reindex stackEquiv).toLinearMap =
      (QChannel.reindex stackEquivBE).toLinearMap ∘ₗ
        (tensorChannel (readBE (B := B) (C := C) (D := D) (E := E))
          (readBE (B := B') (C := C') (D := D') (E := E'))).toLinearMap := by
    apply linearMap_eq_of_kronecker
    intro Y Z
    ext ⟨⟨b, b'⟩, ⟨e, e'⟩⟩ ⟨⟨a, a'⟩, ⟨f, f'⟩⟩
    simp only [LinearMap.comp_apply, tensorChannel_kronecker, readBE_apply, hre, kroneckerMap_apply,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    show _ = (readBE (B := B) (C := C) (D := D) (E := E)).toLinearMap Y (b, e) (a, f) *
      (readBE (B := B') (C := C') (D := D') (E := E')).toLinearMap Z (b', e') (a', f')
    rw [readBE_apply, readBE_apply]
    simp only [Finset.sum_mul_sum]
    rfl
  exact LinearMap.congr_fun key X

theorem readBC_stack_natural (X : Operator ((B × (C × (D × E))) × (B' × (C' × (D' × E'))))) :
    (readBC (B := B × B') (C := C × C') (D := D × D') (E := E × E')).toLinearMap
        ((QChannel.reindex stackEquiv).toLinearMap X) =
      (QChannel.reindex stackEquivBC).toLinearMap
        ((tensorChannel (readBC (B := B) (C := C) (D := D) (E := E))
          (readBC (B := B') (C := C') (D := D') (E := E'))).toLinearMap X) := by
  have key : (readBC (B := B × B') (C := C × C') (D := D × D') (E := E × E')).toLinearMap ∘ₗ
        (QChannel.reindex stackEquiv).toLinearMap =
      (QChannel.reindex stackEquivBC).toLinearMap ∘ₗ
        (tensorChannel (readBC (B := B) (C := C) (D := D) (E := E))
          (readBC (B := B') (C := C') (D := D') (E := E'))).toLinearMap := by
    apply linearMap_eq_of_kronecker
    intro Y Z
    ext ⟨⟨b, b'⟩, ⟨c, c'⟩⟩ ⟨⟨a, a'⟩, ⟨f, f'⟩⟩
    simp only [LinearMap.comp_apply, tensorChannel_kronecker, readBC_apply, hre, kroneckerMap_apply,
      Fintype.sum_prod_type]
    show _ = (readBC (B := B) (C := C) (D := D) (E := E)).toLinearMap Y (b, c) (a, f) *
      (readBC (B := B') (C := C') (D := D') (E := E')).toLinearMap Z (b', c') (a', f')
    rw [readBC_apply, readBC_apply]
    simp only [Finset.sum_mul_sum]
    rfl
  exact LinearMap.congr_fun key X

theorem reindex_reindex_symm {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (e : A ≃ B) (X : Operator B) :
    (QChannel.reindex e).toLinearMap ((QChannel.reindex e.symm).toLinearMap X) = X := by
  ext i j
  simp [hre]

theorem reindex_symm_reindex {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (e : A ≃ B) (X : Operator A) :
    (QChannel.reindex e.symm).toLinearMap ((QChannel.reindex e).toLinearMap X) = X := by
  ext i j
  simp [hre]

/-- The tensor product of two `BCDE` states, reordered into the combined
coordinates `(BB', CC', DD', EE')`. -/
def stackState (ρ : QState (B × (C × (D × E))))
    (ρ' : QState (B' × (C' × (D' × E')))) :
    QState ((B × B') × ((C × C') × ((D × D') × (E × E')))) :=
  (QChannel.reindex stackEquiv).mapState (tensorState ρ ρ')

/-- **Tensor products and local extendibility** (manuscript, proposition on
stacking sheets of material). The stacked state `ρ ⊗ ρ'` is
`(BB', CC', DD', EE')`-extendible iff `ρ` is `(B,C,D,E)`-extendible and `ρ'` is
`(B',C',D',E')`-extendible. -/
theorem locallyExtendible_stack_iff (ρ : QState (B × (C × (D × E))))
    (ρ' : QState (B' × (C' × (D' × E')))) :
    LocallyExtendible (stackState ρ ρ') ↔ LocallyExtendible ρ ∧ LocallyExtendible ρ' := by
  unfold LocallyExtendible
  rw [← locallyRecoverable_tensor_iff]
  constructor
  · intro h
    have h' := h.relabel_of_naturality stackEquiv.symm stackEquivBE.symm stackEquivBC.symm
      (tensorChannel (readBE (B := B) (C := C) (D := D) (E := E))
          (readBE (B := B') (C := C') (D := D') (E := E')))
      (tensorChannel (readBC (B := B) (C := C) (D := D) (E := E))
          (readBC (B := B') (C := C') (D := D') (E := E')))
      (fun X => by
        have := congrArg (QChannel.reindex stackEquivBE.symm).toLinearMap
          (readBE_stack_natural ((QChannel.reindex stackEquiv.symm).toLinearMap X))
        rw [reindex_reindex_symm, reindex_symm_reindex] at this
        exact this.symm)
      (fun X => by
        have := congrArg (QChannel.reindex stackEquivBC.symm).toLinearMap
          (readBC_stack_natural ((QChannel.reindex stackEquiv.symm).toLinearMap X))
        rw [reindex_reindex_symm, reindex_symm_reindex] at this
        exact this.symm)
    rwa [stackState, QChannel.reindex_symm_mapState] at h'
  · intro h
    exact h.relabel_of_naturality stackEquiv stackEquivBE stackEquivBC _ _
      readBE_stack_natural readBC_stack_natural

end Concrete

end ExtendibilityPaper.TensorExtendible

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TensorExtendible.locallyRecoverable_tensor_iff,
      ``ExtendibilityPaper.TensorExtendible.locallyExtendible_stack_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
