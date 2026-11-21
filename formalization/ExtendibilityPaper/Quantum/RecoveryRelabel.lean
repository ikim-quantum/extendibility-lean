import ExtendibilityPaper.Quantum.LocalRecovery
import ExtendibilityPaper.Quantum.Ancilla
import ExtendibilityPaper.Quantum.FiniteSystemGates

/-!
# Recovery under changes of tensor coordinates

Relabel the host, input and output bases independently. The recovery channel
is conjugated by the input and output relabelings and still passes the actual
canonical purification test. The proof uses the arbitrary-extension theorem
on the pulled-back new purification, so it also covers singular reference
states and every finite spectator system.
-/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace ExtendibilityPaper

variable {A B C D A' B' C' : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
variable [Fintype C'] [DecidableEq C']

namespace QChannel

@[ext] theorem ext {Φ Ψ : QChannel A B} (h : Φ.toLinearMap = Ψ.toLinearMap) : Φ = Ψ := by
  cases Φ
  cases Ψ
  cases h
  rfl

/-- Change both the input and output bases of a channel. -/
def relabel (eA : A ≃ A') (eB : B ≃ B') (Φ : QChannel A B) : QChannel A' B' :=
  (reindex eB).comp (Φ.comp (reindex eA.symm))

@[simp] theorem relabel_apply (eA : A ≃ A') (eB : B ≃ B') (Φ : QChannel A B)
    (X : Operator A') :
    (relabel eA eB Φ).toLinearMap X =
      (reindex eB).toLinearMap (Φ.toLinearMap ((reindex eA.symm).toLinearMap X)) := rfl

@[simp] theorem reindex_ancilla_inverse_mapState (e : A ≃ B) (ρ : QState (D × B)) :
    ((reindex e).ancilla D).mapState (((reindex e.symm).ancilla D).mapState ρ) = ρ := by
  apply QState.ext
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [mapState, ancilla, idTensorMapLM_apply, idTensorMap_apply,
    reindex, equivReindexMap, Matrix.coe_reindexLinearEquiv,
    Matrix.reindex_apply, bipartiteBlock_apply]

@[simp] theorem reindex_ancilla_symm_mapState (e : A ≃ B) (ρ : QState (D × A)) :
    ((reindex e.symm).ancilla D).mapState (((reindex e).ancilla D).mapState ρ) = ρ :=
  reindex_ancilla_inverse_mapState e.symm ρ

@[simp] theorem reindex_symm_mapState (e : A ≃ B) (ρ : QState A) :
    (reindex e.symm).mapState ((reindex e).mapState ρ) = ρ := by
  apply QState.ext
  exact FiniteSystem.reindex_inverse_apply e.symm ρ.val

@[simp] theorem relabel_symm (eA : A ≃ A') (eB : B ≃ B') (Φ : QChannel A B) :
    relabel eA.symm eB.symm (relabel eA eB Φ) = Φ := by
  apply QChannel.ext
  apply LinearMap.ext
  intro X
  change (reindex eB.symm).toLinearMap
    ((reindex eB).toLinearMap (Φ.toLinearMap
      ((reindex eA.symm).toLinearMap ((reindex eA).toLinearMap X)))) = _
  have hA := FiniteSystem.reindex_inverse_apply eA.symm X
  simp only [Equiv.symm_symm] at hA
  rw [hA]
  simpa only [Equiv.symm_symm] using
    FiniteSystem.reindex_inverse_apply eB.symm (Φ.toLinearMap X)

/-- A commuting readout square identifies the caller's channel with the
conjugated channel, even when the definitions are different. -/
theorem eq_relabel_of_naturality (eA : A ≃ A') (eB : B ≃ B')
    (Φ : QChannel A B) (Φ' : QChannel A' B')
    (h : ∀ X, Φ'.toLinearMap ((reindex eA).toLinearMap X) =
      (reindex eB).toLinearMap (Φ.toLinearMap X)) :
    Φ' = relabel eA eB Φ := by
  apply QChannel.ext
  apply LinearMap.ext
  intro X
  have hh := h ((reindex eA.symm).toLinearMap X)
  simpa only [FiniteSystem.reindex_inverse_apply, relabel_apply] using hh

end QChannel

/-- State-level presentation of the same actual canonical purification test. -/
theorem recoveryFor_iff_on_purification (σ : QState A) (input : QChannel A B)
    (output : QChannel A C) (R : QChannel B C) :
    RecoveryFor σ input output R ↔
      (R.ancilla A).mapState ((input.ancilla A).mapState σ.purification) =
        (output.ancilla A).mapState σ.purification := by
  rw [← QChannel.mapState_ancilla_comp]
  constructor
  · intro h
    apply QState.ext
    exact h
  · intro h
    exact congrArg QState.val h

/-- Independent host, input and output relabelings preserve local recovery. -/
theorem RecoveryFor.relabel {σ : QState A} {input : QChannel A B}
    {output : QChannel A C} {R : QChannel B C} (h : RecoveryFor σ input output R)
    (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C') :
    RecoveryFor ((QChannel.reindex eA).mapState σ)
      (QChannel.relabel eA eB input) (QChannel.relabel eA eC output)
      (QChannel.relabel eB eC R) := by
  let σ' := (QChannel.reindex eA).mapState σ
  let ρ := ((QChannel.reindex eA.symm).ancilla A').mapState σ'.purification
  have hm : partialTraceLeft ρ.val = σ.val := by
    change partialTraceLeft (((QChannel.reindex eA.symm).ancilla A').toLinearMap
      (canonicalPurification σ')) = σ.val
    rw [FiniteSystem.ancilla_traceLeft, canonicalPurification_marginal]
    exact FiniteSystem.reindex_inverse_apply eA.symm σ.val
  have hh := congrArg (((QChannel.reindex eC).ancilla A').mapState) (h.on_state ρ hm)
  apply (recoveryFor_iff_on_purification _ _ _ _).mpr
  simpa only [QChannel.relabel, QChannel.mapState_ancilla_comp,
    QChannel.reindex_ancilla_inverse_mapState, QChannel.reindex_ancilla_symm_mapState,
    Equiv.symm_symm] using hh

theorem LocallyRecoverable.relabel {σ : QState A} {input : QChannel A B}
    {output : QChannel A C} (h : LocallyRecoverable σ input output)
    (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C') :
    LocallyRecoverable ((QChannel.reindex eA).mapState σ)
      (QChannel.relabel eA eB input) (QChannel.relabel eA eC output) := by
  obtain ⟨R, hR⟩ := h
  exact ⟨QChannel.relabel eB eC R, hR.relabel eA eB eC⟩

theorem recoveryFor_relabel_iff (σ : QState A) (input : QChannel A B)
    (output : QChannel A C) (R : QChannel B C)
    (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C') :
    RecoveryFor ((QChannel.reindex eA).mapState σ)
      (QChannel.relabel eA eB input) (QChannel.relabel eA eC output)
      (QChannel.relabel eB eC R) ↔ RecoveryFor σ input output R := by
  constructor
  · intro h
    simpa only [QChannel.reindex_symm_mapState, QChannel.relabel_symm] using
      h.relabel eA.symm eB.symm eC.symm
  · exact fun h => h.relabel eA eB eC

theorem locallyRecoverable_relabel_iff (σ : QState A) (input : QChannel A B)
    (output : QChannel A C) (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C') :
    LocallyRecoverable ((QChannel.reindex eA).mapState σ)
      (QChannel.relabel eA eB input) (QChannel.relabel eA eC output) ↔
      LocallyRecoverable σ input output := by
  constructor
  · intro h
    simpa only [QChannel.reindex_symm_mapState, QChannel.relabel_symm] using
      h.relabel eA.symm eB.symm eC.symm
  · exact fun h => h.relabel eA eB eC

/-- The same transported recovery works for every positive correlated
extension, with no restriction on the finite spectator type. -/
theorem RecoveryFor.relabel_on_extension {σ : QState A} {input : QChannel A B}
    {output : QChannel A C} {R : QChannel B C} (h : RecoveryFor σ input output R)
    (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C')
    (ρ : Operator (D × A')) (hρ : ρ.PosSemidef)
    (hmargin : partialTraceLeft ρ = ((QChannel.reindex eA).mapState σ).val) :
    idTensorMap (QChannel.relabel eB eC R).toLinearMap
        (idTensorMap (QChannel.relabel eA eB input).toLinearMap ρ) =
      idTensorMap (QChannel.relabel eA eC output).toLinearMap ρ :=
  (h.relabel eA eB eC).on_extension ρ hρ hmargin

/-- Naturality is enough: the new readouts need only agree extensionally with
the transported old readouts. The recovery channel is explicit. -/
theorem RecoveryFor.relabel_of_naturality {σ : QState A} {input : QChannel A B}
    {output : QChannel A C} {R : QChannel B C} (h : RecoveryFor σ input output R)
    (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C')
    (input' : QChannel A' B') (output' : QChannel A' C')
    (hin : ∀ X, input'.toLinearMap ((QChannel.reindex eA).toLinearMap X) =
      (QChannel.reindex eB).toLinearMap (input.toLinearMap X))
    (hout : ∀ X, output'.toLinearMap ((QChannel.reindex eA).toLinearMap X) =
      (QChannel.reindex eC).toLinearMap (output.toLinearMap X)) :
    RecoveryFor ((QChannel.reindex eA).mapState σ) input' output'
      (QChannel.relabel eB eC R) := by
  rw [QChannel.eq_relabel_of_naturality eA eB input input' hin,
    QChannel.eq_relabel_of_naturality eA eC output output' hout]
  exact h.relabel eA eB eC

theorem LocallyRecoverable.relabel_of_naturality {σ : QState A} {input : QChannel A B}
    {output : QChannel A C} (h : LocallyRecoverable σ input output)
    (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C')
    (input' : QChannel A' B') (output' : QChannel A' C')
    (hin : ∀ X, input'.toLinearMap ((QChannel.reindex eA).toLinearMap X) =
      (QChannel.reindex eB).toLinearMap (input.toLinearMap X))
    (hout : ∀ X, output'.toLinearMap ((QChannel.reindex eA).toLinearMap X) =
      (QChannel.reindex eC).toLinearMap (output.toLinearMap X)) :
    LocallyRecoverable ((QChannel.reindex eA).mapState σ) input' output' := by
  obtain ⟨R, hR⟩ := h
  exact ⟨QChannel.relabel eB eC R, hR.relabel_of_naturality eA eB eC input' output' hin hout⟩

end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.RecoveryFor.relabel,
      ``ExtendibilityPaper.LocallyRecoverable.relabel,
      ``ExtendibilityPaper.recoveryFor_relabel_iff,
      ``ExtendibilityPaper.locallyRecoverable_relabel_iff,
      ``ExtendibilityPaper.RecoveryFor.relabel_on_extension,
      ``ExtendibilityPaper.RecoveryFor.relabel_of_naturality,
      ``ExtendibilityPaper.LocallyRecoverable.relabel_of_naturality] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
