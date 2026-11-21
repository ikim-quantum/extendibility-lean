import ExtendibilityPaper.Quantum.MarkovRecoveryTypes
import QICLean.Entropy.MutualInformationDataProcessing

/-!
# Exact local recovery implies the quantum Markov condition

A channel which reconstructs a tripartite density matrix from its left
marginal forces equality in strong subadditivity.  Mutual-information data
processing gives one inequality and strong subadditivity gives the reverse.
The channel need not be the Petz channel, and no state is assumed invertible.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace ExtendibilityPaper

/-- Exact recovery of `ABC` from `AB` by a channel on `B` forces SSA equality. -/
theorem isSSAEquality_of_right_recovery {dA dB dC : ℕ}
    (ρ : Operator (Fin dA × Fin dB × Fin dC))
    (hρ : ρ.PosSemidef ∧ ρ.trace = 1)
    (R : Operator (Fin dB) →ₗ[ℂ] Operator (Fin dB × Fin dC))
    (hR : IsKrausCPTP R)
    (hrec : idTensorMapLM R (traceC_ABC ρ) = ρ) :
    IsSSAEquality ρ hρ.1.isHermitian := by
  let e : (Fin dB × Fin dC) ≃ Fin (dB * dC) := finProdFinEquiv
  let E := (Equiv.refl (Fin dA)).prodCongr e.symm
  let ρflat := ρ.submatrix E E
  let Rflat := (equivReindexMap e).comp R
  have hRflat : IsKrausCPTP Rflat :=
    isKrausCPTP_comp hR (equivReindexMap_isKrausCPTP e)
  have hAB : (traceC_ABC ρ).PosSemidef := SSAPosDef.traceC_ABC_posSemidef hρ.1
  have hABtr : (traceC_ABC ρ).trace = 1 := by
    rw [← trace_eq_trace_traceC_ABC]
    exact hρ.2
  have hrecflat : idTensorMap Rflat (traceC_ABC ρ) = ρflat := by
    ext ⟨a, bc⟩ ⟨a', bc'⟩
    exact congrArg (fun M => M (a, e.symm bc) (a', e.symm bc')) hrec
  have hdpi := hRflat.mutualInformation_idTensorMap_le (traceC_ABC ρ) hAB hABtr
  have hflat : ρflat.IsHermitian := hρ.1.isHermitian.submatrix E
  have hdpi' : Entropy.mutualInformation ρflat hflat ≤
      Entropy.mutualInformation (traceC_ABC ρ) hAB.isHermitian := by
    simpa only [hrecflat] using hdpi
  have hleft : traceLeft ρflat = (traceA_ABC ρ).submatrix e.symm e.symm := rfl
  have hright : traceRight ρflat = traceRight (traceC_ABC ρ) := by
    ext a a'
    change (∑ bc : Fin (dB * dC), ρ (a, e.symm bc) (a', e.symm bc)) =
      ∑ b : Fin dB, ∑ c : Fin dC, ρ (a, b, c) (a', b, c)
    calc
      _ = ∑ bc : Fin dB × Fin dC, ρ (a, bc) (a', bc) :=
        e.symm.sum_comp (fun bc => ρ (a, bc) (a', bc))
      _ = _ := Fintype.sum_prod_type (fun bc => ρ (a, bc) (a', bc))
  have hfullS : vonNeumannEntropy ρflat hflat = vonNeumannEntropy ρ hρ.1.isHermitian :=
    vonNeumannEntropy_submatrix_equiv E ρ hρ.1.isHermitian
  have hrightS : vonNeumannEntropy (traceRight ρflat) (traceRight_isHermitian hflat) =
      vonNeumannEntropy (traceRight (traceC_ABC ρ))
        (traceRight_isHermitian hAB.isHermitian) :=
    vonNeumannEntropy_congr hright _ _
  have hleftS : vonNeumannEntropy (traceLeft ρflat) (traceLeft_isHermitian hflat) =
      vonNeumannEntropy (traceA_ABC ρ) (traceA_ABC_isHermitian hρ.1.isHermitian) := by
    calc
      _ = vonNeumannEntropy ((traceA_ABC ρ).submatrix e.symm e.symm)
          ((traceA_ABC_isHermitian hρ.1.isHermitian).submatrix e.symm) :=
        vonNeumannEntropy_congr hleft _ _
      _ = _ := vonNeumannEntropy_submatrix_equiv e.symm _ _
  have hmiddle : traceLeft (traceC_ABC ρ) = traceAC_ABC ρ := rfl
  have hmiddleS : vonNeumannEntropy (traceLeft (traceC_ABC ρ))
        (traceLeft_isHermitian hAB.isHermitian) =
      vonNeumannEntropy (traceAC_ABC ρ) (traceAC_ABC_isHermitian hρ.1.isHermitian) :=
    vonNeumannEntropy_congr hmiddle _ _
  unfold Entropy.mutualInformation mutualInformation at hdpi'
  rw [hrightS, hleftS, hfullS, hmiddleS] at hdpi'
  have hssa := Entropy.strongSubadditivity ρ hρ
  dsimp only [Entropy.vonNeumannEntropy] at hssa
  unfold IsSSAEquality
  linarith

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- Express a recovery channel in independent finite bases for its input and
its two output factors. -/
def encodeRightRecovery (R : Operator B →ₗ[ℂ] Operator (B × C)) :
    Operator (Fin (Fintype.card B)) →ₗ[ℂ]
      Operator (Fin (Fintype.card B) × Fin (Fintype.card C)) :=
  equivReindexMap ((Fintype.equivFin B).prodCongr (Fintype.equivFin C)) ∘ₗ
    R ∘ₗ equivReindexMap (Fintype.equivFin B).symm

theorem encodeRightRecovery_isKrausCPTP
    (R : Operator B →ₗ[ℂ] Operator (B × C)) (hR : IsKrausCPTP R) :
    IsKrausCPTP (encodeRightRecovery R) :=
  isKrausCPTP_comp
    (isKrausCPTP_comp (equivReindexMap_isKrausCPTP _) hR)
    (equivReindexMap_isKrausCPTP _)

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- Transport an exact local recovery equation into finite bases. -/
theorem encodeRightRecovery_recovers
    (ρ : Operator (A × B × C))
    (R : Operator B →ₗ[ℂ] Operator (B × C))
    (hrec : idTensorMapLM R
      (partialTraceRight (ρ.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C))) = ρ) :
    idTensorMapLM (encodeRightRecovery R) (traceC_ABC (encodeTripartite ρ)) =
      encodeTripartite ρ := by
  rw [traceC_encodeTripartite]
  ext ⟨a,b,c⟩ ⟨a',b',c'⟩
  have he := congrArg (fun M => M
    ((Fintype.equivFin A).symm a, (Fintype.equivFin B).symm b,
      (Fintype.equivFin C).symm c)
    ((Fintype.equivFin A).symm a', (Fintype.equivFin B).symm b',
      (Fintype.equivFin C).symm c')) hrec
  simp only [idTensorMapLM_apply, idTensorMap_apply] at he ⊢
  change R _ _ _ = _
  convert he using 1
  · apply congrArg (fun X => R X _ _)
    ext x y
    simp [Matrix.bipartiteBlock_apply, Matrix.submatrix_apply,
      equivReindexMap, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]
  · rfl

/-- Exact recovery by a channel on the middle subsystem forces the Markov
condition on arbitrary finite tensor factors. -/
theorem isMarkov_of_right_recovery
    (ρ : Operator (A × B × C)) (hρ : ρ.PosSemidef ∧ ρ.trace = 1)
    (R : Operator B →ₗ[ℂ] Operator (B × C)) (hR : IsKrausCPTP R)
    (hrec : idTensorMapLM R
      (partialTraceRight (ρ.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C))) = ρ) :
    IsMarkov ρ hρ.1.isHermitian :=
  isSSAEquality_of_right_recovery (encodeTripartite ρ)
    (encodeTripartite_density ρ hρ) (encodeRightRecovery R)
    (encodeRightRecovery_isKrausCPTP R hR) (encodeRightRecovery_recovers ρ R hrec)

/-- The Markov condition is equivalent to the existence of an exact local
recovery channel, for arbitrary finite-dimensional density matrices. -/
theorem isMarkov_iff_exists_right_recovery (ρ : QState (A × B × C)) :
    IsMarkov ρ.val ρ.positive.isHermitian ↔
      ∃ R : QChannel B (B × C), idTensorMapLM R.toLinearMap
        (partialTraceRight (ρ.val.submatrix (Equiv.prodAssoc A B C)
          (Equiv.prodAssoc A B C))) = ρ.val := by
  constructor
  · intro hM
    exact ⟨rightRecovery ρ, rightRecovery_recovers ρ hM⟩
  · rintro ⟨R, hR⟩
    exact isMarkov_of_right_recovery ρ.val ⟨ρ.positive, ρ.trace_one⟩
      R.toLinearMap R.cptp hR

end ExtendibilityPaper
