import ExtendibilityPaper.Quantum.MarkovRecovery
import ExtendibilityPaper.Quantum.MarkovStabilityTypes

/-!
# Markov recovery on arbitrary finite tensor factors

The concrete completed Petz recovery channels are transported from `Fin`
bases. The channels are functions of the parent density matrix alone, before
any later spectator system is chosen.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace ExtendibilityPaper

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- Express a density matrix in independent finite bases for its three factors. -/
def encodeTripartiteState (ρ : QState (A × B × C)) :
    QState (Fin (Fintype.card A) × Fin (Fintype.card B) × Fin (Fintype.card C)) where
  val := encodeTripartite ρ.val
  positive := (encodeTripartite_density ρ.val ⟨ρ.positive, ρ.trace_one⟩).1
  trace_one := (encodeTripartite_density ρ.val ⟨ρ.positive, ρ.trace_one⟩).2

/-- Decode a channel whose output has two independent finite factors. -/
def decodeProductChannel
    (Φ : QChannel (Fin (Fintype.card A)) (Fin (Fintype.card B) × Fin (Fintype.card C))) :
    QChannel A (B × C) where
  toLinearMap := equivReindexMap
      ((Fintype.equivFin B).symm.prodCongr (Fintype.equivFin C).symm) ∘ₗ
    Φ.toLinearMap ∘ₗ equivReindexMap (Fintype.equivFin A)
  cptp := isKrausCPTP_comp
    (isKrausCPTP_comp (equivReindexMap_isKrausCPTP _) Φ.cptp)
    (equivReindexMap_isKrausCPTP _)

@[simp]
theorem decodeProductChannel_apply
    (Φ : QChannel (Fin (Fintype.card A)) (Fin (Fintype.card B) × Fin (Fintype.card C)))
    (X : Operator A) (b b' : B) (c c' : C) :
    (decodeProductChannel Φ).toLinearMap X (b,c) (b',c') =
      Φ.toLinearMap (X.submatrix (Fintype.equivFin A).symm (Fintype.equivFin A).symm)
        (Fintype.equivFin B b, Fintype.equivFin C c)
        (Fintype.equivFin B b', Fintype.equivFin C c') := rfl

/-- Completed Petz recovery of the right endpoint on arbitrary finite types. -/
def rightRecovery (ρ : QState (A × B × C)) : QChannel B (B × C) :=
  decodeProductChannel (rightPetz (encodeTripartiteState ρ))

/-- Completed Petz recovery of the left endpoint on arbitrary finite types. -/
def leftRecovery (ρ : QState (A × B × C)) : QChannel B (A × B) :=
  decodeProductChannel (leftPetz (encodeTripartiteState ρ))

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- The finite encoding commutes with erasing the right endpoint. -/
theorem traceC_encodeTripartite (ρ : Operator (A × B × C)) :
    traceC_ABC (encodeTripartite ρ) =
      (partialTraceRight (ρ.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C))).submatrix
        ((Fintype.equivFin A).symm.prodCongr (Fintype.equivFin B).symm)
        ((Fintype.equivFin A).symm.prodCongr (Fintype.equivFin B).symm) := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  change (∑ c, ρ ((Fintype.equivFin A).symm a, (Fintype.equivFin B).symm b,
      (Fintype.equivFin C).symm c)
      ((Fintype.equivFin A).symm a', (Fintype.equivFin B).symm b',
        (Fintype.equivFin C).symm c)) = _
  exact (Fintype.equivFin C).symm.sum_comp (fun c ↦
    ρ ((Fintype.equivFin A).symm a, (Fintype.equivFin B).symm b, c)
      ((Fintype.equivFin A).symm a', (Fintype.equivFin B).symm b', c))

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- The finite encoding commutes with erasing the left endpoint. -/
theorem traceA_encodeTripartite (ρ : Operator (A × B × C)) :
    traceA_ABC (encodeTripartite ρ) =
      (partialTraceLeft ρ).submatrix
        ((Fintype.equivFin B).symm.prodCongr (Fintype.equivFin C).symm)
        ((Fintype.equivFin B).symm.prodCongr (Fintype.equivFin C).symm) := by
  ext ⟨b,c⟩ ⟨b',c'⟩
  exact (Fintype.equivFin A).symm.sum_comp (fun a ↦
    ρ (a, (Fintype.equivFin B).symm b, (Fintype.equivFin C).symm c)
      (a, (Fintype.equivFin B).symm b', (Fintype.equivFin C).symm c'))

/-- Transport a right recovery equation out of finite bases. -/
theorem decodeProductChannel_right_recovery (ρ : QState (A × B × C))
    (Φ : QChannel (Fin (Fintype.card B)) (Fin (Fintype.card B) × Fin (Fintype.card C)))
    (h : idTensorMapLM Φ.toLinearMap (traceC_ABC (encodeTripartite ρ.val)) = encodeTripartite ρ.val) :
    idTensorMapLM (decodeProductChannel Φ).toLinearMap
      (partialTraceRight (ρ.val.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C))) =
      ρ.val := by
  rw [traceC_encodeTripartite] at h
  ext ⟨a,b,c⟩ ⟨a',b',c'⟩
  have he := congrFun (congrFun h
    (Fintype.equivFin A a, Fintype.equivFin B b, Fintype.equivFin C c))
    (Fintype.equivFin A a', Fintype.equivFin B b', Fintype.equivFin C c')
  simp only [idTensorMapLM_apply, idTensorMap_apply,
    decodeProductChannel_apply]
  simp only [idTensorMapLM_apply, idTensorMap_apply, encodeTripartite,
    Matrix.submatrix_apply, tripartiteFiniteBasis, Equiv.prodCongr_apply,
    Prod.map, Equiv.symm_apply_apply] at he
  convert he using 1
  apply congrArg (fun X ↦ Φ.toLinearMap X _ _)
  ext x y
  simp [Matrix.bipartiteBlock_apply, Matrix.submatrix_apply]

/-- Transport a left recovery equation out of finite bases. -/
theorem decodeProductChannel_left_recovery (ρ : QState (A × B × C))
    (Φ : QChannel (Fin (Fintype.card B)) (Fin (Fintype.card A) × Fin (Fintype.card B)))
    (h : tensorMapIdLM Φ.toLinearMap (traceA_ABC (encodeTripartite ρ.val)) =
      (encodeTripartite ρ.val).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) :
    tensorMapIdLM (decodeProductChannel Φ).toLinearMap (partialTraceLeft ρ.val) =
      ρ.val.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) := by
  rw [traceA_encodeTripartite] at h
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  have he := congrFun (congrFun h
    ((Fintype.equivFin A a, Fintype.equivFin B b), Fintype.equivFin C c))
    ((Fintype.equivFin A a', Fintype.equivFin B b'), Fintype.equivFin C c')
  simp only [tensorMapIdLM_apply, tensorMapId_apply,
    decodeProductChannel_apply]
  simp only [tensorMapIdLM_apply, tensorMapId_apply, encodeTripartite,
    Matrix.submatrix_apply, tripartiteFiniteBasis, Equiv.prodCongr_apply,
    Equiv.prodAssoc_apply, Prod.map, Equiv.symm_apply_apply] at he
  convert he using 1
  apply congrArg (fun X ↦ Φ.toLinearMap X _ _)
  ext x y
  simp [Matrix.bipartiteSlice_apply, Matrix.submatrix_apply]
  rfl

/-- The right recovery is exact whenever conditional mutual information is zero. -/
theorem rightRecovery_recovers (ρ : QState (A × B × C))
    (hSSA : IsMarkov ρ.val ρ.positive.isHermitian) :
    idTensorMapLM (rightRecovery ρ).toLinearMap
      (partialTraceRight (ρ.val.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C))) =
      ρ.val :=
  decodeProductChannel_right_recovery ρ (rightPetz (encodeTripartiteState ρ))
    (rightPetz_recovers (encodeTripartiteState ρ) hSSA)

/-- The left recovery is exact, with the recovered `AB` output grouped together. -/
theorem leftRecovery_recovers (ρ : QState (A × B × C))
    (hSSA : IsMarkov ρ.val ρ.positive.isHermitian) :
    tensorMapIdLM (leftRecovery ρ).toLinearMap (partialTraceLeft ρ.val) =
      ρ.val.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) :=
  decodeProductChannel_left_recovery ρ (leftPetz (encodeTripartiteState ρ))
    (leftPetz_recovers (encodeTripartiteState ρ) hSSA)

end ExtendibilityPaper
