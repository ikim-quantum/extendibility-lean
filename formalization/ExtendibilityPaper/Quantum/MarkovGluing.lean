import ExtendibilityPaper.Quantum.MarkovCore
import ExtendibilityPaper.Quantum.MarkovRecovery
import ExtendibilityPaper.Quantum.MarkovStability

/-!
# The quantum Markov merging lemma

Two density matrices on `ABC` and `BCD`, with the same *joint* `BC` marginal
and vanishing conditional mutual informations, merge into a density matrix on
`ABCD` preserving both parents and satisfying both enlarged Markov conditions.

The recovery channel is chosen from the right parent before the exterior
dimension and left parent are quantified. No invertibility assumptions occur.
Product endpoint spaces are flattened to `Fin` only to match QICLean's entropy
API; all such changes of basis are explicit equivalences.
-/

noncomputable section

namespace ExtendibilityPaper.MarkovGluing

open Matrix
open scoped ComplexOrder

variable {a b c d : ℕ}

/-- Quantum conditional mutual information in its four-entropy form. -/
def conditionalMutualInfo (ρ : Operator (Fin a × Fin b × Fin c))
    (hρ : ρ.IsHermitian) : ℝ :=
  vonNeumannEntropy (traceC_ABC ρ) (traceC_ABC_isHermitian hρ) +
    vonNeumannEntropy (traceA_ABC ρ) (traceA_ABC_isHermitian hρ) -
    vonNeumannEntropy (traceAC_ABC ρ) (traceAC_ABC_isHermitian hρ) -
    vonNeumannEntropy ρ hρ

theorem conditionalMutualInfo_eq_zero_iff
    (ρ : Operator (Fin a × Fin b × Fin c)) (hρ : ρ.IsHermitian) :
    conditionalMutualInfo ρ hρ = 0 ↔ IsSSAEquality ρ hρ := by
  unfold conditionalMutualInfo IsSSAEquality
  constructor <;> intro h <;> linarith

/-- The chosen channel depends only on the right two-body marginal, even
when the exterior dimension changes. -/
theorem rightPetz_uniform {b' : ℕ}
    (σ : QState (Fin b × Fin c × Fin d))
    (σ' : QState (Fin b' × Fin c × Fin d))
    (h : traceA_ABC σ.val = traceA_ABC σ'.val) :
    (rightPetz σ).toLinearMap = (rightPetz σ').toLinearMap := by
  change partialTraceRightPetzChannel _ _ = partialTraceRightPetzChannel _ _
  congr 1

/-- Reassociate the left parent as `(AB)C`. -/
def associateLeft (ρ : QState (Fin a × Fin b × Fin c)) :
    QState ((Fin a × Fin b) × Fin c) where
  val := ρ.val.submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
  positive := ρ.positive.submatrix (Equiv.prodAssoc _ _ _)
  trace_one := (trace_submatrix_equiv (Equiv.prodAssoc _ _ _) ρ.val).trans ρ.trace_one

@[simp] theorem leftOverlap_associateLeft (ρ : QState (Fin a × Fin b × Fin c)) :
    leftOverlap (associateLeft ρ).val = traceA_ABC ρ.val := rfl

@[simp] theorem rightOverlap_eq_traceC (σ : QState (Fin b × Fin c × Fin d)) :
    rightOverlap σ.val = traceC_ABC σ.val := rfl

/-- Label the last endpoint `CD` by a single finite index. -/
def groupCDIndex (a b c d : ℕ) :
    (Fin a × Fin b × Fin (c * d)) ≃ ((Fin a × Fin b) × (Fin c × Fin d)) :=
  (Equiv.prodCongr (Equiv.refl (Fin a))
    (Equiv.prodCongr (Equiv.refl (Fin b)) finProdFinEquiv.symm)).trans
      (Equiv.prodAssoc (Fin a) (Fin b) (Fin c × Fin d)).symm

/-- Label the first endpoint `AB` by a single finite index. -/
def groupABIndex (a b c d : ℕ) :
    (Fin (a * b) × Fin c × Fin d) ≃ ((Fin a × Fin b) × (Fin c × Fin d)) :=
  Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin c × Fin d))

def groupCD (τ : Operator ((Fin a × Fin b) × (Fin c × Fin d))) :
    Operator (Fin a × Fin b × Fin (c * d)) :=
  τ.submatrix (groupCDIndex a b c d) (groupCDIndex a b c d)

def groupAB (τ : Operator ((Fin a × Fin b) × (Fin c × Fin d))) :
    Operator (Fin (a * b) × Fin c × Fin d) :=
  τ.submatrix (groupABIndex a b c d) (groupABIndex a b c d)

/-- `I(A : CD | B) = 0`. -/
def LeftMarkov (τ : QState ((Fin a × Fin b) × (Fin c × Fin d))) : Prop :=
  IsSSAEquality (groupCD τ.val) (τ.positive.submatrix (groupCDIndex a b c d)).isHermitian

/-- `I(AB : D | C) = 0`. -/
def RightMarkov (τ : QState ((Fin a × Fin b) × (Fin c × Fin d))) : Prop :=
  IsSSAEquality (groupAB τ.val) (τ.positive.submatrix (groupABIndex a b c d)).isHermitian

/-- A product output space with its standard finite labeling. -/
def flattenOutput {X : Type*} [Fintype X] [DecidableEq X] {n m : ℕ}
    (Φ : QChannel X (Fin n × Fin m)) : QChannel X (Fin (n * m)) where
  toLinearMap := (equivReindexMap finProdFinEquiv).comp Φ.toLinearMap
  cptp := isKrausCPTP_comp Φ.cptp (equivReindexMap_isKrausCPTP finProdFinEquiv)

theorem groupCD_gluedState (β : QChannel (Fin c) (Fin c × Fin d))
    (ρ : QState (Fin a × Fin b × Fin c)) :
    groupCD (gluedState β (associateLeft ρ)).val =
      rightEndpointMap (flattenOutput β).toLinearMap ρ.val := rfl

theorem groupAB_leftRecovery (α : QChannel (Fin b) (Fin a × Fin b))
    (σ : Operator (Fin b × Fin c × Fin d)) :
    groupAB (tensorMapIdLM α.toLinearMap σ) =
      leftEndpointMap (flattenOutput α).toLinearMap σ := rfl

/-- The left enlarged Markov condition follows from the left parent's Markov
condition and locality of the right recovery channel. -/
theorem gluedState_leftMarkov (β : QChannel (Fin c) (Fin c × Fin d))
    (ρ : QState (Fin a × Fin b × Fin c))
    (hρ : IsSSAEquality ρ.val ρ.positive.isHermitian) :
    LeftMarkov (gluedState β (associateLeft ρ)) := by
  exact isSSAEquality_rightEndpointMap (flattenOutput β).toLinearMap
    (flattenOutput β).cptp ρ.val ⟨ρ.positive, ρ.trace_one⟩ hρ

/-- Uniform Markov merging: the right parent chooses one channel which works
for every exterior system and every compatible left Markov parent. -/
theorem merging_universal
    (σ : QState (Fin b × Fin c × Fin d))
    (hσ : IsSSAEquality σ.val σ.positive.isHermitian) :
    ∃ β : QChannel (Fin c) (Fin c × Fin d),
      ∀ (a : ℕ) (ρ : QState (Fin a × Fin b × Fin c)),
        traceA_ABC ρ.val = traceC_ABC σ.val →
        IsSSAEquality ρ.val ρ.positive.isHermitian →
        retainABC (gluedState β (associateLeft ρ)).val = (associateLeft ρ).val ∧
        retainBCD (gluedState β (associateLeft ρ)).val = σ.val ∧
        LeftMarkov (gluedState β (associateLeft ρ)) ∧
        RightMarkov (gluedState β (associateLeft ρ)) := by
  refine ⟨rightPetz σ, ?_⟩
  intro a ρ hoverlap hρ
  have hl : tensorMapIdLM (leftPetz ρ).toLinearMap
      (leftOverlap (associateLeft ρ).val) = (associateLeft ρ).val :=
    leftPetz_recovers ρ hρ
  have hr : idTensorMapLM (rightPetz σ).toLinearMap (rightOverlap σ.val) = σ.val :=
    rightPetz_recovers σ hσ
  have ho : leftOverlap (associateLeft ρ).val = rightOverlap σ.val := hoverlap
  have hm := gluedState_marginals (leftPetz ρ) (rightPetz σ)
    (associateLeft ρ) σ ho hl hr
  refine ⟨hm.1, hm.2, gluedState_leftMarkov (rightPetz σ) ρ hρ, ?_⟩
  have heq := gluedState_eq_leftRecovery (leftPetz ρ) (rightPetz σ)
    (associateLeft ρ) σ hl (by rw [ho]; exact hr)
  have hflat : groupAB (gluedState (rightPetz σ) (associateLeft ρ)).val =
      leftEndpointMap (flattenOutput (leftPetz ρ)).toLinearMap σ.val := by
    rw [heq, groupAB_leftRecovery]
  have hs := isSSAEquality_leftEndpointMap (flattenOutput (leftPetz ρ)).toLinearMap
    (flattenOutput (leftPetz ρ)).cptp σ.val ⟨σ.positive, σ.trace_one⟩ hσ
  unfold RightMarkov
  have transfer {X Y : Operator (Fin (a * b) × Fin c × Fin d)}
      (hXY : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
      IsSSAEquality Y hY → IsSSAEquality X hX := by
    subst Y
    exact id
  exact transfer hflat _ _ hs

/-- The manuscript's merging lemma, with both parent marginals and both
enlarged conditional mutual informations. -/
theorem merging
    (ρ : QState (Fin a × Fin b × Fin c))
    (σ : QState (Fin b × Fin c × Fin d))
    (hoverlap : traceA_ABC ρ.val = traceC_ABC σ.val)
    (hρ : IsSSAEquality ρ.val ρ.positive.isHermitian)
    (hσ : IsSSAEquality σ.val σ.positive.isHermitian) :
    ∃ τ : QState ((Fin a × Fin b) × (Fin c × Fin d)),
      retainABC τ.val = (associateLeft ρ).val ∧
      retainBCD τ.val = σ.val ∧ LeftMarkov τ ∧ RightMarkov τ := by
  obtain ⟨β, hβ⟩ := merging_universal σ hσ
  exact ⟨gluedState β (associateLeft ρ), hβ a ρ hoverlap hρ⟩

/-- The same merging lemma stated literally with vanishing quantum
conditional mutual informations. -/
theorem merging_cmi
    (ρ : QState (Fin a × Fin b × Fin c))
    (σ : QState (Fin b × Fin c × Fin d))
    (hoverlap : traceA_ABC ρ.val = traceC_ABC σ.val)
    (hρ : conditionalMutualInfo ρ.val ρ.positive.isHermitian = 0)
    (hσ : conditionalMutualInfo σ.val σ.positive.isHermitian = 0) :
    ∃ τ : QState ((Fin a × Fin b) × (Fin c × Fin d)),
      retainABC τ.val = (associateLeft ρ).val ∧
      retainBCD τ.val = σ.val ∧
      conditionalMutualInfo (groupCD τ.val)
        (τ.positive.submatrix (groupCDIndex a b c d)).isHermitian = 0 ∧
      conditionalMutualInfo (groupAB τ.val)
        (τ.positive.submatrix (groupABIndex a b c d)).isHermitian = 0 := by
  obtain ⟨τ, hABC, hBCD, hL, hR⟩ := merging ρ σ hoverlap
    ((conditionalMutualInfo_eq_zero_iff _ _).mp hρ)
    ((conditionalMutualInfo_eq_zero_iff _ _).mp hσ)
  exact ⟨τ, hABC, hBCD, (conditionalMutualInfo_eq_zero_iff _ _).mpr hL,
    (conditionalMutualInfo_eq_zero_iff _ _).mpr hR⟩

end ExtendibilityPaper.MarkovGluing
