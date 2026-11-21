import ExtendibilityPaper.Quantum.MarkovTensor
import ExtendibilityPaper.Quantum.MarkovStabilityTypes
import QICLean.Entropy.StrongSubadditivity

/-!
# Numerical conditional mutual information

Conditional mutual information is the usual four-term entropy expression on
the actual joint marginals. Its nonnegativity follows from QICLean's proved
strong subadditivity theorem, including singular states and arbitrary finite
tensor factors. Vanishing is equivalent to the Markov predicate used by the
merging theorem. These are the CMI facts used in the manuscript's boundary
gluing section (`sec:cmi`).
-/

noncomputable section

open Matrix ExtendibilityPaper.MarkovTensor
open scoped ComplexOrder

namespace ExtendibilityPaper

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- The von Neumann entropy of a density matrix, with natural logarithms. -/
def entropy (ρ : QState A) : ℝ :=
  vonNeumannEntropy ρ.val ρ.positive.isHermitian

/-- The B marginal of a state on ABC, obtained by discarding A and C. -/
def marginalB (ρ : QState (A × B × C)) : QState B :=
  discardLeftChannel.mapState (marginalAB ρ)

/-- Quantum conditional mutual information:
`I(A:C | B) = S(AB) + S(BC) - S(B) - S(ABC)`, using natural logarithms. -/
def conditionalMutualInfo (ρ : QState (A × B × C)) : ℝ :=
  entropy (marginalAB ρ) + entropy (marginalBC ρ) -
    entropy (marginalB ρ) - entropy ρ

/-- Bijective basis relabeling preserves entropy. -/
theorem entropy_relabel (e : A ≃ B) (ρ : QState A) :
    entropy (relabel e ρ) = entropy ρ :=
  vonNeumannEntropy_submatrix_equiv e.symm ρ.val ρ.positive.isHermitian

/-- Encoding a state in finite bases preserves its full entropy. -/
theorem entropy_encodeTripartite (ρ : QState (A × B × C)) :
    vonNeumannEntropy (encodeTripartite ρ.val)
        (ρ.positive.isHermitian.submatrix (tripartiteFiniteBasis A B C)) =
      entropy ρ :=
  vonNeumannEntropy_submatrix_equiv _ _ _

theorem cmi_traceC_encodeTripartite (ρ : QState (A × B × C)) :
    traceC_ABC (encodeTripartite ρ.val) =
      (marginalAB ρ).val.submatrix
        ((Fintype.equivFin A).symm.prodCongr (Fintype.equivFin B).symm)
        ((Fintype.equivFin A).symm.prodCongr (Fintype.equivFin B).symm) := by
  ext x y
  change (∑ c, ρ.val ((Fintype.equivFin A).symm x.1,
      (Fintype.equivFin B).symm x.2, (Fintype.equivFin C).symm c)
      ((Fintype.equivFin A).symm y.1,
      (Fintype.equivFin B).symm y.2, (Fintype.equivFin C).symm c)) =
    ∑ c, ρ.val ((Fintype.equivFin A).symm x.1,
      (Fintype.equivFin B).symm x.2, c)
      ((Fintype.equivFin A).symm y.1, (Fintype.equivFin B).symm y.2, c)
  exact Equiv.sum_comp (Fintype.equivFin C).symm
    (fun c ↦ ρ.val ((Fintype.equivFin A).symm x.1,
      (Fintype.equivFin B).symm x.2, c)
      ((Fintype.equivFin A).symm y.1, (Fintype.equivFin B).symm y.2, c))

theorem cmi_traceA_encodeTripartite (ρ : QState (A × B × C)) :
    traceA_ABC (encodeTripartite ρ.val) =
      (marginalBC ρ).val.submatrix
        ((Fintype.equivFin B).symm.prodCongr (Fintype.equivFin C).symm)
        ((Fintype.equivFin B).symm.prodCongr (Fintype.equivFin C).symm) := by
  ext x y
  change (∑ a, ρ.val ((Fintype.equivFin A).symm a,
      (Fintype.equivFin B).symm x.1, (Fintype.equivFin C).symm x.2)
      ((Fintype.equivFin A).symm a,
      (Fintype.equivFin B).symm y.1, (Fintype.equivFin C).symm y.2)) =
    ∑ a, ρ.val (a, (Fintype.equivFin B).symm x.1, (Fintype.equivFin C).symm x.2)
      (a, (Fintype.equivFin B).symm y.1, (Fintype.equivFin C).symm y.2)
  exact Equiv.sum_comp (Fintype.equivFin A).symm
    (fun a ↦ ρ.val (a, (Fintype.equivFin B).symm x.1, (Fintype.equivFin C).symm x.2)
      (a, (Fintype.equivFin B).symm y.1, (Fintype.equivFin C).symm y.2))

theorem cmi_traceAC_encodeTripartite (ρ : QState (A × B × C)) :
    traceAC_ABC (encodeTripartite ρ.val) =
      (marginalB ρ).val.submatrix
        (Fintype.equivFin B).symm (Fintype.equivFin B).symm := by
  ext x y
  change (∑ a, ∑ c, ρ.val ((Fintype.equivFin A).symm a,
      (Fintype.equivFin B).symm x, (Fintype.equivFin C).symm c)
      ((Fintype.equivFin A).symm a,
      (Fintype.equivFin B).symm y, (Fintype.equivFin C).symm c)) =
    ∑ a, ∑ c, ρ.val (a, (Fintype.equivFin B).symm x, c)
      (a, (Fintype.equivFin B).symm y, c)
  calc
    _ = ∑ a, ∑ c, ρ.val ((Fintype.equivFin A).symm a,
        (Fintype.equivFin B).symm x, c)
        ((Fintype.equivFin A).symm a, (Fintype.equivFin B).symm y, c) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Equiv.sum_comp (Fintype.equivFin C).symm
        (fun c ↦ ρ.val ((Fintype.equivFin A).symm a,
          (Fintype.equivFin B).symm x, c)
          ((Fintype.equivFin A).symm a, (Fintype.equivFin B).symm y, c))
    _ = _ := Equiv.sum_comp (Fintype.equivFin A).symm
      (fun a ↦ ∑ c, ρ.val (a, (Fintype.equivFin B).symm x, c)
        (a, (Fintype.equivFin B).symm y, c))

theorem entropy_traceC_encodeTripartite (ρ : QState (A × B × C)) :
    vonNeumannEntropy (traceC_ABC (encodeTripartite ρ.val))
        (traceC_ABC_isHermitian
          (ρ.positive.isHermitian.submatrix (tripartiteFiniteBasis A B C))) =
      entropy (marginalAB ρ) := by
  calc
    _ = vonNeumannEntropy _ ((marginalAB ρ).positive.isHermitian.submatrix _) :=
      vonNeumannEntropy_congr (cmi_traceC_encodeTripartite ρ) _ _
    _ = _ := vonNeumannEntropy_submatrix_equiv _ _ _

theorem entropy_traceA_encodeTripartite (ρ : QState (A × B × C)) :
    vonNeumannEntropy (traceA_ABC (encodeTripartite ρ.val))
        (traceA_ABC_isHermitian
          (ρ.positive.isHermitian.submatrix (tripartiteFiniteBasis A B C))) =
      entropy (marginalBC ρ) := by
  calc
    _ = vonNeumannEntropy _ ((marginalBC ρ).positive.isHermitian.submatrix _) :=
      vonNeumannEntropy_congr (cmi_traceA_encodeTripartite ρ) _ _
    _ = _ := vonNeumannEntropy_submatrix_equiv _ _ _

theorem entropy_traceAC_encodeTripartite (ρ : QState (A × B × C)) :
    vonNeumannEntropy (traceAC_ABC (encodeTripartite ρ.val))
        (traceAC_ABC_isHermitian
          (ρ.positive.isHermitian.submatrix (tripartiteFiniteBasis A B C))) =
      entropy (marginalB ρ) := by
  calc
    _ = vonNeumannEntropy _ ((marginalB ρ).positive.isHermitian.submatrix _) :=
      vonNeumannEntropy_congr (cmi_traceAC_encodeTripartite ρ) _ _
    _ = _ := vonNeumannEntropy_submatrix_equiv _ _ _

/-- Strong subadditivity for arbitrary finite tensor factors, including
singular density matrices: `S(ABC) + S(B) ≤ S(AB) + S(BC)`. -/
theorem entropy_strongSubadditivity (ρ : QState (A × B × C)) :
    entropy ρ + entropy (marginalB ρ) ≤
      entropy (marginalAB ρ) + entropy (marginalBC ρ) := by
  have h := Entropy.strongSubadditivity (encodeTripartite ρ.val)
    (encodeTripartite_density ρ.val ⟨ρ.positive, ρ.trace_one⟩)
  change vonNeumannEntropy _ _ + vonNeumannEntropy _ _ ≤
    vonNeumannEntropy _ _ + vonNeumannEntropy _ _ at h
  simpa only [entropy_encodeTripartite, entropy_traceAC_encodeTripartite,
    entropy_traceC_encodeTripartite, entropy_traceA_encodeTripartite] using h

/-- `I(A:C | B) ≥ 0` for every finite-dimensional density matrix.
Strong subadditivity is a proved dependency, not an additional hypothesis. -/
theorem conditionalMutualInfo_nonneg (ρ : QState (A × B × C)) :
    0 ≤ conditionalMutualInfo ρ := by
  have h := entropy_strongSubadditivity ρ
  unfold conditionalMutualInfo
  linarith

/-- The Markov predicate is exactly vanishing of the usual numerical CMI. -/
theorem conditionalMutualInfo_eq_zero_iff (ρ : QState (A × B × C)) :
    conditionalMutualInfo ρ = 0 ↔ IsMarkov ρ.val ρ.positive.isHermitian := by
  unfold IsMarkov IsSSAEquality
  rw [entropy_encodeTripartite, entropy_traceAC_encodeTripartite,
    entropy_traceC_encodeTripartite, entropy_traceA_encodeTripartite]
  unfold conditionalMutualInfo
  constructor <;> intro h <;> linarith

end ExtendibilityPaper
