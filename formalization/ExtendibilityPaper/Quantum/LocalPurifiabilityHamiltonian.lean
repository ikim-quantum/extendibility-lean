import ExtendibilityPaper.Quantum.LocalPurifiabilityBasic
import QICLean.Analysis.SemidefiniteProgram

/-! The support-projector Hamiltonian associated with local purifiability.
Its zero-energy states are exactly the states supported by the reference.
This realizes the consistency-to-subspace passage used for LTQO. -/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace ExtendibilityPaper

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- The positive projection onto the complement of the reference support. -/
def supportHamiltonian (σ : QState A) : Operator A :=
  1 - σ.positive.supportProj

theorem supportHamiltonian_positive (σ : QState A) :
    (supportHamiltonian σ).PosSemidef :=
  σ.positive.one_sub_supportProj_posSemidef

theorem supportHamiltonian_idempotent (σ : QState A) :
    supportHamiltonian σ * supportHamiltonian σ = supportHamiltonian σ :=
  σ.positive.isHermitian.one_sub_supportProj_idem

/-- Ordinary real expectation value of a Hermitian Hamiltonian. -/
def energy (H : Operator A) (τ : QState A) : ℝ := (H * τ.val).trace.re

theorem supportHamiltonian_energy_nonneg (σ τ : QState A) :
    0 ≤ energy (supportHamiltonian σ) τ :=
  (Complex.nonneg_iff.mp ((supportHamiltonian_positive σ).trace_mul_nonneg τ.positive)).1

/-- No spectral gap or faithfulness assumption is needed: zero expected energy
for this positive Hamiltonian is exactly reference-support containment. -/
theorem supportHamiltonian_energy_zero_iff (σ τ : QState A) :
    energy (supportHamiltonian σ) τ = 0 ↔ τ.SupportedBy σ := by
  have hnonneg := (supportHamiltonian_positive σ).trace_mul_nonneg τ.positive
  constructor
  · intro h
    have ht : (supportHamiltonian σ * τ.val).trace = 0 := by
      apply Complex.ext
      · exact h
      · exact (Complex.nonneg_iff.mp hnonneg).2.symm
    have hm := (supportHamiltonian_positive σ).mul_eq_zero_of_trace_mul_eq_zero
      τ.positive ht
    rw [supportHamiltonian, sub_mul, one_mul, sub_eq_zero] at hm
    exact hm.symm
  · intro h
    have hm : supportHamiltonian σ * τ.val = 0 := by
      rw [supportHamiltonian, sub_mul, one_mul, h, sub_self]
    simp [energy, hm]

/-- The reference state itself is a zero-energy state, so the Hamiltonian is
frustration free and its ground-state set is nonempty. -/
theorem supportHamiltonian_reference_energy (σ : QState A) :
    energy (supportHamiltonian σ) σ = 0 := by
  apply (supportHamiltonian_energy_zero_iff σ σ).mpr
  exact σ.positive.isHermitian.supportProj_mul_self

/-- Condition (5) gives exact local indistinguishability of all ground states. -/
theorem FixedSupportedMarginal.ground_marginal {σ : QState (B × C)}
    (h : FixedSupportedMarginal σ) (τ : QState (B × C))
    (hzero : energy (supportHamiltonian σ) τ = 0) :
    purifiabilityMarginal τ = purifiabilityMarginal σ :=
  h τ ((supportHamiltonian_energy_zero_iff σ τ).mp hzero)

end ExtendibilityPaper
