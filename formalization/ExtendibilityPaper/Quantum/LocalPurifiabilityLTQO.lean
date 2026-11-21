import ExtendibilityPaper.Quantum.LocalPurifiability

/-! The exact finite-region implications between local purifiability and
local indistinguishability of frustration-free ground states. -/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace ExtendibilityPaper

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- Exact local topological quantum order for one finite patch: all zero-energy
states have the same interior marginal. -/
def ExactLTQO (H : Operator (B × C)) : Prop :=
  ∀ ρ τ : QState (B × C), energy H ρ = 0 → energy H τ = 0 →
    purifiabilityMarginal ρ = purifiabilityMarginal τ

theorem energy_zero_iff_mul_zero (H : Operator A) (hH : H.PosSemidef) (τ : QState A) :
    energy H τ = 0 ↔ H * τ.val = 0 := by
  constructor
  · intro h
    apply hH.mul_eq_zero_of_trace_mul_eq_zero τ.positive
    apply Complex.ext
    · exact h
    · exact (Complex.nonneg_iff.mp (hH.trace_mul_nonneg τ.positive)).2.symm
  · intro h
    simp [energy, h]

/-- Every state supported by a zero-energy state is itself a zero-energy state
of the same positive Hamiltonian. -/
theorem energy_zero_of_supported (H : Operator A) (hH : H.PosSemidef)
    (σ τ : QState A) (hσ : energy H σ = 0) (hs : τ.SupportedBy σ) :
    energy H τ = 0 := by
  apply (energy_zero_iff_mul_zero H hH τ).mpr
  have hmul := (energy_zero_iff_mul_zero H hH σ).mp hσ
  obtain ⟨W, hW⟩ := σ.positive.exists_supportProj_eq_mul
  calc
    H * τ.val = H * (σ.positive.supportProj * τ.val) := by rw [hs]
    _ = (H * σ.val) * W * τ.val := by rw [hW]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hmul, zero_mul, zero_mul]

/-- The finite-region content of `thm:LTQO_purifiability`: every zero-energy
state of a positive Hamiltonian with exact LTQO is locally purifiable. -/
theorem ExactLTQO.locallyPurifiable {H : Operator (B × C)}
    (h : ExactLTQO H) (hH : H.PosSemidef) (σ : QState (B × C))
    (hσ : energy H σ = 0) : LocallyPurifiable σ := by
  apply (locallyPurifiable_iff_fixedSupportedMarginal σ).mpr
  intro τ hs
  exact h τ σ (energy_zero_of_supported H hH σ τ hσ hs) hσ

/-- The converse constructs the Hamiltonian rather than postulating its
ground-state space. -/
theorem LocallyPurifiable.supportHamiltonian_ltqo {σ : QState (B × C)}
    (h : LocallyPurifiable σ) : ExactLTQO (supportHamiltonian σ) := by
  intro ρ τ hρ hτ
  exact (h.ground_marginal ρ hρ).trans (h.ground_marginal τ hτ).symm

/-- Local purifiability is equivalent to being a ground state of some explicit
positive, frustration-free patch Hamiltonian with exact LTQO. -/
theorem locallyPurifiable_iff_exists_ltqoHamiltonian (σ : QState (B × C)) :
    LocallyPurifiable σ ↔
      ∃ H : Operator (B × C), H.PosSemidef ∧ energy H σ = 0 ∧ ExactLTQO H := by
  constructor
  · intro h
    exact ⟨supportHamiltonian σ, supportHamiltonian_positive σ,
      supportHamiltonian_reference_energy σ, h.supportHamiltonian_ltqo⟩
  · rintro ⟨H, hH, hσ, hltqo⟩
    exact hltqo.locallyPurifiable hH σ hσ

end ExtendibilityPaper
