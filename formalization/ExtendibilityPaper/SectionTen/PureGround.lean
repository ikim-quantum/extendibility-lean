import ExtendibilityPaper.SectionTen.SphericalCompletion
import ExtendibilityPaper.Quantum.LocalPurifiabilityEntropy

/-! A finite zero-energy state always contains an actual pure zero-energy
state in its support. -/

noncomputable section
open Matrix
open scoped ComplexOrder
namespace ExtendibilityPaper.SectionTen
open FiniteSystem LocalPurifiabilityEntropy

theorem exists_pure_supported {A : Type*} [Fintype A] [DecidableEq A] (ρ : QState A) :
    ∃ ψ : QState A, IsPure ψ ∧ ψ.SupportedBy ρ := by
  classical
  let h := ρ.positive.isHermitian
  obtain ⟨k, hk⟩ : ∃ k, h.eigenvalues k ≠ 0 := by
    by_contra! hn
    have ht := h.trace_eq_sum_eigenvalues
    simp [hn, ρ.trace_one] at ht
  let U : Operator A := h.eigenvectorUnitary
  have hu : star U * U = 1 := by
    exact (Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property)
  let v : A → ℂ := fun a => U a k
  let P := vecMulVec v (star v)
  have tr : P.trace = 1 := by
    have hu' := congrArg (fun M : Operator A => M k k) hu
    simpa [P, v, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm] using hu'
  let ψ : QState A := ⟨P, posSemidef_vecMulVec_self_star _, tr⟩
  refine ⟨ψ, ⟨v, rfl⟩, ?_⟩
  have hP : P = U * single k k 1 * star U := by
    ext a b
    simp [P, v, Matrix.mul_apply, Matrix.single, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, vecMulVec_apply, ite_and, Finset.mul_sum, Finset.sum_mul]
  change (U * diagonal (fun i => if h.eigenvalues i ≠ 0 then (1 : ℂ) else 0) * star U) * P = P
  rw [hP]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U) U, hu, one_mul, ← Matrix.mul_assoc (diagonal _) (single k k 1)]
  have he : diagonal (fun i => if h.eigenvalues i ≠ 0 then (1 : ℂ) else 0) * single k k 1 =
      single k k 1 := by
    ext i j
    by_cases hi : i = k
    · subst i; simp [Matrix.diagonal_mul, Matrix.single, hk]
    · simp [Matrix.diagonal_mul, Matrix.single, Ne.symm hi]
  rw [he]

variable {Ω ι : Type*} [DecidableEq Ω] [Fintype ι]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

theorem LocalHamiltonian.exists_pure_zeroEnergy (K : LocalHamiltonian H ι) {W : Finset Ω}
    {ρ : QState (Basis H W)} (h : K.ZeroEnergy ρ) :
    ∃ ψ : QState (Basis H W), IsPure ψ ∧ K.ZeroEnergy ψ := by
  obtain ⟨ψ, hp, hs⟩ := exists_pure_supported ρ
  exact ⟨ψ, hp, LocalHamiltonian.ZeroEnergy.of_supported K h hs⟩

end ExtendibilityPaper.SectionTen
