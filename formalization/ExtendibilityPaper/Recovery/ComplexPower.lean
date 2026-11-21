import QICLean.Analysis.CfcKronecker
import QICLean.Analysis.CfcConjugation
import QICLean.Analysis.TraceCFC
import QICLean.Analysis.MatrixSqrt
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex powers of positive definite matrices

For a positive definite matrix `σ` with spectral decomposition `σ = U diag(λ) U†`
(`U = eigenvectorUnitary`), the complex power is
`cpow hσ z = U diag(λ ^ z) U†`.  It is holomorphic (entire) in `z`, satisfies the
group law, `σ^{it}` is unitary, and it is compatible with Kronecker products.

## Main results

* `Recovery.cpow`, `cpow_add`, `cpow_zero`, `cpow_one`, `cpow_conjTranspose`.
* `cpow_ofReal`: agreement with `σ ^ (r : ℝ)` (`CFC.rpow`); `cpow_half_eq_sqrt`.
* `cpow_mul_I_mem_unitary`, `norm_cpow_of_re_eq_zero` (L2 operator norm `= 1`).
* `differentiable_cpow`, `continuous_cpow`.
* `norm_cpow_le_of_re_mem_Icc`: `‖cpow z‖ ≤ max 1 M` for `0 ≤ re z ≤ 1` and
  `M` an upper bound on the eigenvalues (L2 operator norm).
* `cpow_kronecker`, `cpow_one_kronecker`, `cpow_kronecker_one`.

Basis independence is obtained via `cpow_eq_of_conj`: any unitary diagonalization
computes `cpow` (proved by splitting into real and imaginary parts of the scalar
function and using the Hermitian continuous functional calculus).
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace ExtendibilityPaper.Recovery

open Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Spectral calculus with complex-valued function. -/
noncomputable def specFun {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℂ) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i => f (hA.eigenvalues i)) * star (hA.eigenvectorUnitary : Matrix n n ℂ)

private lemma diagonal_split (g : n → ℂ) :
    diagonal g = diagonal (fun i => (((g i).re : ℝ) : ℂ)) +
      Complex.I • diagonal (fun i => (((g i).im : ℝ) : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    apply Complex.ext <;> simp
  · simp [diagonal_apply_ne _ h]

/-- `specFun` is computed by any unitary diagonalization. -/
theorem specFun_eq_of_conj {A : Matrix n n ℂ} (hA : A.IsHermitian) (V : unitary (Matrix n n ℂ))
    (d : n → ℝ) (hV : A = (V : Matrix n n ℂ) * diagonal (fun i => (d i : ℂ)) * star (V : Matrix n n ℂ))
    (f : ℝ → ℂ) :
    specFun hA f = (V : Matrix n n ℂ) * diagonal (fun i => f (d i)) * star (V : Matrix n n ℂ) := by
  set D : Matrix n n ℂ := diagonal (fun i => (d i : ℂ)) with hD
  have hDh : D.IsHermitian := by
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    rw [isSelfAdjoint_iff]; ext p; simp [Complex.conj_ofReal]
  have key : ∀ g : ℝ → ℝ, hA.cfc g = (V : Matrix n n ℂ) * diagonal (fun i => ((g (d i) : ℝ) : ℂ))
      * star (V : Matrix n n ℂ) := by
    intro g
    rw [← hA.cfc_eq, hV, Matrix.cfc_conj_unitary hDh g V, hD,
      Matrix.cfc_diagonal d g ((Set.finite_range d).continuousOn g)]
  have split : ∀ (U : unitary (Matrix n n ℂ)) (e : n → ℝ),
      (U : Matrix n n ℂ) * diagonal (fun i => f (e i)) * star (U : Matrix n n ℂ) =
      (U : Matrix n n ℂ) * diagonal (fun i => (((f (e i)).re : ℝ) : ℂ)) * star (U : Matrix n n ℂ)
      + Complex.I • ((U : Matrix n n ℂ) * diagonal (fun i => (((f (e i)).im : ℝ) : ℂ))
          * star (U : Matrix n n ℂ)) := by
    intro U e
    rw [diagonal_split (fun i => f (e i)), Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  unfold specFun
  rw [split, split V d]
  have h1 := hA.cfc_form (fun x => (f x).re)
  have h2 := hA.cfc_form (fun x => (f x).im)
  rw [← h1, ← h2, key, key]

/-- Complex power of a positive definite matrix. -/
noncomputable def cpow {σ : Matrix n n ℂ} (hσ : σ.PosDef) (z : ℂ) : Matrix n n ℂ :=
  specFun hσ.isHermitian (fun x => (x : ℂ) ^ z)

section
variable {σ : Matrix n n ℂ} (hσ : σ.PosDef)

lemma cpow_def (z : ℂ) : cpow hσ z =
    (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((hσ.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z) *
      star (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := rfl

private lemma U_star_mul : star (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.coe_star_mul_self _

private lemma U_mul_star : (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    star (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.coe_mul_star_self _

private lemma ev_ne (i : n) : ((hσ.isHermitian.eigenvalues i : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (hσ.eigenvalues_pos i).ne'

/-- Group law. -/
theorem cpow_add (z w : ℂ) : cpow hσ z * cpow hσ w = cpow hσ (z + w) := by
  simp only [cpow_def]
  calc _ = (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => ((hσ.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z) *
        (star (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) *
        diagonal (fun i => ((hσ.isHermitian.eigenvalues i : ℝ) : ℂ) ^ w) *
        star (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [U_star_mul hσ, Matrix.mul_one, Matrix.mul_assoc _ (diagonal _) (diagonal _),
        diagonal_mul_diagonal]
      congr 3
      ext i
      rw [Complex.cpow_add _ _ (ev_ne hσ i)]

theorem cpow_zero : cpow hσ 0 = 1 := by
  simp [cpow_def, U_mul_star hσ]

theorem cpow_one : cpow hσ 1 = σ := by
  rw [cpow_def]
  simp only [Complex.cpow_one]
  exact (Matrix.IsHermitian.spectral_form hσ.isHermitian).symm

theorem cpow_conjTranspose (z : ℂ) : (cpow hσ z)ᴴ = cpow hσ (starRingEnd ℂ z) := by
  rw [cpow_def, cpow_def, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose]
  have hU : (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ =
      star (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := rfl
  have hU' : (star (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ))ᴴ =
      (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := by
    simp [star_eq_conjTranspose]
  rw [hU', Matrix.mul_assoc]
  congr 2
  congr 1
  ext i
  have hx : (0 : ℝ) < hσ.isHermitian.eigenvalues i := hσ.eigenvalues_pos i
  simp only [Pi.star_apply, star_eq_conjTranspose, RCLike.star_def]
  rw [Complex.cpow_def_of_ne_zero (ev_ne hσ i), Complex.cpow_def_of_ne_zero (ev_ne hσ i),
    ← Complex.ofReal_log hx.le]
  rw [← Complex.exp_conj]
  simp [Complex.conj_ofReal]

/-- Agreement with the real power `CFC.rpow`. -/
theorem cpow_ofReal (r : ℝ) : cpow hσ (r : ℂ) = σ ^ r := by
  rw [CFC.rpow_eq_cfc_real hσ.posSemidef.nonneg, hσ.isHermitian.cfc_eq,
    hσ.isHermitian.cfc_form, cpow_def]
  congr 3
  ext i
  rw [← Complex.ofReal_cpow (hσ.eigenvalues_pos i).le]

/-- The complex half-power is the positive square root. -/
theorem cpow_half_eq_sqrt : cpow hσ ((1 / 2 : ℝ) : ℂ) = CFC.sqrt σ := by
  rw [cpow_ofReal, CFC.sqrt_eq_rpow]

theorem cpow_half_mul_self : cpow hσ ((1 / 2 : ℝ) : ℂ) * cpow hσ ((1 / 2 : ℝ) : ℂ) = σ := by
  rw [cpow_add, ← Complex.ofReal_add]
  norm_num
  exact cpow_one hσ

/-- `σ^{r}` is positive definite. -/
theorem cpow_ofReal_posDef (r : ℝ) : (cpow hσ (r : ℂ)).PosDef := by
  rw [cpow_def]
  have hd : (diagonal (fun i => ((hσ.isHermitian.eigenvalues i : ℝ) : ℂ) ^ (r : ℂ))).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    rw [← Complex.ofReal_cpow (hσ.eigenvalues_pos i).le]
    exact_mod_cast Real.rpow_pos_of_pos (hσ.eigenvalues_pos i) r
  have := hd.mul_mul_conjTranspose_same
    (B := (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) (by
      intro x y hxy
      have h1 : x ᵥ* ((hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
          star (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) =
          y ᵥ* ((hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
          star (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) := by
        rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
        congr 1
      rwa [U_mul_star hσ, Matrix.vecMul_one, Matrix.vecMul_one] at h1)
  simpa [star_eq_conjTranspose] using this

theorem cpow_mul_I_mem_unitary (t : ℝ) :
    cpow hσ ((t : ℂ) * Complex.I) ∈ unitary (Matrix n n ℂ) := by
  have hc : starRingEnd ℂ ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
    simp [Complex.conj_ofReal]
  have h1 : star (cpow hσ ((t : ℂ) * Complex.I)) * cpow hσ ((t : ℂ) * Complex.I) = 1 := by
    rw [star_eq_conjTranspose, cpow_conjTranspose, hc, cpow_add]
    simp [cpow_zero]
  have h2 : cpow hσ ((t : ℂ) * Complex.I) * star (cpow hσ ((t : ℂ) * Complex.I)) = 1 := by
    rw [star_eq_conjTranspose, cpow_conjTranspose, hc, cpow_add]
    simp [cpow_zero]
  exact ⟨h1, h2⟩

/-- For purely imaginary exponents the operator (L2) norm is `1`. -/
theorem norm_cpow_of_re_eq_zero [Nonempty n] (z : ℂ) (hz : z.re = 0) :
    ‖cpow hσ z‖ = 1 := by
  have : z = ((z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hz]
  rw [this]
  exact CStarRing.norm_of_mem_unitary (cpow_mul_I_mem_unitary hσ z.im)

/-- Entire dependence on `z`: `cpow = ∑ₖ λₖ^z • Pₖ`. -/
lemma cpow_eq_sum (z : ℂ) : cpow hσ z = ∑ k : n,
    (((hσ.isHermitian.eigenvalues k : ℝ) : ℂ) ^ z) •
      ((hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * diagonal (Pi.single k (1 : ℂ)) *
        star (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) := by
  rw [cpow_def]
  have : diagonal (fun i => ((hσ.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z) =
      ∑ k : n, (((hσ.isHermitian.eigenvalues k : ℝ) : ℂ) ^ z) •
        diagonal (Pi.single k (1 : ℂ)) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, Pi.single_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [this, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem differentiable_cpow : Differentiable ℂ (fun z => cpow hσ z) := by
  have : (fun z => cpow hσ z) = fun z => ∑ k : n,
    (((hσ.isHermitian.eigenvalues k : ℝ) : ℂ) ^ z) •
      ((hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * diagonal (Pi.single k (1 : ℂ)) *
        star (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) := funext (cpow_eq_sum hσ)
  rw [this]
  refine Differentiable.fun_sum fun k _ => ?_
  exact (Differentiable.const_cpow differentiable_id (Or.inl (ev_ne hσ k))).smul_const _

theorem continuous_cpow : Continuous (fun z => cpow hσ z) :=
  (differentiable_cpow hσ).continuous

/-- Norm bound on `0 ≤ re z ≤ 1` (L2 operator norm): if all eigenvalues are `≤ M`,
then `‖cpow z‖ ≤ max 1 M`. -/
theorem norm_cpow_le_of_re_mem_Icc (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) (M : ℝ)
    (hM : ∀ i, hσ.isHermitian.eigenvalues i ≤ M) : ‖cpow hσ z‖ ≤ max 1 M := by
  rw [cpow_def]
  set U := hσ.isHermitian.eigenvectorUnitary with hUdef
  have e1 : ‖(U : Matrix n n ℂ) * diagonal (fun i => ((hσ.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z)
      * star (U : Matrix n n ℂ)‖ = ‖diagonal (fun i => ((hσ.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z)‖ := by
    have := CStarRing.norm_mul_coe_unitary
      ((U : Matrix n n ℂ) * diagonal (fun i => ((hσ.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z)) (star U)
    rw [Unitary.coe_star] at this
    rw [this, CStarRing.norm_coe_unitary_mul]
  rw [e1, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))).2 fun i => ?_
  have hx : (0 : ℝ) < hσ.isHermitian.eigenvalues i := hσ.eigenvalues_pos i
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  rcases le_total (hσ.isHermitian.eigenvalues i) 1 with h | h
  · exact (Real.rpow_le_one hx.le h h0).trans (le_max_left _ _)
  · exact ((Real.rpow_le_rpow_of_exponent_le h h1).trans_eq (Real.rpow_one _)).trans
      ((hM i).trans (le_max_right _ _))

end

section Kronecker

variable {σ : Matrix n n ℂ} {τ : Matrix m m ℂ}

/-- Basis independence: any unitary diagonalization with positive diagonal computes `cpow`. -/
theorem cpow_eq_of_conj (hσ : σ.PosDef) (V : unitary (Matrix n n ℂ)) (d : n → ℝ)
    (hV : σ = (V : Matrix n n ℂ) * diagonal (fun i => (d i : ℂ)) * star (V : Matrix n n ℂ))
    (z : ℂ) : cpow hσ z = (V : Matrix n n ℂ) * diagonal (fun i => ((d i : ℝ) : ℂ) ^ z) *
      star (V : Matrix n n ℂ) :=
  specFun_eq_of_conj hσ.isHermitian V d hV _

/-- `cpow` of the identity is the identity. -/
theorem cpow_one_matrix (h : (1 : Matrix n n ℂ).PosDef) (z : ℂ) : cpow h z = 1 := by
  rw [cpow_eq_of_conj h 1 (fun _ => 1) (by simp) z]
  simp

/-- `(σ ⊗ τ)^z = σ^z ⊗ τ^z`. -/
theorem cpow_kronecker (hσ : σ.PosDef) (hτ : τ.PosDef) (h : (σ ⊗ₖ τ).PosDef) (z : ℂ) :
    cpow h z = cpow hσ z ⊗ₖ cpow hτ z := by
  set UA : Matrix n n ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) with hUA
  set UB : Matrix m m ℂ := (hτ.isHermitian.eigenvectorUnitary : Matrix m m ℂ) with hUB
  have hUmem : UA ⊗ₖ UB ∈ Matrix.unitaryGroup (n × m) ℂ :=
    Matrix.kronecker_mem_unitary hσ.isHermitian.eigenvectorUnitary.2
      hτ.isHermitian.eigenvectorUnitary.2
  have hUmem' : UA ⊗ₖ UB ∈ unitary (Matrix (n × m) (n × m) ℂ) := hUmem
  have hstar : star (UA ⊗ₖ UB) = star UA ⊗ₖ star UB := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
  have hconj : σ ⊗ₖ τ = (UA ⊗ₖ UB) *
      diagonal (fun p : n × m => ((hσ.isHermitian.eigenvalues p.1 *
        hτ.isHermitian.eigenvalues p.2 : ℝ) : ℂ)) * star (UA ⊗ₖ UB) := by
    have hAeq := IsHermitian.spectral_form hσ.isHermitian
    have hBeq := IsHermitian.spectral_form hτ.isHermitian
    conv_lhs => rw [hAeq, hBeq]
    rw [hstar, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
      Matrix.kroneckerMap_diagonal_diagonal _ (by intro x; simp) (by intro x; simp)]
    congr 2
    ext p
    push_cast
    rfl
  rw [cpow_eq_of_conj h ⟨UA ⊗ₖ UB, hUmem'⟩ _ hconj z]
  simp only
  rw [hstar, cpow_def, cpow_def, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
    Matrix.kroneckerMap_diagonal_diagonal _ (by intro x; simp) (by intro x; simp)]
  congr 3
  ext p
  push_cast
  exact Complex.mul_cpow_ofReal_nonneg (hσ.eigenvalues_pos p.1).le
    (hτ.eigenvalues_pos p.2).le z

/-- `(1 ⊗ σ)^z = 1 ⊗ σ^z`. -/
theorem cpow_one_kronecker (hσ : σ.PosDef) (h : ((1 : Matrix m m ℂ) ⊗ₖ σ).PosDef) (z : ℂ) :
    cpow h z = (1 : Matrix m m ℂ) ⊗ₖ cpow hσ z := by
  rw [cpow_kronecker Matrix.PosDef.one hσ h, cpow_one_matrix Matrix.PosDef.one]

/-- `(σ ⊗ 1)^z = σ^z ⊗ 1`. -/
theorem cpow_kronecker_one (hσ : σ.PosDef) (h : (σ ⊗ₖ (1 : Matrix m m ℂ)).PosDef) (z : ℂ) :
    cpow h z = cpow hσ z ⊗ₖ (1 : Matrix m m ℂ) := by
  rw [cpow_kronecker hσ Matrix.PosDef.one h, cpow_one_matrix Matrix.PosDef.one]

end Kronecker

end ExtendibilityPaper.Recovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Recovery.cpow_add,
      ``ExtendibilityPaper.Recovery.cpow_zero,
      ``ExtendibilityPaper.Recovery.cpow_one,
      ``ExtendibilityPaper.Recovery.cpow_conjTranspose,
      ``ExtendibilityPaper.Recovery.cpow_ofReal,
      ``ExtendibilityPaper.Recovery.cpow_half_eq_sqrt,
      ``ExtendibilityPaper.Recovery.cpow_half_mul_self,
      ``ExtendibilityPaper.Recovery.cpow_ofReal_posDef,
      ``ExtendibilityPaper.Recovery.cpow_mul_I_mem_unitary,
      ``ExtendibilityPaper.Recovery.norm_cpow_of_re_eq_zero,
      ``ExtendibilityPaper.Recovery.differentiable_cpow,
      ``ExtendibilityPaper.Recovery.continuous_cpow,
      ``ExtendibilityPaper.Recovery.norm_cpow_le_of_re_mem_Icc,
      ``ExtendibilityPaper.Recovery.cpow_eq_of_conj,
      ``ExtendibilityPaper.Recovery.cpow_kronecker,
      ``ExtendibilityPaper.Recovery.cpow_one_kronecker,
      ``ExtendibilityPaper.Recovery.cpow_kronecker_one] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
