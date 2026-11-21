import QICLean.Analysis.TraceNormFrobenius
import QICLean.Analysis.MatrixSqrt
import QICLean.Analysis.CfcConjugation

/-!
# Fidelity and Schatten norms

Ingredients for the Fawzi–Renner / Junge–Renner–Sutter–Wilde–Winter recovery theorem.

* `fidelity ρ σ = ‖√ρ √σ‖₁` with the total CFC square root; symmetry, nonnegativity,
  `F(ρ,ρ) = tr ρ`, the bound `F(ρ,σ) ≤ √tr ρ √tr σ` (hence `≤ 1` for density matrices, via
  Hilbert–Schmidt Cauchy–Schwarz and the variational formula for the trace norm), and
  unitary invariance.
* `schattenNorm p A = (tr (A†A)^{p/2})^{1/p}`; eigenvalue formula, `p = 1` is the trace norm,
  `p = 2` is the Frobenius norm, two-sided unitary invariance.

Not yet proved: Hölder's inequality and the triangle inequality for Schatten `p`-norms.
-/

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder MatrixOrder

noncomputable section

namespace ExtendibilityPaper.Recovery

open Matrix

variable {D : ℕ}

/-- Uhlmann fidelity (root fidelity) `F(ρ, σ) = ‖√ρ √σ‖₁`, on `D × D` complex matrices,
using the total functional-calculus square root. -/
def fidelity (ρ σ : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  traceNorm (CFC.sqrt ρ * CFC.sqrt σ)

/-- The trace norm is invariant under the adjoint. -/
theorem traceNorm_conjTranspose (A : Matrix (Fin D) (Fin D) ℂ) :
    traceNorm Aᴴ = traceNorm A := by
  have key : ∀ B : Matrix (Fin D) (Fin D) ℂ, traceNorm Bᴴ ≤ traceNorm B := by
    intro B
    obtain ⟨U, hU, hEq⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq Bᴴ
    have hUs : star U ∈ unitaryGroup (Fin D) ℂ := Unitary.star_mem hU
    have h1 := norm_trace_conjTranspose_mul_unitary_le B hUs
    have h2 : (Bᴴ * star U).trace = star (B * U).trace := by
      rw [star_eq_conjTranspose, ← Matrix.trace_conjTranspose, conjTranspose_mul]
      exact Matrix.trace_mul_comm _ _
    have h3 : ‖(B * U).trace‖ = traceNorm Bᴴ := by
      rw [conjTranspose_conjTranspose] at hEq
      rw [hEq, Complex.norm_of_nonneg (traceNorm_nonneg _)]
    rw [← h3]
    have : ‖(Bᴴ * star U).trace‖ = ‖(B * U).trace‖ := by rw [h2]; exact norm_star _
    rw [← this]; exact h1
  exact le_antisymm (key A) (by simpa using key Aᴴ)

/-- The fidelity is symmetric. -/
theorem fidelity_symm (ρ σ : Matrix (Fin D) (Fin D) ℂ) : fidelity ρ σ = fidelity σ ρ := by
  unfold fidelity
  rw [← traceNorm_conjTranspose, conjTranspose_mul, conjTranspose_cfc_sqrt,
    conjTranspose_cfc_sqrt]

/-- The fidelity is nonnegative. -/
theorem fidelity_nonneg (ρ σ : Matrix (Fin D) (Fin D) ℂ) : 0 ≤ fidelity ρ σ :=
  traceNorm_nonneg _

/-- `F(ρ, ρ) = tr ρ` for positive semidefinite `ρ` (so `= 1` for density matrices). -/
theorem fidelity_self {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef) :
    fidelity ρ ρ = (ρ.trace).re := by
  unfold fidelity
  rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, traceNorm_eq_re_trace_abs,
    CFC.abs_of_nonneg ρ hρ.nonneg]

/-- Hilbert–Schmidt Cauchy–Schwarz: `|tr(P† Q)| ≤ √(tr P†P) √(tr Q†Q)`. -/
theorem norm_trace_conjTranspose_mul_le_sqrt (P Q : Matrix (Fin D) (Fin D) ℂ) :
    ‖(Pᴴ * Q).trace‖ ≤ Real.sqrt (Pᴴ * P).trace.re * Real.sqrt (Qᴴ * Q).trace.re := by
  refine (norm_trace_conjTranspose_mul_le P Q).trans ?_
  have hdiag : ∀ M : Matrix (Fin D) (Fin D) ℂ, ∀ i, 0 ≤ ((Mᴴ * M) i i).re := fun M i =>
    (Complex.nonneg_iff.mp ((posSemidef_conjTranspose_mul_self M).diag_nonneg (i := i))).1
  have := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin D))
    (f := fun i => ((Pᴴ * P) i i).re) (g := fun i => ((Qᴴ * Q) i i).re)
    (hdiag P) (hdiag Q)
  simpa [Matrix.trace, Complex.re_sum] using this

/-- General fidelity bound `F(ρ, σ) ≤ √(tr ρ) √(tr σ)` for positive semidefinite matrices. -/
theorem fidelity_le_sqrt_trace_mul {ρ σ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ ≤ Real.sqrt ρ.trace.re * Real.sqrt σ.trace.re := by
  unfold fidelity
  obtain ⟨U, hU, hEq⟩ :=
    exists_mem_unitaryGroup_trace_conjTranspose_mul_eq (CFC.sqrt ρ * CFC.sqrt σ)
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hsr : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := conjTranspose_cfc_sqrt ρ
  have hss : (CFC.sqrt σ)ᴴ = CFC.sqrt σ := conjTranspose_cfc_sqrt σ
  have htr : ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ * U).trace
      = ((CFC.sqrt ρ)ᴴ * (U * CFC.sqrt σ)).trace := by
    rw [conjTranspose_mul, hsr, hss]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hP : ((CFC.sqrt ρ)ᴴ * CFC.sqrt ρ) = ρ := by
    rw [hsr]; exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hQ : ((U * CFC.sqrt σ)ᴴ * (U * CFC.sqrt σ)) = σ := by
    rw [conjTranspose_mul, hss, ← star_eq_conjTranspose]
    calc CFC.sqrt σ * star U * (U * CFC.sqrt σ)
        = CFC.sqrt σ * (star U * U) * CFC.sqrt σ := by simp only [Matrix.mul_assoc]
      _ = σ := by rw [hUU, Matrix.mul_one]; exact CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  have h := norm_trace_conjTranspose_mul_le_sqrt (CFC.sqrt ρ) (U * CFC.sqrt σ)
  rw [hP, hQ, ← htr, hEq, Complex.norm_of_nonneg (traceNorm_nonneg _)] at h
  exact h

/-- For density matrices (positive semidefinite, trace one) the fidelity is at most one. -/
theorem fidelity_le_one {ρ σ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    fidelity ρ σ ≤ 1 := by
  simpa [hρ1, hσ1] using fidelity_le_sqrt_trace_mul hρ hσ

/-- Conjugating a positive semidefinite matrix by a unitary commutes with the square root. -/
theorem sqrt_unitary_conj {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef)
    {U : Matrix (Fin D) (Fin D) ℂ} (hU : U ∈ unitaryGroup (Fin D) ℂ) :
    CFC.sqrt (U * ρ * Uᴴ) = U * CFC.sqrt ρ * Uᴴ := by
  have hUU : Uᴴ * U = 1 := by
    have := mem_unitaryGroup_iff'.mp hU
    rwa [star_eq_conjTranspose] at this
  have hnn : (0 : Matrix (Fin D) (Fin D) ℂ) ≤ U * CFC.sqrt ρ * Uᴴ := by
    have := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).mul_mul_conjTranspose_same U
    exact this.nonneg
  apply CFC.sqrt_unique _ hnn
  calc U * CFC.sqrt ρ * Uᴴ * (U * CFC.sqrt ρ * Uᴴ)
      = U * CFC.sqrt ρ * (Uᴴ * U) * CFC.sqrt ρ * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * ρ * Uᴴ := by
      rw [hUU, Matrix.mul_one]
      rw [Matrix.mul_assoc U, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]

/-- Unitary invariance of the fidelity. -/
theorem fidelity_unitary_conj {ρ σ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    {U : Matrix (Fin D) (Fin D) ℂ} (hU : U ∈ unitaryGroup (Fin D) ℂ) :
    fidelity (U * ρ * Uᴴ) (U * σ * Uᴴ) = fidelity ρ σ := by
  have hUU : Uᴴ * U = 1 := by
    have := mem_unitaryGroup_iff'.mp hU
    rwa [star_eq_conjTranspose] at this
  have hUs : Uᴴ ∈ unitaryGroup (Fin D) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU
  unfold fidelity
  rw [sqrt_unitary_conj hρ hU, sqrt_unitary_conj hσ hU]
  have : U * CFC.sqrt ρ * Uᴴ * (U * CFC.sqrt σ * Uᴴ)
      = U * (CFC.sqrt ρ * CFC.sqrt σ) * Uᴴ := by
    calc U * CFC.sqrt ρ * Uᴴ * (U * CFC.sqrt σ * Uᴴ)
        = U * CFC.sqrt ρ * (Uᴴ * U) * CFC.sqrt σ * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [this]
  exact traceNorm_unitary_mul_unitary hU hUs _

/-! ### Schatten `p`-norms -/

/-- The Schatten `p`-norm `‖A‖_p = (tr (A† A)^{p/2})^{1/p}`, with `(·)^{p/2}` the continuous
functional-calculus power.  It is intended for `1 ≤ p`. -/
def schattenNorm (p : ℝ) (A : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  (((Aᴴ * A) ^ (p / 2)).trace.re) ^ (1 / p)

/-- The real trace of `H ^ s` is the sum of the `s`-th powers of the eigenvalues. -/
theorem trace_rpow_re_eq_sum {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.PosSemidef) (s : ℝ) :
    (H ^ s).trace.re = ∑ i, hH.isHermitian.eigenvalues i ^ s := by
  rw [CFC.rpow_eq_cfc_real hH.nonneg, hH.isHermitian.cfc_eq]
  exact Matrix.IsHermitian.trace_cfc_eq_sum_re hH.isHermitian (fun x => x ^ s)

/-- Singular-value formula: `‖A‖_p^p`-style sum of eigenvalue powers of `A† A`. -/
theorem schattenNorm_eq_sum_eigenvalues (p : ℝ) (A : Matrix (Fin D) (Fin D) ℂ) :
    schattenNorm p A =
      (∑ i, (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i ^ (p / 2)) ^
        (1 / p) := by
  unfold schattenNorm
  rw [trace_rpow_re_eq_sum (posSemidef_conjTranspose_mul_self A)]

/-- Schatten norms are nonnegative. -/
theorem schattenNorm_nonneg (p : ℝ) (A : Matrix (Fin D) (Fin D) ℂ) : 0 ≤ schattenNorm p A := by
  rw [schattenNorm_eq_sum_eigenvalues]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg ((posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) _) _

/-- The Schatten `1`-norm is the trace norm. -/
theorem schattenNorm_one (A : Matrix (Fin D) (Fin D) ℂ) : schattenNorm 1 A = traceNorm A := by
  rw [schattenNorm_eq_sum_eigenvalues, traceNorm_eq_sum_sqrt_eigenvalues]
  simp only [div_one, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.sqrt_eq_rpow]

/-- The Schatten `2`-norm is the Frobenius (Hilbert–Schmidt) norm. -/
theorem schattenNorm_two (A : Matrix (Fin D) (Fin D) ℂ) : schattenNorm 2 A = ‖A‖ := by
  unfold schattenNorm
  rw [show (2 : ℝ) / 2 = 1 by norm_num, CFC.rpow_one _ (posSemidef_conjTranspose_mul_self A).nonneg,
    trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_sq (norm_nonneg _)

/-- Unitary invariance of the Schatten norm. -/
theorem schattenNorm_unitary_mul_unitary (p : ℝ) {U V : Matrix (Fin D) (Fin D) ℂ}
    (hU : U ∈ unitaryGroup (Fin D) ℂ) (hV : V ∈ unitaryGroup (Fin D) ℂ)
    (A : Matrix (Fin D) (Fin D) ℂ) : schattenNorm p (U * A * V) = schattenNorm p A := by
  have hUU : Uᴴ * U = 1 := by
    have := mem_unitaryGroup_iff'.mp hU
    rwa [star_eq_conjTranspose] at this
  have hVs : Vᴴ ∈ unitaryGroup (Fin D) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  have hVV : V * Vᴴ = 1 := by
    have := mem_unitaryGroup_iff.mp hV
    rwa [star_eq_conjTranspose] at this
  unfold schattenNorm
  have h1 : (U * A * V)ᴴ * (U * A * V) = Vᴴ * (Aᴴ * A) * V := by
    calc (U * A * V)ᴴ * (U * A * V) = Vᴴ * Aᴴ * (Uᴴ * U) * A * V := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1]
  let W : unitary (Matrix (Fin D) (Fin D) ℂ) := ⟨Vᴴ, hVs⟩
  have hW : star (W : Matrix (Fin D) (Fin D) ℂ) = V := by
    simp [W, star_eq_conjTranspose]
  have := rpow_conj_unitary (posSemidef_conjTranspose_mul_self A) (p / 2) W
  rw [hW] at this
  have e : (W : Matrix (Fin D) (Fin D) ℂ) = Vᴴ := rfl
  rw [e] at this
  rw [this, Matrix.trace_mul_cycle, hVV, Matrix.one_mul]

end ExtendibilityPaper.Recovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Recovery.fidelity_symm,
      ``ExtendibilityPaper.Recovery.fidelity_nonneg,
      ``ExtendibilityPaper.Recovery.fidelity_self,
      ``ExtendibilityPaper.Recovery.fidelity_le_one,
      ``ExtendibilityPaper.Recovery.fidelity_unitary_conj,
      ``ExtendibilityPaper.Recovery.schattenNorm_nonneg,
      ``ExtendibilityPaper.Recovery.schattenNorm_one,
      ``ExtendibilityPaper.Recovery.schattenNorm_two,
      ``ExtendibilityPaper.Recovery.schattenNorm_unitary_mul_unitary] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
