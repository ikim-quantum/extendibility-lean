import ExtendibilityPaper.Recovery.RotatedPetz
import ExtendibilityPaper.Recovery.SchattenHolder
import QICLean.Analysis.Entropy
import QICLean.Analysis.EntropyReindex
import QICLean.Algebra.TraceReindex
import QICLean.Channel.MarginalSupportAbsorption

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator


/-!
# Wilde's holomorphic family for the recoverability bound

Following M. M. Wilde, *Recoverability in quantum information theory*,
Proc. R. Soc. A **471**:20150338 (2015), for positive definite `ρ, σ` on `B × C` (with `ρ`
a density matrix) and `N = Tr_C`, define
`G(z) = ((ρ_B^{z/2} σ_B^{-z/2}) ⊗ 1) σ^{z/2} ρ^{1/2}`.

## Main results (namespace `ExtendibilityPaper.Recovery`)

* `wildeFamily`, `differentiable_wildeFamily` (entire), `continuous_wildeFamily`,
  `differentiable_wildeFamily_entry`, `exists_norm_wildeFamily_le`,
  `exists_norm_wildeFamily_entry_le` (bounded on `0 ≤ Re z ≤ 1`).
* (i) `schattenNorm_two_wildeFamily_imag`: `‖G(it)‖₂ = 1`.
* (ii) `traceNorm_wildeFamily_one_add`: `‖G(1+it)‖₁ = F(ρ, R^{-t}(ρ_B))`, with `R^t` the
  rotated Petz map (`rotatedPetz`).  (Obtained from the polar-decomposition identity
  `traceNorm_mul_sqrt_mul_conjTranspose`: `‖A √(W W†)‖₁ = ‖A W‖₁`.)
* (iii) `wilde_log_schattenNorm_lower`: for every `ε > 0`, eventually in `θ → 0⁺`,
  `log ‖G(θ)‖_{2/(1+θ)} ≥ θ (-(1/2) ΔD - ε)` with `ΔD = relEntGap ρ σ =
  D(ρ‖σ) − D(Tr_C ρ‖Tr_C σ)`.  Proved by Hölder duality against `ρ^{(1-θ)/2}`
  (`norm_wildePairing_le_schattenNorm`) and the explicit derivative of
  `θ ↦ tr(G(θ) ρ^{(1-θ)/2})` at `0` (`hasDerivAt_wildePairing_zero`), which avoids Fréchet
  derivatives of `tr H^s`.
* `neg_two_mul_log_le_relEntGap`: if `‖G(θ)‖_{2/(1+θ)} ≤ M^θ` (Riesz–Thorin) then
  `ΔD ≥ -2 log M`.

Schatten norms and fidelity live on `Matrix (Fin D) (Fin D) ℂ`, so statements about them
reindex by an equivalence `e : B × C ≃ Fin D` via `Matrix.submatrix e.symm e.symm`.
-/

namespace ExtendibilityPaper.Recovery

open Matrix

section CpowDeriv

variable {n : Type*} [Fintype n] [DecidableEq n] {τ : Matrix n n ℂ} (hτ : τ.PosDef)

/-- `cpow` as `U diag(g) U†` rewritten as a sum of rank-one-like spectral pieces. -/
private lemma spec_sum (g : n → ℂ) :
    (hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * diagonal g *
      star (hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = ∑ k : n, g k •
      ((hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * diagonal (Pi.single k (1 : ℂ)) *
        star (hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) := by
  have : diagonal g = ∑ k : n, g k • diagonal (Pi.single k (1 : ℂ)) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, Pi.single_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [this, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Derivative of the complex power in the exponent: `d/dz τ^z = τ^z log τ`. -/
theorem hasDerivAt_cpow (z0 : ℂ) :
    HasDerivAt (fun z => cpow hτ z) (cpow hτ z0 * CFC.log τ) z0 := by
  have hf : (fun z => cpow hτ z) = fun z => ∑ k : n,
      (((hτ.isHermitian.eigenvalues k : ℝ) : ℂ) ^ z) •
      ((hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * diagonal (Pi.single k (1 : ℂ)) *
        star (hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) := funext (cpow_eq_sum hτ)
  have hev : ∀ k, ((hτ.isHermitian.eigenvalues k : ℝ) : ℂ) ≠ 0 := fun k => by
    exact_mod_cast (hτ.eigenvalues_pos k).ne'
  have hk : ∀ k ∈ (Finset.univ : Finset n), HasDerivAt (fun z : ℂ =>
      (((hτ.isHermitian.eigenvalues k : ℝ) : ℂ) ^ z) •
      ((hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * diagonal (Pi.single k (1 : ℂ)) *
        star (hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)))
      ((((hτ.isHermitian.eigenvalues k : ℝ) : ℂ) ^ z0 *
        Complex.log ((hτ.isHermitian.eigenvalues k : ℝ) : ℂ) * 1) •
      ((hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * diagonal (Pi.single k (1 : ℂ)) *
        star (hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ))) z0 := fun k _ =>
    ((hasDerivAt_id z0).const_cpow (Or.inl (hev k))).smul_const _
  rw [hf]
  convert HasDerivAt.fun_sum hk using 1
  rw [← spec_sum hτ (fun i => ((hτ.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z0 *
    Complex.log ((hτ.isHermitian.eigenvalues i : ℝ) : ℂ) * 1)]
  have hlog : CFC.log τ = hτ.isHermitian.cfc Real.log := by
    rw [CFC.log, hτ.isHermitian.cfc_eq]
  rw [hlog, hτ.isHermitian.cfc_form, cpow_def]
  have hUU : star (hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      (hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self _
  calc _ = (hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => ((hτ.isHermitian.eigenvalues i : ℝ) : ℂ) ^ z0) *
        (star (hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        (hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) *
        diagonal (fun i => (((Real.log (hτ.isHermitian.eigenvalues i)) : ℝ) : ℂ)) *
        star (hτ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hUU, Matrix.mul_one, Matrix.mul_assoc _ (diagonal _) (diagonal _),
        diagonal_mul_diagonal]
      congr 3
      ext i
      rw [mul_one, Complex.ofReal_log (hτ.eigenvalues_pos i).le]

/-- Derivative of an affine reparametrization of the exponent. -/
theorem hasDerivAt_cpow_affine (a b z0 : ℂ) :
    HasDerivAt (fun z => cpow hτ (a * z + b)) (a • (cpow hτ (a * z0 + b) * CFC.log τ)) z0 := by
  have h1 : HasDerivAt (fun z : ℂ => a * z + b) a z0 := by
    simpa using ((hasDerivAt_id z0).const_mul a).add_const b
  have := (hasDerivAt_cpow hτ (a * z0 + b)).scomp z0 h1
  exact this

/-- Derivative of the trace of a differentiable matrix-valued function. -/
theorem hasDerivAt_trace {F : ℂ → Matrix n n ℂ} {F' : Matrix n n ℂ} {z0 : ℂ}
    (h : HasDerivAt F F' z0) : HasDerivAt (fun z => (F z).trace) F'.trace z0 := by
  let T : Matrix n n ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)
  have := T.hasFDerivAt.comp_hasDerivAt z0 h
  exact this

end CpowDeriv

section Bounds

variable {n : Type*} [Fintype n] [DecidableEq n] {τ : Matrix n n ℂ} (hτ : τ.PosDef)

/-- Locally uniform bound for `cpow hτ (c z)` on the strip `0 ≤ Re z ≤ 1`. -/
theorem exists_norm_cpow_le (c : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖cpow hτ ((c : ℂ) * z)‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := min 0 c) (b := max 0 c)).exists_bound_of_continuousOn
    (f := fun x : ℝ => cpow hτ (x : ℂ))
    ((continuous_cpow hτ).comp Complex.continuous_ofReal).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun z h0 h1 => (?_ : _ ≤ K).trans (le_max_left _ _)⟩
  have hmem : c * z.re ∈ Set.Icc (min 0 c) (max 0 c) := by
    rcases le_total 0 c with hc | hc
    · rw [min_eq_left hc, max_eq_right hc]; exact ⟨by positivity, by nlinarith⟩
    · rw [min_eq_right hc, max_eq_left hc]; exact ⟨by nlinarith, by nlinarith⟩
  have hsplit : cpow hτ ((c : ℂ) * z) = cpow hτ ((c * z.re : ℝ) : ℂ) *
      cpow hτ (((c * z.im : ℝ) : ℂ) * Complex.I) := by
    rw [cpow_add]; congr 1; apply Complex.ext <;> simp
  rw [hsplit]
  refine (norm_mul_le _ _).trans ?_
  have hu : ‖cpow hτ (((c * z.im : ℝ) : ℂ) * Complex.I)‖ ≤ 1 :=
    by
    rcases isEmpty_or_nonempty n with hn | hn
    · have : Subsingleton (Matrix n n ℂ) := inferInstance
      rw [norm_eq_zero.mpr (Subsingleton.elim _ _)]; exact zero_le_one
    · exact (norm_cpow_of_re_eq_zero hτ _ (by simp)).le
  calc _ ≤ ‖cpow hτ ((c * z.re : ℝ) : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    _ ≤ K := by rw [mul_one]; exact hK _ hmem

end Bounds

section Family

variable {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Nonempty C]
  {ρ σ : Matrix (B × C) (B × C) ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)

/-- Wilde's holomorphic family
`G(z) = ((ρ_B^{z/2} σ_B^{-z/2}) ⊗ 1) σ^{z/2} ρ^{1/2}`. -/
noncomputable def wildeFamily (z : ℂ) : Matrix (B × C) (B × C) ℂ :=
  ((cpow hρ.partialTraceRight (z / 2) * cpow hσ.partialTraceRight (-(z / 2))) ⊗ₖ
      (1 : Matrix C C ℂ)) * cpow hσ (z / 2) * cpow hρ ((1 / 2 : ℝ) : ℂ)

/-- The test pairing `tr (G(z) ρ^{(1-z)/2})`, used for Hölder lower bounds. -/
noncomputable def wildePairing (z : ℂ) : ℂ :=
  (wildeFamily hρ hσ z * cpow hρ ((1 - z) / 2)).trace

theorem wildePairing_eq (z : ℂ) : wildePairing hρ hσ z =
    (leftKroneckerEmbed (n := C) (cpow hρ.partialTraceRight (z / 2) *
        cpow hσ.partialTraceRight (-(z / 2))) * cpow hσ (z / 2) * cpow hρ (1 - z / 2)).trace := by
  unfold wildePairing wildeFamily
  rw [Matrix.mul_assoc _ (cpow hρ _), cpow_add]
  have : ((1 / 2 : ℝ) : ℂ) + (1 - z) / 2 = 1 - z / 2 := by push_cast; ring
  rw [this]
  rfl

theorem wildePairing_zero : wildePairing hρ hσ 0 = ρ.trace := by
  rw [wildePairing_eq]
  simp [cpow_zero, cpow_one]

/-- The `z`-derivative of the pairing at `z = 0`. -/
theorem hasDerivAt_wildePairing_zero : HasDerivAt (wildePairing hρ hσ)
    ((1 / 2 : ℂ) * (partialTraceRight ρ * CFC.log (partialTraceRight ρ)).trace
      - (1 / 2 : ℂ) * (partialTraceRight ρ * CFC.log (partialTraceRight σ)).trace
      + (1 / 2 : ℂ) * (ρ * CFC.log σ).trace
      - (1 / 2 : ℂ) * (ρ * CFC.log ρ).trace) 0 := by
  have hρB := hρ.partialTraceRight
  have hσB := hσ.partialTraceRight
  have hP : HasDerivAt (fun z : ℂ => cpow hρB (z / 2))
      ((1 / 2 : ℂ) • (1 * CFC.log (partialTraceRight ρ))) 0 := by
    have := hasDerivAt_cpow_affine hρB (1 / 2) 0 0
    simpa [div_eq_mul_inv, mul_comm, cpow_zero] using this
  have hQ : HasDerivAt (fun z : ℂ => cpow hσB (-(z / 2)))
      ((-(1 / 2) : ℂ) • (1 * CFC.log (partialTraceRight σ))) 0 := by
    have := hasDerivAt_cpow_affine hσB (-(1 / 2)) 0 0
    simpa [div_eq_mul_inv, mul_comm, cpow_zero] using this
  have hS : HasDerivAt (fun z : ℂ => cpow hσ (z / 2))
      ((1 / 2 : ℂ) • (1 * CFC.log σ)) 0 := by
    have := hasDerivAt_cpow_affine hσ (1 / 2) 0 0
    simpa [div_eq_mul_inv, mul_comm, cpow_zero] using this
  have hT : HasDerivAt (fun z : ℂ => cpow hρ (1 - z / 2))
      ((-(1 / 2) : ℂ) • (ρ * CFC.log ρ)) 0 := by
    have := hasDerivAt_cpow_affine hρ (-(1 / 2)) 1 0
    simpa [div_eq_mul_inv, sub_eq_add_neg, add_comm, mul_comm, cpow_one] using this
  let L : Matrix B B ℂ →L[ℂ] Matrix (B × C) (B × C) ℂ :=
    LinearMap.toContinuousLinearMap
      ((leftKroneckerEmbed (m := B) (n := C) : Matrix B B ℂ →ₐ[ℂ] _).toLinearMap)
  have hK := L.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hP.mul hQ)
  have hmain := hasDerivAt_trace (((hK.mul hS).mul hT))
  have hfun : wildePairing hρ hσ = fun z => ((L (cpow hρB (z / 2) * cpow hσB (-(z / 2)))) *
      cpow hσ (z / 2) * cpow hρ (1 - z / 2)).trace := by
    funext z; rw [wildePairing_eq]; rfl
  rw [hfun]
  refine hmain.congr_deriv ?_
  have hL : ∀ X, L X = leftKroneckerEmbed (n := C) X := fun X => rfl
  simp only [Pi.mul_apply, Function.comp_apply, zero_div, neg_zero, cpow_zero, mul_one, one_mul,
    hL, map_one, map_add, map_smul, cpow_one, Matrix.add_mul, sub_zero, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_leftKroneckerEmbed_mul, Matrix.trace_leftKroneckerEmbed_mul,
    Matrix.trace_mul_comm (CFC.log (partialTraceRight ρ)),
    Matrix.trace_mul_comm (CFC.log (partialTraceRight σ)), Matrix.trace_mul_comm (CFC.log σ)]
  ring

end Family

section Analytic

variable {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Nonempty C]
  {ρ σ : Matrix (B × C) (B × C) ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)

/-- `X ↦ X ⊗ 1` as a continuous linear map. -/
noncomputable def kronOneCLM : Matrix B B ℂ →L[ℂ] Matrix (B × C) (B × C) ℂ :=
  LinearMap.toContinuousLinearMap
    ((leftKroneckerEmbed (m := B) (n := C) : Matrix B B ℂ →ₐ[ℂ] _).toLinearMap)

omit [Nonempty C] in
lemma kronOneCLM_apply (X : Matrix B B ℂ) : kronOneCLM (C := C) X = X ⊗ₖ (1 : Matrix C C ℂ) := rfl

/-- **Holomorphy**: `z ↦ G(z)` is entire (operator-norm topology on `(B × C)`-matrices). -/
theorem differentiable_wildeFamily : Differentiable ℂ (wildeFamily hρ hσ) := by
  have hρB := hρ.partialTraceRight
  have hσB := hσ.partialTraceRight
  have hP : Differentiable ℂ fun z : ℂ => cpow hρB (z / 2) :=
    (differentiable_cpow hρB).comp (differentiable_id.div_const 2)
  have hQ : Differentiable ℂ fun z : ℂ => cpow hσB (-(z / 2)) :=
    (differentiable_cpow hσB).comp ((differentiable_id.div_const 2).neg)
  have hS : Differentiable ℂ fun z : ℂ => cpow hσ (z / 2) :=
    (differentiable_cpow hσ).comp (differentiable_id.div_const 2)
  have : wildeFamily hρ hσ = fun z => kronOneCLM (C := C) (cpow hρB (z / 2) *
      cpow hσB (-(z / 2))) * cpow hσ (z / 2) * cpow hρ ((1 / 2 : ℝ) : ℂ) := rfl
  rw [this]
  exact (((kronOneCLM (C := C)).differentiable.comp (hP.mul hQ)).mul hS).mul_const _

theorem continuous_wildeFamily : Continuous (wildeFamily hρ hσ) :=
  (differentiable_wildeFamily hρ hσ).continuous

/-- Entrywise holomorphy (independent of the choice of matrix norm); the entry `(i, j)` of
the reindexed family is the entry `(e.symm i, e.symm j)`. -/
theorem differentiable_wildeFamily_entry (i j : B × C) :
    Differentiable ℂ fun z => wildeFamily hρ hσ z i j := by
  let T : Matrix (B × C) (B × C) ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.proj j : ((B × C) → ℂ) →ₗ[ℂ] ℂ) ∘ₗ (LinearMap.proj i))
  exact T.differentiable.comp (differentiable_wildeFamily hρ hσ)

/-- **Boundedness on the closed strip** `0 ≤ Re z ≤ 1`. -/
theorem exists_norm_wildeFamily_le :
    ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖wildeFamily hρ hσ z‖ ≤ K := by
  have hρB := hρ.partialTraceRight
  have hσB := hσ.partialTraceRight
  obtain ⟨KP, hKP0, hKP⟩ := exists_norm_cpow_le hρB (1 / 2)
  obtain ⟨KQ, hKQ0, hKQ⟩ := exists_norm_cpow_le hσB (-(1 / 2))
  obtain ⟨KS, hKS0, hKS⟩ := exists_norm_cpow_le hσ (1 / 2)
  refine ⟨‖(kronOneCLM (B := B) (C := C))‖ * (KP * KQ) * KS *
    ‖cpow hρ ((1 / 2 : ℝ) : ℂ)‖, fun z h0 h1 => ?_⟩
  have e1 : z / 2 = (((1 / 2 : ℝ)) : ℂ) * z := by push_cast; ring
  have e2 : -(z / 2) = (((-(1 / 2) : ℝ)) : ℂ) * z := by push_cast; ring
  have hP := hKP z h0 h1
  have hQ := hKQ z h0 h1
  have hS := hKS z h0 h1
  rw [← e1] at hP hS
  rw [← e2] at hQ
  unfold wildeFamily
  rw [← kronOneCLM_apply]
  have hX : ‖cpow hρB (z / 2) * cpow hσB (-(z / 2))‖ ≤ KP * KQ :=
    (norm_mul_le _ _).trans (mul_le_mul hP hQ (norm_nonneg _) hKP0)
  have hL1 := (kronOneCLM (B := B) (C := C)).le_opNorm
    (cpow hρB (z / 2) * cpow hσB (-(z / 2)))
  have hL : ‖kronOneCLM (C := C) (cpow hρB (z / 2) * cpow hσB (-(z / 2)))‖ ≤
      ‖(kronOneCLM (B := B) (C := C))‖ * (KP * KQ) :=
    hL1.trans (mul_le_mul_of_nonneg_left hX (norm_nonneg (kronOneCLM (B := B) (C := C))))
  have hL0 : 0 ≤ ‖(kronOneCLM (B := B) (C := C))‖ * (KP * KQ) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg hKP0 hKQ0)
  have h2 := mul_le_mul hL hS (norm_nonneg _) hL0
  have h3 := (norm_mul_le (kronOneCLM (C := C) (cpow hρB (z / 2) * cpow hσB (-(z / 2))))
    (cpow hσ (z / 2))).trans h2
  have h4 := (norm_mul_le (kronOneCLM (C := C) (cpow hρB (z / 2) * cpow hσB (-(z / 2))) *
    cpow hσ (z / 2)) (cpow hρ ((1 / 2 : ℝ) : ℂ))).trans
    (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  exact h4

/-- Entrywise boundedness on the closed strip (independent of the matrix norm). -/
theorem exists_norm_wildeFamily_entry_le :
    ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ∀ i j : B × C, ‖wildeFamily hρ hσ z i j‖ ≤ K := by
  obtain ⟨K, hK⟩ := exists_norm_wildeFamily_le hρ hσ
  let T : (B × C) → (B × C) → (Matrix (B × C) (B × C) ℂ →L[ℂ] ℂ) := fun i j =>
    LinearMap.toContinuousLinearMap
      ((LinearMap.proj j : ((B × C) → ℂ) →ₗ[ℂ] ℂ) ∘ₗ (LinearMap.proj i))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 le_rfl zero_le_one)
  refine ⟨(∑ i, ∑ j, ‖T i j‖) * K, fun z h0 h1 i j => ?_⟩
  have h1' : ‖T i j (wildeFamily hρ hσ z)‖ ≤ ‖T i j‖ * ‖wildeFamily hρ hσ z‖ :=
    (T i j).le_opNorm _
  have h2 : ‖T i j‖ ≤ ∑ i, ∑ j, ‖T i j‖ :=
    (Finset.single_le_sum (f := fun j => ‖T i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖T i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  calc ‖wildeFamily hρ hσ z i j‖ = ‖T i j (wildeFamily hρ hσ z)‖ := rfl
    _ ≤ ‖T i j‖ * ‖wildeFamily hρ hσ z‖ := h1'
    _ ≤ (∑ i, ∑ j, ‖T i j‖) * K :=
      mul_le_mul h2 (hK z h0 h1) (norm_nonneg _) ((norm_nonneg _).trans h2)

end Analytic

section Reindex

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Real powers are covariant under reindexing. -/
theorem rpow_submatrix_equiv {Z : Matrix α α ℂ} (hZ : Z.PosSemidef) (s : ℝ) (e : α ≃ Fin D) :
    (Z.submatrix e.symm e.symm) ^ s = (Z ^ s).submatrix e.symm e.symm := by
  have hZ' : (Z.submatrix e.symm e.symm).PosSemidef := hZ.submatrix e.symm
  rw [CFC.rpow_eq_cfc_real hZ'.nonneg, CFC.rpow_eq_cfc_real hZ.nonneg,
    cfc_submatrix_equiv hZ.isHermitian _ e]

/-- The Schatten norm of a reindexed matrix, expressed on the original index type. -/
theorem schattenNorm_submatrix (p : ℝ) (A : Matrix α α ℂ) (e : α ≃ Fin D) :
    schattenNorm p (A.submatrix e.symm e.symm) =
      ((((Aᴴ * A) ^ (p / 2)).trace.re) ^ (1 / p)) := by
  unfold schattenNorm
  have h1 : (A.submatrix e.symm e.symm)ᴴ * A.submatrix e.symm e.symm =
      (Aᴴ * A).submatrix e.symm e.symm := by
    rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rw [h1, rpow_submatrix_equiv (posSemidef_conjTranspose_mul_self A) _ e,
    Matrix.trace_submatrix_equiv]

/-- The square root is covariant under reindexing. -/
theorem sqrt_submatrix_equiv {Z : Matrix α α ℂ} (hZ : Z.PosSemidef) (e : α ≃ Fin D) :
    CFC.sqrt (Z.submatrix e.symm e.symm) = (CFC.sqrt Z).submatrix e.symm e.symm := by
  apply CFC.sqrt_unique
  · rw [Matrix.submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self Z hZ.nonneg]
  · exact nonneg_iff_posSemidef.mpr
      ((nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Z)).submatrix e.symm)

/-- A unitary stays unitary after reindexing. -/
theorem submatrix_mem_unitaryGroup {U : Matrix α α ℂ} (hU : U ∈ unitary (Matrix α α ℂ))
    (e : α ≃ Fin D) : U.submatrix e.symm e.symm ∈ unitaryGroup (Fin D) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]
  have := Unitary.star_mul_self_of_mem hU
  rw [star_eq_conjTranspose] at this
  rw [this]
  exact Matrix.submatrix_one_equiv e.symm

end Reindex

section Polar

variable {D : ℕ}

theorem rdiag_nonneg {s : Fin D → ℝ} (hs : ∀ i, 0 ≤ s i) : (0 : Matrix (Fin D) (Fin D) ℂ) ≤ rdiag s := by
  rw [nonneg_iff_posSemidef, rdiag, posSemidef_diagonal_iff]
  intro i
  exact_mod_cast hs i

theorem sqrt_rdiag_sq {s : Fin D → ℝ} (hs : ∀ i, 0 ≤ s i) :
    CFC.sqrt (rdiag s * rdiag s) = rdiag s :=
  CFC.sqrt_unique rfl (rdiag_nonneg hs)

/-- Polar decomposition consequence: `‖A √(W W†)‖₁ = ‖A W‖₁`. -/
theorem traceNorm_mul_sqrt_mul_conjTranspose (A W : Matrix (Fin D) (Fin D) ℂ) :
    traceNorm (A * CFC.sqrt (W * Wᴴ)) = traceNorm (A * W) := by
  obtain ⟨W₁, hW₁, V₁, hV₁, s, hs, rfl⟩ := exists_svd W
  have hSh : (rdiag s)ᴴ = rdiag s := by
    rw [rdiag, diagonal_conjTranspose]
    congr 1; ext i; simp [Complex.conj_ofReal]
  have hW₁W : W₁ᴴ * W₁ = 1 := by
    have := mem_unitaryGroup_iff'.mp hW₁
    rwa [star_eq_conjTranspose] at this
  have hV₁V : V₁ * V₁ᴴ = 1 := by
    have := mem_unitaryGroup_iff.mp hV₁
    rwa [star_eq_conjTranspose] at this
  have hWW : W₁ * rdiag s * V₁ * (W₁ * rdiag s * V₁)ᴴ =
      W₁ * (rdiag s * rdiag s) * W₁ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, hSh]
    calc W₁ * rdiag s * V₁ * (V₁ᴴ * (rdiag s * W₁ᴴ))
        = W₁ * rdiag s * (V₁ * V₁ᴴ) * (rdiag s * W₁ᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV₁V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hSS : (rdiag s * rdiag s).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (rdiag s)
    rwa [hSh] at this
  rw [hWW, sqrt_unitary_conj hSS hW₁, sqrt_rdiag_sq hs]
  have h1 : A * (W₁ * rdiag s * V₁) = A * (W₁ * rdiag s * W₁ᴴ) * (W₁ * V₁) := by
    calc A * (W₁ * rdiag s * V₁) = A * (W₁ * rdiag s * (W₁ᴴ * W₁) * V₁) := by
          rw [hW₁W, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h1]
  exact (traceNorm_mul_unitary (mul_mem hW₁ hV₁) _).symm

end Polar

section Holder

variable {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Nonempty C]
  {ρ σ : Matrix (B × C) (B × C) ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) {D : ℕ}

omit [Nonempty C] in
/-- `‖ρ^{(1-θ)/2}‖_{2/(1-θ)} = 1` for a density matrix `ρ`. -/
theorem schattenNorm_dual_eq_one (hρ1 : ρ.trace = 1) (e : B × C ≃ Fin D) {θ : ℝ} (hθ : θ < 1) :
    schattenNorm (2 / (1 - θ)) ((cpow hρ ((((1 - θ) / 2 : ℝ)) : ℂ)).submatrix e.symm e.symm) = 1 := by
  rw [schattenNorm_submatrix]
  have ha : 0 < (1 - θ) / 2 := by linarith
  have hq : 0 < 2 / (1 - θ) := by apply div_pos <;> linarith
  have h1 : (cpow hρ ((((1 - θ) / 2 : ℝ)) : ℂ))ᴴ * cpow hρ ((((1 - θ) / 2 : ℝ)) : ℂ) =
      ρ ^ (1 - θ) := by
    rw [cpow_conjTranspose, Complex.conj_ofReal, cpow_add, ← Complex.ofReal_add,
      cpow_ofReal]
    congr 1; ring
  rw [h1, CFC.rpow_rpow_of_exponent_nonneg ρ _ _ (by linarith) (by positivity) hρ.posSemidef.nonneg]
  have : (1 - θ) * (2 / (1 - θ) / 2) = 1 := by
    have : (1 - θ) ≠ 0 := by linarith
    field_simp
  rw [this, CFC.rpow_one ρ hρ.posSemidef.nonneg, hρ1]
  simp

/-- Hölder lower bound: `|tr(G(θ) ρ^{(1-θ)/2})| ≤ ‖G(θ)‖_{2/(1+θ)}` for `0 < θ < 1`. -/
theorem norm_wildePairing_le_schattenNorm (hρ1 : ρ.trace = 1) (e : B × C ≃ Fin D)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ‖wildePairing hρ hσ (θ : ℂ)‖ ≤
      schattenNorm (2 / (1 + θ)) ((wildeFamily hρ hσ (θ : ℂ)).submatrix e.symm e.symm) := by
  have hpq : (2 / (1 + θ)).HolderConjugate (2 / (1 - θ)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · field_simp; ring
  have := norm_trace_mul_le_schattenNorm_mul hpq
    ((wildeFamily hρ hσ (θ : ℂ)).submatrix e.symm e.symm)
    ((cpow hρ ((((1 - θ) / 2 : ℝ)) : ℂ)).submatrix e.symm e.symm)
  rw [schattenNorm_dual_eq_one hρ hρ1 e h1, mul_one, Matrix.submatrix_mul_equiv,
    Matrix.trace_submatrix_equiv] at this
  have hc : ((((1 - θ) / 2 : ℝ)) : ℂ) = (1 - (θ : ℂ)) / 2 := by push_cast; ring
  rw [hc] at this
  exact this

/-- The data-processing gap `D(ρ‖σ) − D(Tr_C ρ‖Tr_C σ)`. -/
noncomputable def relEntGap (ρ σ : Matrix (B × C) (B × C) ℂ) : ℝ :=
  quantumRelativeEntropy ρ σ -
    quantumRelativeEntropy (partialTraceRight ρ) (partialTraceRight σ)

/-- The real derivative of the pairing at `0` is `-(1/2)` times the entropy gap. -/
theorem hasDerivAt_re_wildePairing :
    HasDerivAt (fun θ : ℝ => (wildePairing hρ hσ (θ : ℂ)).re) (-(1 / 2) * relEntGap ρ σ) 0 := by
  have h := hasDerivAt_wildePairing_zero hρ hσ
  have := HasDerivAt.real_of_complex (z := (0 : ℝ)) (e := wildePairing hρ hσ)
    (by simpa using h)
  refine this.congr_deriv ?_
  rw [relEntGap, quantumRelativeEntropy_eq_trace_mul_log_sub,
    quantumRelativeEntropy_eq_trace_mul_log_sub]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re]
  norm_num
  ring

/-- **Lower bound on the logarithmic Schatten norm** (Wilde's derivative lemma, one-sided
form): for every `ε > 0` there is `θ₀ > 0` such that for `0 < θ < θ₀`,
`log ‖G(θ)‖_{2/(1+θ)} ≥ θ (-(1/2) ΔD - ε)`, where `ΔD = D(ρ‖σ) − D(Tr_C ρ‖Tr_C σ)`.
The norm is taken of `G(θ)` reindexed by `e : B × C ≃ Fin D`. -/
theorem wilde_log_schattenNorm_lower (hρ1 : ρ.trace = 1) (e : B × C ≃ Fin D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ < θ₀ →
      0 < schattenNorm (2 / (1 + θ)) ((wildeFamily hρ hσ (θ : ℂ)).submatrix e.symm e.symm) ∧
      θ * (-(1 / 2) * relEntGap ρ σ - ε) ≤
        Real.log (schattenNorm (2 / (1 + θ))
          ((wildeFamily hρ hσ (θ : ℂ)).submatrix e.symm e.symm)) := by
  have hd := hasDerivAt_re_wildePairing hρ hσ
  have h0 : (wildePairing hρ hσ ((0 : ℝ) : ℂ)).re = 1 := by
    rw [Complex.ofReal_zero, wildePairing_zero, hρ1]; simp
  have hlog := hd.log (by rw [h0]; norm_num)
  rw [h0, div_one] at hlog
  have hlo := (hasDerivAt_iff_isLittleO.mp hlog).def hε
  have hpos : ∀ᶠ θ : ℝ in nhds 0, 0 < (wildePairing hρ hσ (θ : ℂ)).re := by
    have := hd.continuousAt.eventually (lt_mem_nhds (a := (0 : ℝ))
      (b := (wildePairing hρ hσ ((0 : ℝ) : ℂ)).re) (by rw [h0]; norm_num))
    exact this
  have hlt : ∀ᶠ θ : ℝ in nhds 0, θ < 1 := Iio_mem_nhds (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hlo.and (hpos.and hlt))
  refine ⟨δ, hδ, fun θ hθ0 hθδ => ?_⟩
  have hdist : dist θ 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hθ0]; exact hθδ
  obtain ⟨h1, h2, h3⟩ := hball hdist
  rw [h0, Real.log_one, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hθ0, smul_eq_mul] at h1
  have h4 := (abs_le.mp h1).1
  have h5 : (wildePairing hρ hσ (θ : ℂ)).re ≤ schattenNorm (2 / (1 + θ))
      ((wildeFamily hρ hσ (θ : ℂ)).submatrix e.symm e.symm) :=
    (Complex.re_le_norm _).trans (norm_wildePairing_le_schattenNorm hρ hσ hρ1 e hθ0 h3)
  have h6 := Real.log_le_log h2 h5
  exact ⟨h2.trans_le h5, by nlinarith⟩

/-- **Consequence of interpolation** (Wilde's argument): if `‖G(θ)‖_{2/(1+θ)} ≤ M^θ` for all
`0 < θ < 1` (as supplied by Riesz–Thorin with `‖G(it)‖₂ ≤ 1`, `‖G(1+it)‖₁ ≤ M`), then
`D(ρ‖σ) − D(Tr_C ρ‖Tr_C σ) ≥ −2 log M`. -/
theorem neg_two_mul_log_le_relEntGap (hρ1 : ρ.trace = 1) (e : B × C ≃ Fin D) {M : ℝ}
    (hM : 0 < M)
    (hbound : ∀ θ : ℝ, 0 < θ → θ < 1 →
      schattenNorm (2 / (1 + θ)) ((wildeFamily hρ hσ (θ : ℂ)).submatrix e.symm e.symm) ≤ M ^ θ) :
    -2 * Real.log M ≤ relEntGap ρ σ := by
  have key : ∀ ε : ℝ, 0 < ε → -(1 / 2) * relEntGap ρ σ - ε ≤ Real.log M := by
    intro ε hε
    obtain ⟨θ₀, hθ₀, h⟩ := wilde_log_schattenNorm_lower hρ hσ hρ1 e hε
    set θ := min θ₀ 1 / 2 with hθ
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ < θ₀ := by
      have := min_le_left θ₀ 1
      linarith
    have hθ2 : θ < 1 := by
      have := min_le_right θ₀ 1
      linarith
    obtain ⟨hpos, hlow⟩ := h θ hθ0 hθ1
    have hlog := Real.log_le_log hpos (hbound θ hθ0 hθ2)
    rw [Real.log_rpow hM] at hlog
    have := hlow.trans hlog
    by_contra hcon
    push Not at hcon
    nlinarith
  have : -(1 / 2) * relEntGap ρ σ ≤ Real.log M :=
    le_of_forall_pos_le_add fun ε hε => by linarith [key ε hε]
  linarith

omit [Nonempty C] in
/-- `ρ^{1/2}` is Hermitian, so `(ρ^{1/2})† ρ^{1/2} = ρ`. -/
theorem cpow_half_conjTranspose_mul_self :
    (cpow hρ ((1 / 2 : ℝ) : ℂ))ᴴ * cpow hρ ((1 / 2 : ℝ) : ℂ) = ρ := by
  rw [cpow_conjTranspose, Complex.conj_ofReal]
  exact cpow_half_mul_self hρ

omit [Nonempty C] in
theorem cpow_mem_unitary_of_re_eq_zero {n : Type*} [Fintype n] [DecidableEq n] {τ : Matrix n n ℂ}
    (hτ : τ.PosDef) {w : ℂ} (hw : w.re = 0) : cpow hτ w ∈ unitary (Matrix n n ℂ) := by
  have : w = ((w.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [hw]
  rw [this]
  exact cpow_mul_I_mem_unitary hτ w.im

/-- **(i)** On the line `Re z = 0` the family is unitary times `ρ^{1/2}`, so
`‖G(it)‖₂ = (tr ρ)^{1/2} = 1`. -/
theorem schattenNorm_two_wildeFamily_imag (hρ1 : ρ.trace = 1) (e : B × C ≃ Fin D) (t : ℝ) :
    schattenNorm 2 ((wildeFamily hρ hσ ((t : ℂ) * Complex.I)).submatrix e.symm e.symm) = 1 := by
  rw [schattenNorm_submatrix]
  set z : ℂ := (t : ℂ) * Complex.I with hz
  have hzr : z.re = 0 := by simp [hz]
  have hP : cpow hρ.partialTraceRight (z / 2) ∈ unitary (Matrix B B ℂ) :=
    cpow_mem_unitary_of_re_eq_zero _ (by simp [hz])
  have hQ : cpow hσ.partialTraceRight (-(z / 2)) ∈ unitary (Matrix B B ℂ) :=
    cpow_mem_unitary_of_re_eq_zero _ (by simp [hz])
  have hS : cpow hσ (z / 2) ∈ unitary (Matrix (B × C) (B × C) ℂ) :=
    cpow_mem_unitary_of_re_eq_zero _ (by simp [hz])
  have hK : ((cpow hρ.partialTraceRight (z / 2) * cpow hσ.partialTraceRight (-(z / 2))) ⊗ₖ
      (1 : Matrix C C ℂ)) ∈ unitary (Matrix (B × C) (B × C) ℂ) :=
    Matrix.kronecker_mem_unitary (mul_mem hP hQ) (one_mem _)
  have hU := mul_mem hK hS
  have hG : wildeFamily hρ hσ z = (((cpow hρ.partialTraceRight (z / 2) *
      cpow hσ.partialTraceRight (-(z / 2))) ⊗ₖ (1 : Matrix C C ℂ)) * cpow hσ (z / 2)) *
      cpow hρ ((1 / 2 : ℝ) : ℂ) := rfl
  have h1 : (wildeFamily hρ hσ z)ᴴ * wildeFamily hρ hσ z = ρ := by
    rw [hG, conjTranspose_mul]
    have := Unitary.star_mul_self_of_mem hU
    rw [star_eq_conjTranspose] at this
    calc _ = (cpow hρ ((1 / 2 : ℝ) : ℂ))ᴴ * ((((cpow hρ.partialTraceRight (z / 2) *
      cpow hσ.partialTraceRight (-(z / 2))) ⊗ₖ (1 : Matrix C C ℂ)) * cpow hσ (z / 2))ᴴ *
      (((cpow hρ.partialTraceRight (z / 2) *
      cpow hσ.partialTraceRight (-(z / 2))) ⊗ₖ (1 : Matrix C C ℂ)) * cpow hσ (z / 2))) *
      cpow hρ ((1 / 2 : ℝ) : ℂ) := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [this, Matrix.mul_one]; exact cpow_half_conjTranspose_mul_self hρ
  rw [h1]
  have : (2 : ℝ) / 2 = 1 := by norm_num
  rw [this, CFC.rpow_one ρ hρ.posSemidef.nonneg, hρ1]
  simp

/-- The factor `W_t = σ^{(1+it)/2} (σ_B^{-(1+it)/2} ρ_B^{1/2} ⊗ 1)` with
`R^t(ρ_B) = W_t W_t†`. -/
noncomputable def wildeW (t : ℝ) : Matrix (B × C) (B × C) ℂ :=
  cpow hσ (rotExp t) * ((cpow hσ.partialTraceRight (-rotExp t) *
    cpow hρ.partialTraceRight ((1 / 2 : ℝ) : ℂ)) ⊗ₖ (1 : Matrix C C ℂ))

omit [Nonempty C] in
lemma rotExpBar_eq_rotExp_neg (t : ℝ) : rotExpBar t = rotExp (-t) := by
  unfold rotExpBar rotExp; push_cast; ring

/-- `R^t(ρ_B) = W_t W_t†`. -/
theorem rotatedPetz_eq_wildeW_mul (t : ℝ) :
    rotatedPetz hσ t (partialTraceRight ρ) = wildeW hρ hσ t * (wildeW hρ hσ t)ᴴ := by
  have hρB := hρ.partialTraceRight
  have hh : cpow hρB ((1 / 2 : ℝ) : ℂ) * cpow hρB ((1 / 2 : ℝ) : ℂ) = partialTraceRight ρ :=
    cpow_half_mul_self hρB
  rw [rotatedPetz_apply, wildeW, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_mul, cpow_conjTranspose, cpow_conjTranspose, cpow_conjTranspose,
    conj_neg_rotExp, conj_rotExp, Complex.conj_ofReal]
  have : cpow hσ.partialTraceRight (-rotExp t) * partialTraceRight ρ *
      cpow hσ.partialTraceRight (-rotExpBar t) =
      (cpow hσ.partialTraceRight (-rotExp t) * cpow hρB ((1 / 2 : ℝ) : ℂ)) *
      (cpow hρB ((1 / 2 : ℝ) : ℂ) * cpow hσ.partialTraceRight (-rotExpBar t)) := by
    have key : cpow hσ.partialTraceRight (-rotExp t) *
        (cpow hρB ((1 / 2 : ℝ) : ℂ) * cpow hρB ((1 / 2 : ℝ) : ℂ)) *
        cpow hσ.partialTraceRight (-rotExpBar t) =
        (cpow hσ.partialTraceRight (-rotExp t) * cpow hρB ((1 / 2 : ℝ) : ℂ)) *
      (cpow hρB ((1 / 2 : ℝ) : ℂ) * cpow hσ.partialTraceRight (-rotExpBar t)) := by
      simp only [Matrix.mul_assoc]
    rw [hh] at key
    exact key
  rw [this]
  have hk : ∀ X Y : Matrix B B ℂ, (X ⊗ₖ (1 : Matrix C C ℂ)) * (Y ⊗ₖ (1 : Matrix C C ℂ)) =
      (X * Y) ⊗ₖ (1 : Matrix C C ℂ) := by
    intro X Y; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hk' : ∀ (X Y : Matrix B B ℂ) (M : Matrix (B × C) (B × C) ℂ),
      (X ⊗ₖ (1 : Matrix C C ℂ)) * ((Y ⊗ₖ (1 : Matrix C C ℂ)) * M) =
      ((X * Y) ⊗ₖ (1 : Matrix C C ℂ)) * M := by
    intro X Y M; rw [← Matrix.mul_assoc, hk]
  simp only [hk', Matrix.mul_assoc]

omit [Nonempty C] [DecidableEq B] in
lemma kron_one_mul_kron_one (X Y : Matrix B B ℂ) :
    (X ⊗ₖ (1 : Matrix C C ℂ)) * (Y ⊗ₖ (1 : Matrix C C ℂ)) = (X * Y) ⊗ₖ (1 : Matrix C C ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Nonempty C] [DecidableEq B] in
lemma kron_one_mul_kron_one_mul (X Y : Matrix B B ℂ) (M : Matrix (B × C) (B × C) ℂ) :
    (X ⊗ₖ (1 : Matrix C C ℂ)) * ((Y ⊗ₖ (1 : Matrix C C ℂ)) * M) =
      ((X * Y) ⊗ₖ (1 : Matrix C C ℂ)) * M := by
  rw [← Matrix.mul_assoc, kron_one_mul_kron_one]

/-- The adjoint of `G(1 + it)` is `ρ^{1/2} W_{-t} (ρ_B^{-it/2} ⊗ 1)`. -/
theorem wildeFamily_one_add_conjTranspose (t : ℝ) :
    (wildeFamily hρ hσ (1 + (t : ℂ) * Complex.I))ᴴ =
      cpow hρ ((1 / 2 : ℝ) : ℂ) * wildeW hρ hσ (-t) *
        (cpow hρ.partialTraceRight ((((-(t / 2) : ℝ)) : ℂ) * Complex.I) ⊗ₖ
          (1 : Matrix C C ℂ)) := by
  have hz : (1 + (t : ℂ) * Complex.I) / 2 = rotExp t := rfl
  have hsplit : cpow hρ.partialTraceRight (rotExp (-t)) =
      cpow hρ.partialTraceRight ((1 / 2 : ℝ) : ℂ) *
        cpow hρ.partialTraceRight ((((-(t / 2) : ℝ)) : ℂ) * Complex.I) := by
    rw [cpow_add]; congr 1; unfold rotExp; push_cast; ring
  unfold wildeFamily wildeW
  rw [hz, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_mul, cpow_conjTranspose, cpow_conjTranspose, cpow_conjTranspose,
    cpow_conjTranspose, conj_neg_rotExp, conj_rotExp, Complex.conj_ofReal,
    rotExpBar_eq_rotExp_neg, hsplit]
  simp only [Matrix.mul_assoc, kron_one_mul_kron_one]

/-- **(ii)** `‖G(1 + it)‖₁ = F(ρ, R^{-t}(ρ_B))`, with the Fin-indexed fidelity of the
reindexed matrices. -/
theorem traceNorm_wildeFamily_one_add (e : B × C ≃ Fin D) (t : ℝ) :
    traceNorm ((wildeFamily hρ hσ (1 + (t : ℂ) * Complex.I)).submatrix e.symm e.symm) =
      fidelity (ρ.submatrix e.symm e.symm)
        ((rotatedPetz hσ (-t) (partialTraceRight ρ)).submatrix e.symm e.symm) := by
  have hρB := hρ.partialTraceRight
  have hVt : cpow hρB ((((-(t / 2) : ℝ)) : ℂ) * Complex.I) ∈ unitary (Matrix B B ℂ) :=
    cpow_mem_unitary_of_re_eq_zero hρB (by simp)
  have hK := Matrix.kronecker_mem_unitary hVt (one_mem (unitary (Matrix C C ℂ)))
  have hK' := submatrix_mem_unitaryGroup hK e
  have hsub : ∀ (R W K : Matrix (B × C) (B × C) ℂ),
      (R * W * K).submatrix e.symm e.symm =
        R.submatrix e.symm e.symm * W.submatrix e.symm e.symm * K.submatrix e.symm e.symm := by
    intro R W K
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [← traceNorm_conjTranspose, conjTranspose_submatrix,
    wildeFamily_one_add_conjTranspose hρ hσ t, hsub,
    traceNorm_mul_unitary hK', fidelity, sqrt_submatrix_equiv hρ.posSemidef,
    rotatedPetz_eq_wildeW_mul hρ hσ (-t)]
  have hWW : (wildeW hρ hσ (-t) * (wildeW hρ hσ (-t))ᴴ).submatrix e.symm e.symm =
      (wildeW hρ hσ (-t)).submatrix e.symm e.symm *
        ((wildeW hρ hσ (-t)).submatrix e.symm e.symm)ᴴ := by
    rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rw [hWW, ← cpow_half_eq_sqrt hρ, traceNorm_mul_sqrt_mul_conjTranspose]

end Holder

end ExtendibilityPaper.Recovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Recovery.hasDerivAt_cpow,
      ``ExtendibilityPaper.Recovery.differentiable_wildeFamily,
      ``ExtendibilityPaper.Recovery.differentiable_wildeFamily_entry,
      ``ExtendibilityPaper.Recovery.exists_norm_wildeFamily_le,
      ``ExtendibilityPaper.Recovery.exists_norm_wildeFamily_entry_le,
      ``ExtendibilityPaper.Recovery.schattenNorm_two_wildeFamily_imag,
      ``ExtendibilityPaper.Recovery.traceNorm_wildeFamily_one_add,
      ``ExtendibilityPaper.Recovery.hasDerivAt_wildePairing_zero,
      ``ExtendibilityPaper.Recovery.norm_wildePairing_le_schattenNorm,
      ``ExtendibilityPaper.Recovery.wilde_log_schattenNorm_lower,
      ``ExtendibilityPaper.Recovery.neg_two_mul_log_le_relEntGap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
