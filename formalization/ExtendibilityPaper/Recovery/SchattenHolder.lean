import ExtendibilityPaper.Recovery.Fidelity
import QICLean.Analysis.TraceNormVariational

/-!
# Schatten norms: Hölder, duality and the triangle inequality

For `1 ≤ p` the Schatten norm `schattenNorm p A = (tr (A†A)^{p/2})^{1/p}` of
`Fidelity.lean` is a genuine norm on `D × D` complex matrices.  This file proves:

* `exists_svd`: the singular value decomposition `A = W · diag(s) · V` with `W, V` unitary and
  `s ≥ 0` (built from the orthonormal-extension construction of QICLean);
* `schattenNorm_svd`: `‖W diag(s) V‖_p = (∑ sᵢ ^ p)^{1/p}`;
* `schattenNorm_smul`, `schattenNorm_eq_zero_iff`;
* `norm_trace_mul_le_schattenNorm_mul`: **Hölder**, `‖tr (A B)‖ ≤ ‖A‖_p ‖B‖_q` for
  conjugate exponents `p, q` (`Real.HolderConjugate`, i.e. `1 < p` and `1/p + 1/q = 1`).  The proof
  writes both matrices through their singular value decompositions, so that the trace is a
  bilinear sum against the doubly substochastic weights `|Mᵢⱼ| |Nⱼᵢ|` (`M, N` unitary), and applies
  the finite Hölder inequality;
* `exists_schattenNorm_dual`: duality, the supremum `sup {‖tr (A B)‖ : ‖B‖_q ≤ 1} = ‖A‖_p` is
  attained;
* `schattenNorm_add_le`: the triangle inequality, for `1 ≤ p`.

Together with the existing nonnegativity this gives all norm axioms, so that a later file can
build a `NormedAddCommGroup` structure on a type synonym of matrices.
-/

open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace

noncomputable section

namespace ExtendibilityPaper.Recovery

open Matrix

variable {D : ℕ}

/-- The diagonal complex matrix with the given real diagonal. -/
def rdiag (s : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℂ := diagonal fun i => (s i : ℂ)

/-- The Schatten `p`-norm of a nonnegative real diagonal matrix is the `ℓ^p` norm of its
diagonal. -/
theorem schattenNorm_rdiag {p : ℝ} (hp : 0 < p) {s : Fin D → ℝ} (hs : ∀ i, 0 ≤ s i) :
    schattenNorm p (rdiag s) = (∑ i, s i ^ p) ^ (1 / p) := by
  unfold schattenNorm rdiag
  have h1 : (diagonal fun i => (s i : ℂ))ᴴ * diagonal (fun i => (s i : ℂ))
      = diagonal (fun i => (((s i) ^ 2 : ℝ) : ℂ)) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; ext i; simp [Complex.conj_ofReal, sq]
  have hpos : (0 : Matrix (Fin D) (Fin D) ℂ) ≤ diagonal (fun i => (((s i) ^ 2 : ℝ) : ℂ)) := by
    rw [← h1]; exact (posSemidef_conjTranspose_mul_self _).nonneg
  rw [h1, CFC.rpow_eq_cfc_real hpos,
    Matrix.cfc_diagonal (fun i => (s i) ^ 2) (fun x => x ^ (p / 2))
      (continuousOn_id.rpow_const fun x _ => Or.inr (by positivity)),
    trace_diagonal]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re, ← Real.rpow_natCast, ← Real.rpow_mul (hs i)]
  norm_num
  congr 1; ring

/-- **Singular value decomposition**: every square complex matrix is `W · diag(s) · V` with `W, V`
unitary and `s ≥ 0`.  (Orthonormal-extension construction, as in
`exists_mem_unitaryGroup_trace_conjTranspose_mul_eq`.) -/
theorem exists_svd (A : Matrix (Fin D) (Fin D) ℂ) :
    ∃ W ∈ unitaryGroup (Fin D) ℂ, ∃ V ∈ unitaryGroup (Fin D) ℂ, ∃ s : Fin D → ℝ,
      (∀ i, 0 ≤ s i) ∧ A = W * rdiag s * V := by
  have hH : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  set lam : Fin D → ℝ := hH.isHermitian.eigenvalues with hlam
  have hlam0 : ∀ i, 0 ≤ lam i := fun i ↦ hH.eigenvalues_nonneg i
  set v := hH.isHermitian.eigenvectorBasis with hv
  set g : Fin D → EuclideanSpace ℂ (Fin D) := fun i ↦ WithLp.toLp 2 (A *ᵥ ⇑(v i)) with hg
  have hgg : ∀ i j, ⟪g i, g j⟫_ℂ = if i = j then (lam j : ℂ) else 0 := by
    intro i j
    have hstep : ⟪g i, g j⟫_ℂ = (lam j : ℂ) * ⟪v i, v j⟫_ℂ := by
      rw [hg]
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_mulVec,
        ← Matrix.dotProduct_mulVec, mulVec_mulVec, hH.isHermitian.mulVec_eigenvectorBasis j,
        RCLike.real_smul_eq_coe_smul (K := ℂ), dotProduct_smul, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [hstep, orthonormal_iff_ite.mp v.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  set s : Set (Fin D) := {i | lam i ≠ 0} with hs
  set f : Fin D → EuclideanSpace ℂ (Fin D) :=
    fun i ↦ ((Real.sqrt (lam i) : ℂ))⁻¹ • g i with hf
  have hforth : Orthonormal ℂ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hinner : ⟪f i, f j⟫_ℂ =
        (starRingEnd ℂ) ((Real.sqrt (lam i) : ℂ))⁻¹ * ((Real.sqrt (lam j) : ℂ))⁻¹ *
          ⟪g i, g j⟫_ℂ := by
      rw [hf]
      simp only [inner_smul_left, inner_smul_right]
      ring
    change ⟪f i, f j⟫_ℂ = _
    rw [hinner, hgg i j]
    rcases eq_or_ne i j with rfl | hij
    · have hlpos : 0 < lam i := (hlam0 i).lt_of_ne (Ne.symm hi)
      have hsne : (Real.sqrt (lam i) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hlpos).ne'
      rw [ite_eq_left rfl, ite_eq_left rfl, map_inv₀, Complex.conj_ofReal]
      field_simp
      exact_mod_cast (Real.sq_sqrt (hlam0 i)).symm
    · rw [ite_eq_right hij, ite_eq_right (by simpa [Subtype.ext_iff] using hij), mul_zero]
  obtain ⟨b, hb⟩ := hforth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  set W : Matrix (Fin D) (Fin D) ℂ :=
    (EuclideanSpace.basisFun (Fin D) ℂ).toBasis.toMatrix b.toBasis with hW
  have hWmem : W ∈ unitaryGroup (Fin D) ℂ :=
    (EuclideanSpace.basisFun (Fin D) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  set V : Matrix (Fin D) (Fin D) ℂ :=
    (hH.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) with hVdef
  have hVmem : V ∈ unitaryGroup (Fin D) ℂ := hH.isHermitian.eigenvectorUnitary.2
  have hVV : V * Vᴴ = 1 := by
    have := mem_unitaryGroup_iff.mp hVmem
    rwa [star_eq_conjTranspose] at this
  have hVs : Vᴴ ∈ unitaryGroup (Fin D) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hVmem
  have hgb : ∀ i, g i = (Real.sqrt (lam i) : ℂ) • b i := by
    intro i
    by_cases hi : lam i ≠ 0
    · rw [hb i hi, hf]
      have hlpos : 0 < lam i := (hlam0 i).lt_of_ne (Ne.symm hi)
      have hsne : (Real.sqrt (lam i) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hlpos).ne'
      simp only [smul_smul, mul_inv_cancel₀ hsne, one_smul]
    · simp only [ne_eq, not_not] at hi
      have hg0 : g i = 0 := by
        have h := hgg i i
        rw [ite_eq_left rfl, hi, Complex.ofReal_zero] at h
        exact inner_self_eq_zero.mp h
      rw [hg0, hi, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
  have hAV : A * V = W * rdiag (fun i => Real.sqrt (lam i)) := by
    ext k i
    have h1 : (A * V) k i = (g i).ofLp k := by
      simp only [hg, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        hVdef, hv, IsHermitian.eigenvectorUnitary_apply]
    have hWb : W k i = (b i).ofLp k := by
      rw [hW, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [h1, rdiag, Matrix.mul_diagonal, hWb, hgb i]
    simp [mul_comm]
  refine ⟨W, hWmem, Vᴴ, hVs, fun i => Real.sqrt (lam i), fun i => Real.sqrt_nonneg _, ?_⟩
  calc A = A * (V * Vᴴ) := by rw [hVV, Matrix.mul_one]
    _ = (A * V) * Vᴴ := by rw [Matrix.mul_assoc]
    _ = _ := by rw [hAV]

/-- The Schatten norm of `W diag(s) V` (`W, V` unitary, `s ≥ 0`). -/
theorem schattenNorm_svd {p : ℝ} (hp : 0 < p) {W V : Matrix (Fin D) (Fin D) ℂ}
    (hW : W ∈ unitaryGroup (Fin D) ℂ) (hV : V ∈ unitaryGroup (Fin D) ℂ)
    {s : Fin D → ℝ} (hs : ∀ i, 0 ≤ s i) :
    schattenNorm p (W * rdiag s * V) = (∑ i, s i ^ p) ^ (1 / p) := by
  rw [schattenNorm_unitary_mul_unitary p hW hV, schattenNorm_rdiag hp hs]

/-- Rows of a unitary matrix are unit vectors. -/
theorem sum_row_norm_sq {U : Matrix (Fin D) (Fin D) ℂ} (hU : U ∈ unitaryGroup (Fin D) ℂ)
    (i : Fin D) : ∑ j, ‖U i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.mp hU) i) i
  simp only [Matrix.mul_apply, star_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ j, ‖U i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Complex.mul_conj' (U i j)).symm
  exact_mod_cast h2

/-- Columns of a unitary matrix are unit vectors. -/
theorem sum_col_norm_sq {U : Matrix (Fin D) (Fin D) ℂ} (hU : U ∈ unitaryGroup (Fin D) ℂ)
    (j : Fin D) : ∑ i, ‖U i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp hU) j) j
  simp only [Matrix.mul_apply, star_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ i, ‖U i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Complex.conj_mul' (U i j)).symm
  exact_mod_cast h2

/-- The weights `|Mᵢⱼ| |Nⱼᵢ|` of two unitaries have row sums at most `1`. -/
theorem sum_row_weight_le {M N : Matrix (Fin D) (Fin D) ℂ} (hM : M ∈ unitaryGroup (Fin D) ℂ)
    (hN : N ∈ unitaryGroup (Fin D) ℂ) (i : Fin D) : ∑ j, ‖M i j‖ * ‖N j i‖ ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M i j‖) (fun j => ‖N j i‖)
  rw [sum_row_norm_sq hM i, sum_col_norm_sq hN i, mul_one] at h
  nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) =>
    mul_nonneg (norm_nonneg (M i j)) (norm_nonneg (N j i)))]

/-- The weights `|Mᵢⱼ| |Nⱼᵢ|` of two unitaries have column sums at most `1`. -/
theorem sum_col_weight_le {M N : Matrix (Fin D) (Fin D) ℂ} (hM : M ∈ unitaryGroup (Fin D) ℂ)
    (hN : N ∈ unitaryGroup (Fin D) ℂ) (j : Fin D) : ∑ i, ‖M i j‖ * ‖N j i‖ ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖M i j‖) (fun i => ‖N j i‖)
  rw [sum_col_norm_sq hM j, sum_row_norm_sq hN j, mul_one] at h
  nlinarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
    mul_nonneg (norm_nonneg (M i j)) (norm_nonneg (N j i)))]

/-- Hölder's inequality against doubly substochastic weights. -/
theorem weighted_holder {p q : ℝ} (hpq : p.HolderConjugate q) (w : Fin D → Fin D → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j ≤ 1) (hc : ∀ j, ∑ i, w i j ≤ 1)
    {a b : Fin D → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ∑ i, ∑ j, a i * b j * w i j ≤ (∑ i, a i ^ p) ^ (1 / p) * (∑ j, b j ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hsum : 1 / p + 1 / q = 1 := by
    simpa [one_div] using hpq.inv_add_inv_eq_one
  have key := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin D × Fin D))
    (f := fun x => a x.1 * w x.1 x.2 ^ (1 / p)) (g := fun x => b x.2 * w x.1 x.2 ^ (1 / q)) hpq
    (fun x _ => mul_nonneg (ha _) (Real.rpow_nonneg (hw _ _) _))
    (fun x _ => mul_nonneg (hb _) (Real.rpow_nonneg (hw _ _) _))
  have e1 : ∑ x : Fin D × Fin D, (a x.1 * w x.1 x.2 ^ (1 / p)) * (b x.2 * w x.1 x.2 ^ (1 / q))
      = ∑ i, ∑ j, a i * b j * w i j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : w i j = w i j ^ (1 / p) * w i j ^ (1 / q) := by
      rw [← Real.rpow_add' (hw i j) (by rw [hsum]; norm_num), hsum, Real.rpow_one]
    calc _ = a i * b j * (w i j ^ (1 / p) * w i j ^ (1 / q)) := by ring
      _ = _ := by rw [← this]
  have e2 : ∑ x : Fin D × Fin D, (a x.1 * w x.1 x.2 ^ (1 / p)) ^ p
      = ∑ i, a i ^ p * ∑ j, w i j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.mul_rpow (ha i) (Real.rpow_nonneg (hw _ _) _), ← Real.rpow_mul (hw _ _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have e3 : ∑ x : Fin D × Fin D, (b x.2 * w x.1 x.2 ^ (1 / q)) ^ q
      = ∑ j, b j ^ q * ∑ i, w i j := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.mul_rpow (hb j) (Real.rpow_nonneg (hw _ _) _), ← Real.rpow_mul (hw _ _),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  rw [e1, e2, e3] at key
  refine key.trans (mul_le_mul ?_ ?_
    (Real.rpow_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (Real.rpow_nonneg (hb j) _) (Finset.sum_nonneg fun i _ => hw i j)) _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _) _))
  · refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.rpow_nonneg (ha i) _) (Finset.sum_nonneg fun j _ => hw i j)) ?_
      (by positivity)
    refine Finset.sum_le_sum fun i _ => ?_
    calc a i ^ p * ∑ j, w i j ≤ a i ^ p * 1 :=
          mul_le_mul_of_nonneg_left (hr i) (Real.rpow_nonneg (ha i) _)
      _ = _ := mul_one _
  · refine Real.rpow_le_rpow (Finset.sum_nonneg fun j _ =>
      mul_nonneg (Real.rpow_nonneg (hb j) _) (Finset.sum_nonneg fun i _ => hw i j)) ?_
      (by positivity)
    refine Finset.sum_le_sum fun j _ => ?_
    calc b j ^ q * ∑ i, w i j ≤ b j ^ q * 1 :=
          mul_le_mul_of_nonneg_left (hc j) (Real.rpow_nonneg (hb j) _)
      _ = _ := mul_one _

/-- Entrywise formula for the trace of `diag(a) M diag(b) N`. -/
theorem trace_rdiag_mul (a b : Fin D → ℝ) (M N : Matrix (Fin D) (Fin D) ℂ) :
    (rdiag a * M * rdiag b * N).trace = ∑ i, ∑ j, (a i : ℂ) * M i j * b j * N j i := by
  have h : ∀ i j, (rdiag a * M * rdiag b) i j = (a i : ℂ) * M i j * b j := fun i j => by
    simp only [rdiag, mul_diagonal, diagonal_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := rdiag a * M * rdiag b), h]

/-- **Hölder's inequality for Schatten norms**: for conjugate exponents `p, q`
(`1 < p`, `1/p + 1/q = 1`), `‖tr (A B)‖ ≤ ‖A‖_p ‖B‖_q`. -/
theorem norm_trace_mul_le_schattenNorm_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    (A B : Matrix (Fin D) (Fin D) ℂ) :
    ‖(A * B).trace‖ ≤ schattenNorm p A * schattenNorm q B := by
  obtain ⟨W₁, hW₁, V₁, hV₁, a, ha, rfl⟩ := exists_svd A
  obtain ⟨W₂, hW₂, V₂, hV₂, b, hb, rfl⟩ := exists_svd B
  rw [schattenNorm_svd hpq.pos hW₁ hV₁ ha, schattenNorm_svd hpq.symm.pos hW₂ hV₂ hb]
  have hM : V₁ * W₂ ∈ unitaryGroup (Fin D) ℂ := mul_mem hV₁ hW₂
  have hN : V₂ * W₁ ∈ unitaryGroup (Fin D) ℂ := mul_mem hV₂ hW₁
  have htr : (W₁ * rdiag a * V₁ * (W₂ * rdiag b * V₂)).trace
      = (rdiag a * (V₁ * W₂) * rdiag b * (V₂ * W₁)).trace := by
    rw [show W₁ * rdiag a * V₁ * (W₂ * rdiag b * V₂)
        = W₁ * (rdiag a * (V₁ * W₂) * rdiag b * V₂) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr, trace_rdiag_mul]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_
  have := weighted_holder hpq (fun i j => ‖(V₁ * W₂) i j‖ * ‖(V₂ * W₁) j i‖)
    (fun i j => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sum_row_weight_le hM hN)
    (sum_col_weight_le hM hN) ha hb
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha i),
    abs_of_nonneg (hb j)]
  ring

/-- The conjugate transpose of a unitary matrix is unitary. -/
theorem conjTranspose_mem_unitaryGroup {U : Matrix (Fin D) (Fin D) ℂ}
    (hU : U ∈ unitaryGroup (Fin D) ℂ) : Uᴴ ∈ unitaryGroup (Fin D) ℂ := by
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU

/-- Definiteness: `‖A‖_p = 0` iff `A = 0` (`0 < p`). -/
theorem schattenNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (A : Matrix (Fin D) (Fin D) ℂ) :
    schattenNorm p A = 0 ↔ A = 0 := by
  constructor
  · intro h
    obtain ⟨W, hW, V, hV, s, hs, rfl⟩ := exists_svd A
    rw [schattenNorm_svd hp hW hV hs] at h
    have h1 : ∑ i, s i ^ p = 0 :=
      (Real.rpow_eq_zero (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) _)
        (one_div_ne_zero hp.ne')).mp h
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Real.rpow_nonneg (hs i) _)).mp h1
    have h3 : s = 0 := funext fun i =>
      (Real.rpow_eq_zero (hs i) hp.ne').mp (h2 i (Finset.mem_univ i))
    subst h3
    simp [rdiag]
  · rintro rfl
    have := schattenNorm_svd (D := D) hp (one_mem (unitaryGroup (Fin D) ℂ))
      (one_mem (unitaryGroup (Fin D) ℂ)) (s := 0) (fun _ => le_refl _)
    rw [show (1 : Matrix (Fin D) (Fin D) ℂ) * rdiag 0 * 1 = 0 by simp [rdiag]] at this
    rw [this]
    simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Absolute homogeneity: `‖c A‖_p = |c| ‖A‖_p` (`0 < p`). -/
theorem schattenNorm_smul {p : ℝ} (hp : 0 < p) (c : ℂ) (A : Matrix (Fin D) (Fin D) ℂ) :
    schattenNorm p (c • A) = ‖c‖ * schattenNorm p A := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, norm_zero, zero_mul, schattenNorm_eq_zero_iff hp]
  obtain ⟨W, hW, V, hV, s, hs, rfl⟩ := exists_svd A
  have hcn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
  set u : ℂ := c * (‖c‖ : ℂ)⁻¹ with hu
  have hu1 : u * star u = 1 := by
    have : ‖u‖ = 1 := by
      rw [hu, norm_mul, norm_inv, Complex.norm_real, norm_norm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc)]
    show u * (starRingEnd ℂ) u = 1
    rw [Complex.mul_conj', this]
    simp
  have hWu : u • W ∈ unitaryGroup (Fin D) ℂ := by
    rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu1,
      one_smul]
    exact mem_unitaryGroup_iff.mp hW
  have hcA : c • (W * rdiag s * V) = (u • W) * rdiag (fun i => ‖c‖ * s i) * V := by
    have : rdiag (fun i => ‖c‖ * s i) = (‖c‖ : ℂ) • rdiag s := by
      ext i j
      simp only [rdiag, Matrix.smul_apply, diagonal_apply]
      split_ifs <;> simp
    rw [this, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul,
      show u * (‖c‖ : ℂ) = c by rw [hu, mul_assoc, inv_mul_cancel₀ hcn, mul_one]]
  rw [hcA, schattenNorm_svd hp hWu hV (fun i => mul_nonneg (norm_nonneg c) (hs i)),
    schattenNorm_svd hp hW hV hs]
  simp_rw [Real.mul_rpow (norm_nonneg c) (hs _)]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _)
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) _), one_div,
    Real.rpow_rpow_inv (norm_nonneg c) hp.ne']

/-- **Duality (attainment)**: for conjugate exponents `p, q` there is `B` with `‖B‖_q ≤ 1` and
`tr (A B) = ‖A‖_p`.  Together with Hölder this gives
`‖A‖_p = sup {‖tr (A B)‖ : ‖B‖_q ≤ 1}`, attained. -/
theorem exists_schattenNorm_dual {p q : ℝ} (hpq : p.HolderConjugate q)
    (A : Matrix (Fin D) (Fin D) ℂ) :
    ∃ B : Matrix (Fin D) (Fin D) ℂ, schattenNorm q B ≤ 1 ∧
      (A * B).trace = (schattenNorm p A : ℂ) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hsum : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have hpq' : (p - 1) * q = p := by
    have h := hpq.inv_add_inv_eq_one
    field_simp at h
    linarith
  obtain ⟨W, hW, V, hV, a, ha, rfl⟩ := exists_svd A
  rw [schattenNorm_svd hp0 hW hV ha]
  set S : ℝ := ∑ i, a i ^ p with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  rcases hS0.eq_or_lt with hS0' | hSpos
  · refine ⟨0, ?_, ?_⟩
    · rw [(schattenNorm_eq_zero_iff hq0 0).mpr rfl]; exact zero_le_one
    · rw [← hS0', Real.zero_rpow (one_div_ne_zero hp0.ne')]
      simp
  set c : ℝ := S ^ (1 / q) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos hSpos _
  set b : Fin D → ℝ := fun i => a i ^ (p - 1) / c with hb
  have hb0 : ∀ i, 0 ≤ b i := fun i => div_nonneg (Real.rpow_nonneg (ha i) _) hcpos.le
  have hVs := conjTranspose_mem_unitaryGroup hV
  have hWs := conjTranspose_mem_unitaryGroup hW
  refine ⟨Vᴴ * rdiag b * Wᴴ, ?_, ?_⟩
  · rw [schattenNorm_svd hq0 hVs hWs hb0]
    have : ∑ i, b i ^ q = 1 := by
      have e : ∀ i, b i ^ q = a i ^ p / S := by
        intro i
        rw [hb]
        simp only
        rw [Real.div_rpow (Real.rpow_nonneg (ha i) _) hcpos.le, ← Real.rpow_mul (ha i), hpq',
          hc, ← Real.rpow_mul hS0, one_div_mul_cancel hq0.ne', Real.rpow_one]
      simp_rw [e]
      rw [← Finset.sum_div, ← hS, div_self hSpos.ne']
    rw [this, Real.one_rpow]
  · have hVV : V * Vᴴ = 1 := by
      have := mem_unitaryGroup_iff.mp hV
      rwa [star_eq_conjTranspose] at this
    have hWW : Wᴴ * W = 1 := by
      have := mem_unitaryGroup_iff'.mp hW
      rwa [star_eq_conjTranspose] at this
    have h1 : W * rdiag a * V * (Vᴴ * rdiag b * Wᴴ) = W * (rdiag a * rdiag b) * Wᴴ := by
      calc W * rdiag a * V * (Vᴴ * rdiag b * Wᴴ)
          = W * rdiag a * (V * Vᴴ) * rdiag b * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hWW, Matrix.one_mul]
    have h2 : rdiag a * rdiag b = rdiag (fun i => a i * b i) := by
      simp [rdiag, diagonal_mul_diagonal]
    rw [h2]
    simp only [rdiag, trace_diagonal]
    have e : ∀ i, a i * b i = a i ^ p / c := by
      intro i
      simp only [hb]
      rw [← mul_div_assoc]
      congr 1
      calc a i * a i ^ (p - 1) = a i ^ (1 : ℝ) * a i ^ (p - 1) := by rw [Real.rpow_one]
        _ = a i ^ (1 + (p - 1)) := (Real.rpow_add' (ha i) (by linarith)).symm
        _ = a i ^ p := by ring_nf
    simp_rw [e]
    rw [← Complex.ofReal_sum, ← Finset.sum_div, ← hS]
    congr 1
    rw [hc]
    rw [show S / S ^ (1 / q) = S ^ (1 : ℝ) / S ^ (1 / q) by rw [Real.rpow_one],
      ← Real.rpow_sub hSpos]
    congr 1
    linarith

/-- **Variational characterization**: `‖A‖_p` is the greatest value of `‖tr (A B)‖` over the
unit ball of the conjugate Schatten norm. -/
theorem isGreatest_schattenNorm_dual {p q : ℝ} (hpq : p.HolderConjugate q)
    (A : Matrix (Fin D) (Fin D) ℂ) :
    IsGreatest {x : ℝ | ∃ B : Matrix (Fin D) (Fin D) ℂ, schattenNorm q B ≤ 1 ∧
      x = ‖(A * B).trace‖} (schattenNorm p A) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB, htr⟩ := exists_schattenNorm_dual hpq A
    refine ⟨B, hB, ?_⟩
    rw [htr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (schattenNorm_nonneg _ _)]
  · rintro x ⟨B, hB, rfl⟩
    calc ‖(A * B).trace‖ ≤ schattenNorm p A * schattenNorm q B :=
          norm_trace_mul_le_schattenNorm_mul hpq A B
      _ ≤ schattenNorm p A * 1 :=
          mul_le_mul_of_nonneg_left hB (schattenNorm_nonneg _ _)
      _ = _ := mul_one _

/-- **Triangle inequality** for the Schatten `p`-norm, `1 ≤ p`. -/
theorem schattenNorm_add_le {p : ℝ} (hp : 1 ≤ p) (A B : Matrix (Fin D) (Fin D) ℂ) :
    schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [schattenNorm_one]
    exact traceNorm_add_le A B
  · have hpq := Real.HolderConjugate.conjExponent hp1
    obtain ⟨X, hX, htr⟩ := exists_schattenNorm_dual hpq (A + B)
    have h : schattenNorm p (A + B) = ‖(A * X).trace + (B * X).trace‖ := by
      rw [Matrix.add_mul, Matrix.trace_add] at htr
      rw [htr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (schattenNorm_nonneg _ _)]
    have hA := norm_trace_mul_le_schattenNorm_mul hpq A X
    have hB := norm_trace_mul_le_schattenNorm_mul hpq B X
    have h0 := schattenNorm_nonneg p A
    have h1 := schattenNorm_nonneg p B
    rw [h]
    calc ‖(A * X).trace + (B * X).trace‖ ≤ ‖(A * X).trace‖ + ‖(B * X).trace‖ := norm_add_le _ _
      _ ≤ schattenNorm p A * schattenNorm p.conjExponent X
          + schattenNorm p B * schattenNorm p.conjExponent X := add_le_add hA hB
      _ ≤ schattenNorm p A * 1 + schattenNorm p B * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hX h0) (mul_le_mul_of_nonneg_left hX h1)
      _ = _ := by ring

end ExtendibilityPaper.Recovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Recovery.exists_svd,
      ``ExtendibilityPaper.Recovery.schattenNorm_svd,
      ``ExtendibilityPaper.Recovery.schattenNorm_eq_zero_iff,
      ``ExtendibilityPaper.Recovery.schattenNorm_smul,
      ``ExtendibilityPaper.Recovery.norm_trace_mul_le_schattenNorm_mul,
      ``ExtendibilityPaper.Recovery.exists_schattenNorm_dual,
      ``ExtendibilityPaper.Recovery.isGreatest_schattenNorm_dual,
      ``ExtendibilityPaper.Recovery.schattenNorm_add_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
