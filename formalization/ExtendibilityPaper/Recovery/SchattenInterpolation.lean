import ExtendibilityPaper.Recovery.SchattenHolder
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stein-type interpolation for Schatten norms of a holomorphic matrix family

Let `G : ℂ → Matrix (Fin D) (Fin D) ℂ` be holomorphic on the open strip `0 < re z < 1`, continuous
and bounded on the closed strip.  If `‖G (i t)‖₂ ≤ M₀` and `‖G (1 + i t)‖₁ ≤ M₁` for all real `t`,
then for `0 < θ < 1`
`‖G θ‖_{2/(1+θ)} ≤ M₀ ^ (1 - θ) * M₁ ^ θ`
(`schattenNorm_interpolation`; this is the case `p₀ = 2`, `p₁ = 1` of Stein's interpolation theorem,
`1 / p_θ = (1 - θ) / 2 + θ`).

The proof is the standard one: duality (`exists_schattenNorm_dual`) provides `B` with
`‖B‖_{q_θ} ≤ 1` and `tr (G θ B) = ‖G θ‖_{p_θ}`; with `B = W diag(s) V` one builds the entire family
`B(z) = W diag(s ^ ((1 - z)/(1 - θ))) V`, so that `f z = tr (G z B z)` is a scalar function that is
`DiffContOnCl` and bounded on the strip.  Hölder with `(2, 2)` on `re z = 0`, and the bound
`|tr (A B)| ≤ ‖A‖₁ ‖B‖_op` (`norm_trace_mul_unitary_diagonal_unitary_le`) on `re z = 1`, give
`|f| ≤ M₀`, resp. `|f| ≤ M₁`, and the Hadamard three-lines theorem finishes.

Hypotheses on `G` are stated entrywise, so that no norm on matrices is needed.
-/

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace ExtendibilityPaper.Recovery

open Matrix Complex.HadamardThreeLines

variable {D : ℕ}

/-- A diagonal matrix with unimodular entries is unitary. -/
theorem diagonal_unit_mem_unitaryGroup (u : Fin D → ℂ) (hu : ∀ k, ‖u k‖ = 1) :
    diagonal u ∈ unitaryGroup (Fin D) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  have : (fun i => u i * (star u) i) = fun _ => 1 := by
    funext k
    show u k * (starRingEnd ℂ) (u k) = 1
    rw [Complex.mul_conj', hu k]; simp
  rw [this]
  exact diagonal_one

/-- The Schatten norm of `W diag(c) V` for unitary `W, V` and complex `c` is the `ℓ^p` norm of
`c`. -/
theorem schattenNorm_unitary_diagonal_unitary {p : ℝ} (hp : 0 < p)
    {W V : Matrix (Fin D) (Fin D) ℂ} (hW : W ∈ unitaryGroup (Fin D) ℂ)
    (hV : V ∈ unitaryGroup (Fin D) ℂ) (c : Fin D → ℂ) :
    schattenNorm p (W * diagonal c * V) = (∑ k, ‖c k‖ ^ p) ^ (1 / p) := by
  set u : Fin D → ℂ := fun k => Complex.exp ((Complex.arg (c k) : ℂ) * Complex.I) with hu
  have hu1 : ∀ k, ‖u k‖ = 1 := fun k => Complex.norm_exp_ofReal_mul_I _
  have hc : diagonal c = rdiag (fun k => ‖c k‖) * diagonal u := by
    unfold rdiag
    rw [diagonal_mul_diagonal]
    congr 1
    funext k
    exact (Complex.norm_mul_exp_arg_mul_I (c k)).symm
  have : W * diagonal c * V = W * rdiag (fun k => ‖c k‖) * (diagonal u * V) := by
    rw [hc]; simp only [Matrix.mul_assoc]
  rw [this, schattenNorm_svd hp hW (mul_mem (diagonal_unit_mem_unitaryGroup u hu1) hV)
    (fun k => norm_nonneg _)]

/-- The `p = 1`, `q = ∞` Hölder inequality for `A` against a contraction `W diag(c) V` with
`W, V` unitary and `‖c k‖ ≤ 1`: `‖tr (A B)‖ ≤ ‖A‖₁`. -/
theorem norm_trace_mul_unitary_diagonal_unitary_le (A : Matrix (Fin D) (Fin D) ℂ)
    {W V : Matrix (Fin D) (Fin D) ℂ} (hW : W ∈ unitaryGroup (Fin D) ℂ)
    (hV : V ∈ unitaryGroup (Fin D) ℂ) {c : Fin D → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) :
    ‖(A * (W * diagonal c * V)).trace‖ ≤ schattenNorm 1 A := by
  obtain ⟨W₁, hW₁, V₁, hV₁, a, ha, rfl⟩ := exists_svd A
  rw [schattenNorm_svd one_pos hW₁ hV₁ ha]
  have hM : V₁ * W ∈ unitaryGroup (Fin D) ℂ := mul_mem hV₁ hW
  have hN : V * W₁ ∈ unitaryGroup (Fin D) ℂ := mul_mem hV hW₁
  have htr : (W₁ * rdiag a * V₁ * (W * diagonal c * V)).trace
      = (rdiag a * (V₁ * W) * diagonal c * (V * W₁)).trace := by
    rw [show W₁ * rdiag a * V₁ * (W * diagonal c * V)
        = W₁ * (rdiag a * (V₁ * W) * diagonal c * V) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have key : (rdiag a * (V₁ * W) * diagonal c * (V * W₁)).trace
      = ∑ i, ∑ j, (a i : ℂ) * (V₁ * W) i j * c j * (V * W₁) j i := by
    have h : ∀ i j, (rdiag a * (V₁ * W) * diagonal c) i j = (a i : ℂ) * (V₁ * W) i j * c j :=
      fun i j => by simp only [rdiag, mul_diagonal, diagonal_mul]
    simp only [Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply (M := rdiag a * (V₁ * W) * diagonal c), h]
  rw [htr, key]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_
  have hi : ∀ i, ∑ j, ‖(a i : ℂ) * (V₁ * W) i j * c j * (V * W₁) j i‖ ≤ a i := by
    intro i
    have h1 : ∀ j, ‖(a i : ℂ) * (V₁ * W) i j * c j * (V * W₁) j i‖
        ≤ a i * (‖(V₁ * W) i j‖ * ‖(V * W₁) j i‖) := by
      intro j
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha i)]
      have := hc j
      have h0 : 0 ≤ a i * (‖(V₁ * W) i j‖ * ‖(V * W₁) j i‖) :=
        mul_nonneg (ha i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr this)]
    calc ∑ j, ‖(a i : ℂ) * (V₁ * W) i j * c j * (V * W₁) j i‖
        ≤ ∑ j, a i * (‖(V₁ * W) i j‖ * ‖(V * W₁) j i‖) := Finset.sum_le_sum fun j _ => h1 j
      _ = a i * ∑ j, ‖(V₁ * W) i j‖ * ‖(V * W₁) j i‖ := by rw [Finset.mul_sum]
      _ ≤ a i * 1 := mul_le_mul_of_nonneg_left (sum_row_weight_le hM hN i) (ha i)
      _ = a i := mul_one _
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  simp

/-! ### Complex powers with the convention `0 ^ w = 0` -/

/-- `s ^ w` for a real `s`, with the convention `0 ^ w = 0` (for all `w`). -/
def cpowZ (s : ℝ) (w : ℂ) : ℂ := if s = 0 then 0 else (s : ℂ) ^ w

theorem differentiable_cpowZ (s : ℝ) : Differentiable ℂ (cpowZ s) := by
  by_cases h : s = 0
  · have : cpowZ s = fun _ => 0 := by funext w; simp [cpowZ, h]
    rw [this]; exact differentiable_const _
  · have : cpowZ s = fun w => (s : ℂ) ^ w := by funext w; simp [cpowZ, h]
    rw [this]
    exact differentiable_id.const_cpow (Or.inl (by exact_mod_cast h))

theorem norm_cpowZ_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖cpowZ s w‖ ≤ 1 := by
  by_cases h : s = 0
  · simp [cpowZ, h]
  · have hpos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h)
    simp only [cpowZ, h, ite_false]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    exact Real.rpow_le_one hs0 hs1 hw

theorem norm_cpowZ_rpow_le {s : ℝ} (hs0 : 0 ≤ s) {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : w.re = r / 2) : ‖cpowZ s w‖ ^ (2 : ℝ) ≤ s ^ r := by
  by_cases h : s = 0
  · simp [cpowZ, h, Real.zero_rpow hr.ne']
  · have hpos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h)
    simp only [cpowZ, h, ite_false]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, hw, ← Real.rpow_mul hs0]
    apply le_of_eq; congr 1; ring

/-- The exponent `(1 - z)/(1 - θ)` of the interpolating family. -/
def interpExp (θ : ℝ) (z : ℂ) : ℂ := (1 - z) / ((1 - θ : ℝ) : ℂ)

theorem interpExp_re (θ : ℝ) (z : ℂ) : (interpExp θ z).re = (1 - z.re) / (1 - θ) := by
  unfold interpExp
  rw [Complex.div_ofReal_re]; simp

theorem interpExp_self {θ : ℝ} (hθ : θ < 1) : interpExp θ θ = 1 := by
  have : ((1 - θ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hθ).ne'
  unfold interpExp
  rw [div_eq_one_iff_eq this]; push_cast; ring

/-! ### Closure properties of `DiffContOnCl` -/

theorem diffContOnCl_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {S : Set ℂ}
    (h : ∀ i ∈ s, DiffContOnCl ℂ (g i) S) : DiffContOnCl ℂ (fun z => ∑ i ∈ s, g i z) S := by
  have := Finset.sum_induction g (fun f => DiffContOnCl ℂ f S) (fun a b ha hb => ha.add hb)
    diffContOnCl_const h
  convert this using 1
  ext z; simp [Finset.sum_apply]

theorem diffContOnCl_conj_entry {G : ℂ → Matrix (Fin D) (Fin D) ℂ} {S : Set ℂ}
    (hG : ∀ i j, DiffContOnCl ℂ (fun z => G z i j) S) (P Q : Matrix (Fin D) (Fin D) ℂ)
    (k l : Fin D) : DiffContOnCl ℂ (fun z => (P * G z * Q) k l) S := by
  simp only [Matrix.mul_apply]
  refine diffContOnCl_finset_sum _ fun b _ => ?_
  have h1 : DiffContOnCl ℂ (fun z => ∑ a, P k a * G z a b) S :=
    diffContOnCl_finset_sum _ fun a _ => by
      simpa [smul_eq_mul] using (diffContOnCl_const (c := P k a)).smul (hG a b)
  simpa [smul_eq_mul, mul_comm] using h1.smul (diffContOnCl_const (c := Q b l))

/-! ### The interpolation theorem -/

/-- **Stein interpolation for Schatten norms** (case `p₀ = 2`, `p₁ = 1`).  Let `G` be holomorphic
on the open strip `0 < re z < 1` and continuous on the closed strip (entrywise `DiffContOnCl`),
with entries bounded on the closed strip.  If `‖G (i t)‖₂ ≤ M₀` and `‖G (1 + i t)‖₁ ≤ M₁` for all
real `t`, then for `0 < θ < 1`, `‖G θ‖_{2/(1+θ)} ≤ M₀ ^ (1 - θ) M₁ ^ θ`. -/
theorem schattenNorm_interpolation {G : ℂ → Matrix (Fin D) (Fin D) ℂ}
    (hG : ∀ i j, DiffContOnCl ℂ (fun z => G z i j) (verticalStrip 0 1))
    (hbdd : ∃ C : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ∀ i j, ‖G z i j‖ ≤ C)
    {M₀ M₁ : ℝ} (h0 : ∀ t : ℝ, schattenNorm 2 (G (t * Complex.I)) ≤ M₀)
    (h1 : ∀ t : ℝ, schattenNorm 1 (G (1 + t * Complex.I)) ≤ M₁)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    schattenNorm (2 / (1 + θ)) (G θ) ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  obtain ⟨C, hC⟩ := hbdd
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hp0 : 0 < 2 / (1 + θ) := by positivity
  have hq0 : 0 < 2 / (1 - θ) := by positivity
  have hpq : (2 / (1 + θ)).HolderConjugate (2 / (1 - θ)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]; linarith
    · field_simp; ring
  have hM₀ : 0 ≤ M₀ := (schattenNorm_nonneg _ _).trans (h0 0)
  have hM₁ : 0 ≤ M₁ := (schattenNorm_nonneg _ _).trans (h1 0)
  obtain ⟨B, hBq, hAB⟩ := exists_schattenNorm_dual hpq (G θ)
  obtain ⟨W, hW, V, hV, s, hs, rfl⟩ := exists_svd B
  rw [schattenNorm_svd hq0 hW hV hs] at hBq
  have hsum : ∑ k, s k ^ (2 / (1 - θ)) ≤ 1 := by
    by_contra h
    push Not at h
    have := Real.one_lt_rpow h (by positivity : 0 < 1 / (2 / (1 - θ)))
    linarith
  have hs1 : ∀ k, s k ≤ 1 := fun k => by
    have : s k ^ (2 / (1 - θ)) ≤ 1 :=
      (Finset.single_le_sum (f := fun i => s i ^ (2 / (1 - θ)))
        (fun i _ => Real.rpow_nonneg (hs i) _) (Finset.mem_univ k)).trans hsum
    by_contra h
    push Not at h
    have := Real.one_lt_rpow h hq0
    linarith
  -- the family
  set Bz : ℂ → Matrix (Fin D) (Fin D) ℂ :=
    fun z => W * diagonal (fun k => cpowZ (s k) (interpExp θ z)) * V with hBz
  set F : ℂ → ℂ := fun z => (G z * Bz z).trace with hF
  have hF_eq : ∀ z, F z = ∑ k, cpowZ (s k) (interpExp θ z) * (V * G z * W) k k := by
    intro z
    simp only [hF, hBz]
    rw [show G z * (W * diagonal (fun k => cpowZ (s k) (interpExp θ z)) * V)
        = G z * (W * diagonal (fun k => cpowZ (s k) (interpExp θ z))) * V by
          simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm, show V * (G z * (W * diagonal (fun k => cpowZ (s k) (interpExp θ z))))
        = (V * G z * W) * diagonal (fun k => cpowZ (s k) (interpExp θ z)) by
          simp only [Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hFθ : F θ = (schattenNorm (2 / (1 + θ)) (G θ) : ℂ) := by
    have : Bz θ = W * rdiag s * V := by
      have hc1 : (fun k => cpowZ (s k) (1 : ℂ)) = fun k => (s k : ℂ) := by
        funext k; by_cases h : s k = 0 <;> simp [cpowZ, h]
      simp only [hBz, interpExp_self hθ1, rdiag, hc1]
    simp only [hF, this]
    exact hAB
  have hd : DiffContOnCl ℂ F (verticalStrip 0 1) := by
    have : F = fun z => ∑ k, cpowZ (s k) (interpExp θ z) • (V * G z * W) k k := by
      funext z; rw [hF_eq]; simp [smul_eq_mul]
    rw [this]
    refine diffContOnCl_finset_sum _ fun k _ => DiffContOnCl.smul ?_ (diffContOnCl_conj_entry hG V W k k)
    refine Differentiable.diffContOnCl ?_
    have hw : Differentiable ℂ (interpExp θ) := by
      unfold interpExp
      exact (differentiable_const _ |>.sub differentiable_id).div_const _
    exact (differentiable_cpowZ (s k)).comp hw
  set K : ℝ := ∑ k, ∑ b, ∑ a, ‖V k a‖ * C * ‖W b k‖ with hK
  have hB : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : 0 ≤ z.re ∧ z.re ≤ 1 := hz
    have hre : 0 ≤ (interpExp θ z).re := by
      rw [interpExp_re]; exact div_nonneg (by linarith) h1θ.le
    simp only [Function.comp, hF_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    have hent : ‖(V * G z * W) k k‖ ≤ ∑ b, ∑ a, ‖V k a‖ * C * ‖W b k‖ := by
      simp only [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      have h2 : ‖∑ a, V k a * G z a b‖ ≤ ∑ a, ‖V k a‖ * C :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC z hz a b) (norm_nonneg _))
      calc _ ≤ (∑ a, ‖V k a‖ * C) * ‖W b k‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = ∑ a, ‖V k a‖ * C * ‖W b k‖ := by rw [Finset.sum_mul]
    calc ‖cpowZ (s k) (interpExp θ z)‖ * ‖(V * G z * W) k k‖
        ≤ 1 * ∑ b, ∑ a, ‖V k a‖ * C * ‖W b k‖ :=
          mul_le_mul (norm_cpowZ_le_one (hs k) (hs1 k) hre) hent (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have ha : ∀ z ∈ Complex.re ⁻¹' {0}, ‖F z‖ ≤ M₀ := by
    intro z hz
    have hz0 : z.re = 0 := hz
    have hzt : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hz0]) (by simp)
    have hH := norm_trace_mul_le_schattenNorm_mul
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
      (G z) (Bz z)
    have hBn : schattenNorm 2 (Bz z) ≤ 1 := by
      simp only [hBz]
      rw [schattenNorm_unitary_diagonal_unitary two_pos hW hV]
      refine Real.rpow_le_one (Finset.sum_nonneg fun k _ => by positivity) ?_ (by norm_num)
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) hsum
      refine norm_cpowZ_rpow_le (hs k) hq0 ?_
      rw [interpExp_re, hz0]; ring
    have hGn : schattenNorm 2 (G z) ≤ M₀ := by rw [hzt]; exact h0 _
    calc ‖F z‖ ≤ schattenNorm 2 (G z) * schattenNorm 2 (Bz z) := hH
      _ ≤ M₀ * 1 := mul_le_mul hGn hBn (schattenNorm_nonneg _ _) hM₀
      _ = M₀ := mul_one _
  have hb : ∀ z ∈ Complex.re ⁻¹' {1}, ‖F z‖ ≤ M₁ := by
    intro z hz
    have hz0 : z.re = 1 := hz
    have hzt : z = 1 + (z.im : ℂ) * Complex.I := Complex.ext (by simp [hz0]) (by simp)
    have hre : 0 ≤ (interpExp θ z).re := by
      rw [interpExp_re, hz0]; simp
    have := norm_trace_mul_unitary_diagonal_unitary_le (G z) hW hV
      (c := fun k => cpowZ (s k) (interpExp θ z)) (fun k => norm_cpowZ_le_one (hs k) (hs1 k) hre)
    calc ‖F z‖ ≤ schattenNorm 1 (G z) := this
      _ ≤ M₁ := by rw [hzt]; exact h1 _
  have hz : (θ : ℂ) ∈ verticalClosedStrip 0 1 := by
    show 0 ≤ (θ : ℂ).re ∧ (θ : ℂ).re ≤ 1
    simp only [Complex.ofReal_re]; exact ⟨hθ0.le, hθ1.le⟩
  have := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz hd hB ha hb
  simp only [Complex.ofReal_re] at this
  rw [hFθ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (schattenNorm_nonneg _ _)] at this
  exact this

end ExtendibilityPaper.Recovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Recovery.schattenNorm_unitary_diagonal_unitary,
      ``ExtendibilityPaper.Recovery.norm_trace_mul_unitary_diagonal_unitary_le,
      ``ExtendibilityPaper.Recovery.schattenNorm_interpolation] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
