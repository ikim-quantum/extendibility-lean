import ExtendibilityPaper.Recovery.ComplexPower
import QICLean.Channel.PetzRecovery
import QICLean.Channel.LocalizedKrausCPTP

/-!
# The rotated Petz recovery maps for the partial trace

For `σ_BC` positive definite with marginal `σ_B = Tr_C σ_BC` (also positive definite when
`C` is nonempty) and `t : ℝ`, the rotated Petz map of Junge–Renner–Sutter–Wilde–Winter
(*Universal recovery maps and approximate sufficiency of quantum relative entropy*, 2018) for
the partial trace `N = Tr_C` is
`R^t(X) = σ_BC^{(1+it)/2} ( (σ_B^{-(1+it)/2} X σ_B^{-(1-it)/2}) ⊗ 1_C ) σ_BC^{(1-it)/2}`.

## Main results

* `rotatedPetz hσ t`: the linear map `Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ`.
* `rotatedPetz_apply`: the explicit formula.
* `rotatedPetz_zero_eq_partialTraceRightPetzMap`, `rotatedPetz_zero_eq_petzChannel`:
  at `t = 0` it is QICLean's Petz map (resp. completed channel).
* `rotatedPetz_isKrausCP`, `rotatedPetz_isKrausCPTP`: complete positivity and
  trace preservation (in QICLean's Kraus-form predicates).
* `rotatedPetz_recovers_sigma`: `R^t(Tr_C σ_BC) = σ_BC`.
* `continuous_rotatedPetz_apply`: continuity in `t`.
* `rotatedPetzId`, `rotatedPetzId_isKrausCPTP`: the extension `id_A ⊗ R^t`.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace ExtendibilityPaper.Recovery

open Matrix

variable {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- The exponent `(1 + it)/2`. -/
noncomputable def rotExp (t : ℝ) : ℂ := (1 + (t : ℂ) * Complex.I) / 2

/-- The exponent `(1 - it)/2`, the complex conjugate of `rotExp t`. -/
noncomputable def rotExpBar (t : ℝ) : ℂ := (1 - (t : ℂ) * Complex.I) / 2

lemma conj_rotExp (t : ℝ) : starRingEnd ℂ (rotExp t) = rotExpBar t := by
  simp only [rotExp, rotExpBar, map_div₀, map_add, map_one, map_mul,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

lemma conj_neg_rotExp (t : ℝ) : starRingEnd ℂ (-rotExp t) = -rotExpBar t := by
  rw [map_neg, conj_rotExp]

lemma rotExp_add_rotExpBar (t : ℝ) : rotExp t + rotExpBar t = 1 := by
  unfold rotExp rotExpBar; ring

lemma rotExp_zero : rotExp 0 = ((1 / 2 : ℝ) : ℂ) := by
  simp [rotExp]

lemma rotExpBar_zero : rotExpBar 0 = ((1 / 2 : ℝ) : ℂ) := by
  simp [rotExpBar]

lemma continuous_rotExp : Continuous rotExp := by
  unfold rotExp; fun_prop

lemma continuous_rotExpBar : Continuous rotExpBar := by
  unfold rotExpBar; fun_prop

/-- Sandwiching `τ` between complex powers `u`, `v` with `u + 1 + v = 0` gives `1`. -/
lemma cpow_mul_self_mul_cpow {D : Type*} [Fintype D] [DecidableEq D]
    {τ : Matrix D D ℂ} (hτ : τ.PosDef) {u v : ℂ} (h : u + 1 + v = 0) :
    cpow hτ u * τ * cpow hτ v = 1 := by
  have h2 : cpow hτ u * cpow hτ 1 * cpow hτ v = 1 := by
    rw [cpow_add, cpow_add, h, cpow_zero]
  rwa [cpow_one] at h2

variable [Nonempty C] {σ : Matrix (B × C) (B × C) ℂ} (hσ : σ.PosDef)

/-- The rotated Petz map for the partial trace over the right factor `C`:
`X ↦ σ^{(1+it)/2} ((σ_B^{-(1+it)/2} X σ_B^{-(1-it)/2}) ⊗ 1_C) σ^{(1-it)/2}`. -/
noncomputable def rotatedPetz (t : ℝ) :
    Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ :=
  singleKrausMap (cpow hσ (rotExp t)) ∘ₗ
    preparationMap (1 : Matrix C C ℂ) ∘ₗ
      singleKrausMap (cpow hσ.partialTraceRight (-rotExp t))

/-- The explicit formula for `rotatedPetz`. -/
theorem rotatedPetz_apply (t : ℝ) (X : Matrix B B ℂ) :
    rotatedPetz hσ t X =
      cpow hσ (rotExp t) *
        ((cpow hσ.partialTraceRight (-rotExp t) * X *
            cpow hσ.partialTraceRight (-rotExpBar t)) ⊗ₖ (1 : Matrix C C ℂ)) *
        cpow hσ (rotExpBar t) := by
  simp only [rotatedPetz, LinearMap.comp_apply, singleKrausMap_apply,
    cpow_conjTranspose, conj_rotExp, conj_neg_rotExp]
  rfl

/-- Complete positivity of the rotated Petz map. -/
theorem rotatedPetz_isKrausCP (t : ℝ) : IsKrausCP (rotatedPetz hσ t) :=
  isKrausCP_comp (isKrausCP_comp (singleKrausMap_isKrausCP _)
    (preparationMap_isKrausCP _ Matrix.PosSemidef.one)) (singleKrausMap_isKrausCP _)

/-- The rotated Petz map preserves the trace. -/
theorem rotatedPetz_trace (t : ℝ) (X : Matrix B B ℂ) :
    (rotatedPetz hσ t X).trace = X.trace := by
  have hB := hσ.partialTraceRight
  rw [rotatedPetz_apply]
  set L := cpow hB (-rotExp t) with hL
  set Lb := cpow hB (-rotExpBar t) with hLb
  have hsig : cpow hσ (rotExpBar t) * cpow hσ (rotExp t) = σ := by
    rw [cpow_add, add_comm, rotExp_add_rotExpBar, cpow_one]
  have h1 : (cpow hσ (rotExp t) * ((L * X * Lb) ⊗ₖ (1 : Matrix C C ℂ)) *
      cpow hσ (rotExpBar t)).trace =
      (leftKroneckerEmbed (n := C) (L * X * Lb) * σ).trace := by
    rw [Matrix.trace_mul_cycle, hsig, Matrix.trace_mul_comm]
    rfl
  rw [h1, trace_leftKroneckerEmbed_mul]
  have hmid : Lb * partialTraceRight σ * L = 1 := by
    have hs := rotExp_add_rotExpBar t
    have := cpow_mul_self_mul_cpow hB (u := -rotExpBar t) (v := -rotExp t)
      (by linear_combination (-1 : ℂ) * hs)
    exact this
  calc (L * X * Lb * partialTraceRight σ).trace
      = (L * (X * Lb * partialTraceRight σ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((X * Lb * partialTraceRight σ) * L).trace := Matrix.trace_mul_comm _ _
    _ = (X * (Lb * partialTraceRight σ * L)).trace := by simp only [Matrix.mul_assoc]
    _ = X.trace := by rw [hmid, Matrix.mul_one]

/-- The rotated Petz map is trace-preserving and completely positive. -/
theorem rotatedPetz_isKrausCPTP (t : ℝ) : IsKrausCPTP (rotatedPetz hσ t) :=
  isKrausCPTP_of_isKrausCP_trace_preserving (rotatedPetz_isKrausCP hσ t)
    (rotatedPetz_trace hσ t)

/-- The rotated Petz map recovers `σ_BC` from its marginal `σ_B = Tr_C σ_BC`. -/
theorem rotatedPetz_recovers_sigma (t : ℝ) :
    rotatedPetz hσ t (partialTraceRight σ) = σ := by
  have hB := hσ.partialTraceRight
  rw [rotatedPetz_apply]
  have hmid : cpow hB (-rotExp t) * partialTraceRight σ * cpow hB (-rotExpBar t) = 1 := by
    have hs := rotExp_add_rotExpBar t
    exact cpow_mul_self_mul_cpow hB (by linear_combination (-1 : ℂ) * hs)
  rw [hmid, Matrix.one_kronecker_one, Matrix.mul_one, cpow_add, rotExp_add_rotExpBar, cpow_one]

/-- Continuity of `t ↦ R^t(X)`. -/
theorem continuous_rotatedPetz_apply (X : Matrix B B ℂ) :
    Continuous fun t : ℝ => rotatedPetz hσ t X := by
  simp_rw [rotatedPetz_apply]
  have hB := hσ.partialTraceRight
  have h1 : Continuous fun t : ℝ => cpow hσ (rotExp t) :=
    (continuous_cpow hσ).comp continuous_rotExp
  have h2 : Continuous fun t : ℝ => cpow hσ (rotExpBar t) :=
    (continuous_cpow hσ).comp continuous_rotExpBar
  have h3 : Continuous fun t : ℝ => cpow hB (-rotExp t) :=
    (continuous_cpow hB).comp continuous_rotExp.neg
  have h4 : Continuous fun t : ℝ => cpow hB (-rotExpBar t) :=
    (continuous_cpow hB).comp continuous_rotExpBar.neg
  have h5 : Continuous fun t : ℝ => (cpow hB (-rotExp t) * X * cpow hB (-rotExpBar t)) :=
    (h3.mul continuous_const).mul h4
  have h6 : Continuous fun t : ℝ =>
      (cpow hB (-rotExp t) * X * cpow hB (-rotExpBar t)) ⊗ₖ (1 : Matrix C C ℂ) := by
    refine continuous_matrix fun ⟨i, i'⟩ ⟨j, j'⟩ => ?_
    simp only [Matrix.kroneckerMap_apply]
    exact (h5.matrix_elem i j).mul continuous_const
  exact (h1.mul h6).mul h2

/-! ### Agreement with the (unrotated) Petz map of QICLean -/

lemma cpow_half_neg_eq_inv (hτ : (τ : Matrix B B ℂ).PosDef) :
    cpow hτ (-(((1 / 2 : ℝ) : ℂ))) = (CFC.sqrt τ)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← cpow_half_eq_sqrt hτ, cpow_add, neg_add_cancel, cpow_zero]

lemma cfc_sqrt_eq_sqrt {D : Type*} [Fintype D] [DecidableEq D] {τ : Matrix D D ℂ}
    (hτ : τ.PosDef) : hτ.isHermitian.cfc Real.sqrt = CFC.sqrt τ := by
  rw [CFC.sqrt_eq_real_sqrt τ hτ.posSemidef.nonneg, cfcₙ_eq_cfc, hτ.isHermitian.cfc_eq]

/-- At `t = 0`, `rotatedPetz` is QICLean's raw Petz map for the partial trace. -/
theorem rotatedPetz_zero_eq_partialTraceRightPetzMap :
    rotatedPetz hσ 0 = Matrix.partialTraceRightPetzMap σ hσ.posSemidef := by
  have hB := hσ.partialTraceRight
  ext1 X
  have hinv : (PosSemidef.partialTraceRight hσ.posSemidef).supportInvSqrt =
      (CFC.sqrt (partialTraceRight σ))⁻¹ := hB.supportInvSqrt_eq_inv_sqrt
  rw [rotatedPetz_apply, Matrix.partialTraceRightPetzMap_apply, rotExp_zero, rotExpBar_zero,
    cpow_half_eq_sqrt, cpow_half_neg_eq_inv, hinv,
    cfc_sqrt_eq_sqrt hσ]
  simp [leftKroneckerEmbed_apply]

/-- At `t = 0`, `rotatedPetz` is QICLean's completed Petz channel (the complementary
term vanishes because the marginal has full support). -/
theorem rotatedPetz_zero_eq_petzChannel :
    rotatedPetz hσ 0 = Matrix.partialTraceRightPetzChannel σ hσ.posSemidef := by
  have hB := hσ.partialTraceRight
  rw [rotatedPetz_zero_eq_partialTraceRightPetzMap, Matrix.partialTraceRightPetzChannel]
  have h1 : (Matrix.PosSemidef.partialTraceRight hσ.posSemidef).isHermitian.supportProj = 1 :=
    hB.supportProj_eq_one
  have : Matrix.partialTraceRightPetzComplementMap σ hσ.posSemidef = 0 := by
    ext1 X
    simp [Matrix.partialTraceRightPetzComplementMap, h1]
  rw [this, add_zero]

/-! ### Extension by an identity on a spectator system -/

/-- `id_A ⊗ R^t`: the rotated Petz map acting on the `B` factor of `A × B`. -/
noncomputable def rotatedPetzId (A : Type*) [Fintype A] [DecidableEq A] (t : ℝ) :
    Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  Matrix.idTensorMapLM (δ := A) (rotatedPetz hσ t)

/-- `id_A ⊗ R^t` is trace-preserving and completely positive. -/
theorem rotatedPetzId_isKrausCPTP (A : Type*) [Fintype A] [DecidableEq A] (t : ℝ) :
    IsKrausCPTP (rotatedPetzId hσ A t) :=
  Matrix.idTensorMapLM_isKrausCPTP (rotatedPetz_isKrausCPTP hσ t)

end ExtendibilityPaper.Recovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Recovery.rotatedPetz_apply,
      ``ExtendibilityPaper.Recovery.rotatedPetz_isKrausCPTP,
      ``ExtendibilityPaper.Recovery.rotatedPetz_recovers_sigma,
      ``ExtendibilityPaper.Recovery.continuous_rotatedPetz_apply,
      ``ExtendibilityPaper.Recovery.rotatedPetz_zero_eq_partialTraceRightPetzMap,
      ``ExtendibilityPaper.Recovery.rotatedPetz_zero_eq_petzChannel,
      ``ExtendibilityPaper.Recovery.rotatedPetzId_isKrausCPTP] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
