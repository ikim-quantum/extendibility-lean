import ExtendibilityPaper.Quantum.ConditionalInformation
import ExtendibilityPaper.Quantum.Mixture
import QICLean.Analysis.CfcKronecker
import QICLean.Channel.PartialTrace

/-!
# Continuity of entropy, relative-entropy form of CMI, and full-rank perturbation

Entropy side of the Fawzi–Renner assembly.

* `entropyMat X = Re tr (cfc negMulLog X)` is continuous on Hermitian matrices (Mathlib's
  continuity of the continuous functional calculus), agrees with `entropy` on density matrices,
  and yields continuity of `conditionalMutualInfo` along any family of states whose
  matrices converge.
* For every state `σ` on `A × B`,
  `D(σ ‖ 1_A ⊗ σ_B) = S(σ_B) - S(σ)`; consequently
  `I(A:C|B)_ρ = D(ρ_ABC ‖ 1_A ⊗ ρ_BC) - D(ρ_AB ‖ 1_A ⊗ ρ_B)` (no rank hypothesis is needed
  because `CFC.log` is total and the identity only uses `log (1 ⊗ ω) = 1 ⊗ log ω`).
* `perturb ρ ε = (1 - ε) ρ + ε · 1/d` is positive definite for `0 < ε ≤ 1`, tends to `ρ` as
  `ε → 0⁺`, and commutes with the marginals.
-/

noncomputable section

open Matrix ExtendibilityPaper.MarkovTensor Filter Topology
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace ExtendibilityPaper.Recovery

open ExtendibilityPaper

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-! ### Continuity of entropy -/

/-- Entropy as a trace of the functional calculus, defined on all matrices. -/
def entropyMat (X : Operator A) : ℝ := (Matrix.trace (cfc Real.negMulLog X)).re

/-- `entropyMat` agrees with the spectral von Neumann entropy on Hermitian matrices. -/
theorem entropyMat_eq_vonNeumannEntropy {X : Operator A} (hX : X.IsHermitian) :
    entropyMat X = vonNeumannEntropy X hX := by
  unfold entropyMat vonNeumannEntropy
  have h : cfc Real.negMulLog X = hX.cfc Real.negMulLog :=
    (Matrix.IsHermitian.cfc_eq hX _)
  rw [h]
  have := hX.trace_cfc_eq_sum_re Real.negMulLog
  rw [RCLike.re_eq_complex_re] at this
  exact this

theorem entropy_eq_entropyMat (ρ : QState A) : entropy ρ = entropyMat ρ.val :=
  (entropyMat_eq_vonNeumannEntropy ρ.positive.isHermitian).symm

/-- The functional calculus of `negMulLog` is continuous on Hermitian matrices. -/
theorem continuousOn_cfc_negMulLog :
    ContinuousOn (fun X : Operator A => cfc Real.negMulLog X) {X | X.IsHermitian} := by
  refine ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) Real.negMulLog ?_ continuousOn_id ?_
    Real.continuous_negMulLog.continuousOn
  · simp
  · intro X hX
    exact hX

/-- **Continuity of the von Neumann entropy** on Hermitian (in particular positive
semidefinite) matrices. -/
theorem continuousOn_entropyMat :
    ContinuousOn (entropyMat : Operator A → ℝ) {X | X.IsHermitian} := by
  unfold entropyMat
  have h1 : Continuous (fun Y : Operator A => (Matrix.trace Y).re) := by
    have : Continuous (fun Y : Operator A => Matrix.trace Y) := by
      unfold Matrix.trace Matrix.diag
      fun_prop
    exact Complex.continuous_re.comp this
  exact h1.comp_continuousOn continuousOn_cfc_negMulLog

/-- Entropy is continuous along any family of states whose matrices converge. -/
theorem tendsto_entropy {ι : Type*} {l : Filter ι} {ρ : ι → QState A} {ρ₀ : QState A}
    (h : Tendsto (fun i => (ρ i).val) l (𝓝 ρ₀.val)) :
    Tendsto (fun i => entropy (ρ i)) l (𝓝 (entropy ρ₀)) := by
  have hc := continuousOn_entropyMat (A := A) |>.continuousWithinAt
    (show ρ₀.val ∈ {X : Operator A | X.IsHermitian} from ρ₀.positive.isHermitian)
  have ht : Tendsto (fun i => (ρ i).val) l (𝓝[{X : Operator A | X.IsHermitian}] ρ₀.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall fun i => (ρ i).positive.isHermitian⟩
  simp only [entropy_eq_entropyMat]
  exact hc.tendsto.comp ht

/-- The marginal matrices, as linear-in-`X` formulas. -/
def pAB (X : Operator (A × B × C)) : Operator (A × B) :=
  Matrix.partialTraceRight (X.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C))

/-- The `BC` marginal matrix. -/
def pBC (X : Operator (A × B × C)) : Operator (B × C) := Matrix.partialTraceLeft X

/-- The `B` marginal matrix. -/
def pB (X : Operator (A × B × C)) : Operator B := Matrix.partialTraceLeft (pAB X)

theorem continuous_partialTraceLeft {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] :
    Continuous (Matrix.partialTraceLeft : Operator (α × β) → Operator β) := by
  refine continuous_matrix fun i j => ?_
  simp only [Matrix.partialTraceLeft_apply]
  fun_prop

theorem continuous_partialTraceRight {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] :
    Continuous (Matrix.partialTraceRight : Operator (α × β) → Operator α) := by
  refine continuous_matrix fun i j => ?_
  simp only [Matrix.partialTraceRight_apply]
  fun_prop

theorem continuous_pAB : Continuous (pAB : Operator (A × B × C) → Operator (A × B)) := by
  unfold pAB
  refine continuous_partialTraceRight.comp ?_
  refine continuous_matrix fun i j => ?_
  simp only [Matrix.submatrix_apply]
  fun_prop

theorem continuous_pBC : Continuous (pBC : Operator (A × B × C) → Operator (B × C)) :=
  continuous_partialTraceLeft

theorem continuous_pB : Continuous (pB : Operator (A × B × C) → Operator B) :=
  continuous_partialTraceLeft.comp continuous_pAB

/-- Conditional mutual information as a function of the matrix. -/
def cmiMat (X : Operator (A × B × C)) : ℝ :=
  entropyMat (pAB X) + entropyMat (pBC X) - entropyMat (pB X) - entropyMat X

theorem marginalAB_val' (ρ : QState (A × B × C)) : (marginalAB ρ).val = pAB ρ.val := rfl

theorem marginalBC_val' (ρ : QState (A × B × C)) : (marginalBC ρ).val = pBC ρ.val := rfl

theorem marginalB_val' (ρ : QState (A × B × C)) : (marginalB ρ).val = pB ρ.val := rfl

theorem conditionalMutualInfo_eq_cmiMat (ρ : QState (A × B × C)) :
    conditionalMutualInfo ρ = cmiMat ρ.val := by
  unfold conditionalMutualInfo cmiMat
  rw [entropy_eq_entropyMat, entropy_eq_entropyMat, entropy_eq_entropyMat,
    entropy_eq_entropyMat]
  rfl

/-- `conditionalMutualInfo` is continuous along any family of states whose matrices
converge. -/
theorem tendsto_conditionalMutualInfo {ι : Type*} {l : Filter ι}
    {ρ : ι → QState (A × B × C)} {ρ₀ : QState (A × B × C)}
    (h : Tendsto (fun i => (ρ i).val) l (𝓝 ρ₀.val)) :
    Tendsto (fun i => conditionalMutualInfo (ρ i)) l (𝓝 (conditionalMutualInfo ρ₀)) := by
  have hAB := tendsto_entropy (l := l) (ρ := fun i => marginalAB (ρ i)) (ρ₀ := marginalAB ρ₀)
    ((continuous_pAB.tendsto _).comp h)
  have hBC := tendsto_entropy (l := l) (ρ := fun i => marginalBC (ρ i)) (ρ₀ := marginalBC ρ₀)
    ((continuous_pBC.tendsto _).comp h)
  have hB := tendsto_entropy (l := l) (ρ := fun i => marginalB (ρ i)) (ρ₀ := marginalB ρ₀)
    ((continuous_pB.tendsto _).comp h)
  have hS := tendsto_entropy h
  exact ((hAB.add hBC).sub hB).sub hS

/-! ### Relative-entropy form of the conditional mutual information -/

/-- `D(σ ‖ 1_A ⊗ σ_B) = S(σ_B) - S(σ)` for every state on `A × B`. -/
theorem relEnt_one_kron_marginal (σ : QState (A × B)) :
    quantumRelativeEntropy σ.val ((1 : Operator A) ⊗ₖ (discardLeftChannel.mapState σ).val) =
      entropy (discardLeftChannel.mapState σ) - entropy σ := by
  set ω := discardLeftChannel.mapState σ with hω
  have hω' : ω.val.IsHermitian := ω.positive.isHermitian
  have hlog : CFC.log ((1 : Operator A) ⊗ₖ ω.val) = (1 : Operator A) ⊗ₖ CFC.log ω.val := by
    unfold CFC.log
    exact Matrix.cfc_one_kronecker hω' Real.log
  have h1 : entropy σ = -(Matrix.trace (σ.val * CFC.log σ.val)).re :=
    vonNeumannEntropy_eq_neg_trace_mul_log σ.positive.isHermitian
  have h2 : entropy ω = -(Matrix.trace (ω.val * CFC.log ω.val)).re :=
    vonNeumannEntropy_eq_neg_trace_mul_log hω'
  have h3 : Matrix.trace (σ.val * ((1 : Operator A) ⊗ₖ CFC.log ω.val)) =
      Matrix.trace (ω.val * CFC.log ω.val) :=
    (Matrix.trace_partialTraceLeft_mul (CFC.log ω.val) σ.val).symm
  rw [quantumRelativeEntropy_eq_trace_mul_log_sub, hlog, h3, h1, h2]
  ring

/-- **Relative-entropy form of conditional mutual information**:
`I(A:C|B) = D(ρ_ABC ‖ 1_A ⊗ ρ_BC) - D(ρ_AB ‖ 1_A ⊗ ρ_B)`. Valid for every state; in
particular for full-rank ones. -/
theorem conditionalMutualInfo_eq_relEnt (ρ : QState (A × B × C)) :
    conditionalMutualInfo ρ =
      quantumRelativeEntropy ρ.val ((1 : Operator A) ⊗ₖ (marginalBC ρ).val) -
        quantumRelativeEntropy (marginalAB ρ).val
          ((1 : Operator A) ⊗ₖ (marginalB ρ).val) := by
  have h1 := relEnt_one_kron_marginal ρ
  have h2 := relEnt_one_kron_marginal (marginalAB ρ)
  change quantumRelativeEntropy ρ.val ((1 : Operator A) ⊗ₖ (marginalBC ρ).val) = _ at h1
  change quantumRelativeEntropy (marginalAB ρ).val ((1 : Operator A) ⊗ₖ (marginalB ρ).val) = _
    at h2
  rw [h1, h2]
  unfold conditionalMutualInfo
  change _ = entropy (marginalBC ρ) - entropy ρ - (entropy (marginalB ρ) - entropy (marginalAB ρ))
  ring

/-! ### Full-rank perturbation -/

/-- `(1 - ε) X + (ε / d) · 1` on matrices, with `d = |A|`. -/
def mixId (ε : ℝ) (X : Operator A) : Operator A :=
  (1 - ε) • X + (ε / (Fintype.card A : ℝ)) • (1 : Operator A)

/-- The maximally mixed state `1 / |A|`. -/
def maximallyMixed (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] : QState A where
  val := (1 / (Fintype.card A : ℝ)) • (1 : Operator A)
  positive := by
    have : (0 : ℝ) ≤ 1 / (Fintype.card A : ℝ) := by positivity
    exact Matrix.PosSemidef.one.smul this
  trace_one := by
    have hc : (Fintype.card A : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [Matrix.trace_smul, hc]

/-- Clamp a real number to `[0, 1]`. -/
def clampUnit (ε : ℝ) : ℝ := min 1 (max 0 ε)

theorem clampUnit_nonneg (ε : ℝ) : 0 ≤ clampUnit ε := by
  unfold clampUnit; exact le_min zero_le_one (le_max_left _ _)

theorem clampUnit_le_one (ε : ℝ) : clampUnit ε ≤ 1 := min_le_left _ _

theorem clampUnit_of_mem {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : clampUnit ε = ε := by
  unfold clampUnit; rw [max_eq_right h0, min_eq_right h1]

/-- The perturbation `(1 - ε) ρ + ε · 1/d` of a state (for `ε` outside `[0,1]`, `ε` is
clamped). -/
def perturb [Nonempty A] (ρ : QState A) (ε : ℝ) : QState A :=
  ρ.mix (maximallyMixed A) (1 - clampUnit ε) (clampUnit ε)
    (sub_nonneg.mpr (clampUnit_le_one ε)) (clampUnit_nonneg ε) (by ring)

theorem perturb_val [Nonempty A] (ρ : QState A) (ε : ℝ) :
    (perturb ρ ε).val = mixId (clampUnit ε) ρ.val := by
  unfold perturb mixId QState.mix maximallyMixed
  simp only [div_eq_mul_inv, one_mul, smul_smul]

theorem perturb_val_of_mem [Nonempty A] (ρ : QState A) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (perturb ρ ε).val = (1 - ε) • ρ.val + (ε / (Fintype.card A : ℝ)) • (1 : Operator A) := by
  rw [perturb_val, clampUnit_of_mem h0 h1]; rfl

/-- The perturbation of a state is positive definite for `0 < ε ≤ 1`. -/
theorem perturb_posDef [Nonempty A] (ρ : QState A) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (perturb ρ ε).val.PosDef := by
  rw [perturb_val_of_mem ρ h0.le h1]
  have hc : (0 : ℝ) < ε / (Fintype.card A : ℝ) := by
    have : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    positivity
  have h2 : (((ε / (Fintype.card A : ℝ)) • (1 : Operator A)).PosDef) :=
    Matrix.PosDef.one.smul hc
  exact Matrix.PosDef.posSemidef_add (ρ.positive.smul (sub_nonneg.mpr h1)) h2

/-- The perturbation tends to the state as `ε → 0⁺` (in fact as `ε → 0`). -/
theorem tendsto_perturb_val [Nonempty A] (ρ : QState A) :
    Tendsto (fun ε : ℝ => (perturb ρ ε).val) (𝓝 0) (𝓝 ρ.val) := by
  have hcl : Continuous clampUnit := by
    unfold clampUnit; fun_prop
  have hc : Continuous (fun ε : ℝ => mixId (clampUnit ε) ρ.val) := by
    unfold mixId
    have := hcl
    fun_prop
  have h0 : mixId (clampUnit 0) ρ.val = ρ.val := by
    rw [clampUnit_of_mem le_rfl zero_le_one]; simp [mixId]
  have := hc.tendsto 0
  rw [h0] at this
  simpa [perturb_val] using this

/-- Along `ε → 0⁺` the perturbed states converge to `ρ`, so `S`, hence the conditional
mutual information, converge. -/
theorem tendsto_conditionalMutualInfo_perturb {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Nonempty A] [Nonempty B] [Nonempty C] (ρ : QState (A × B × C)) :
    Tendsto (fun ε : ℝ => conditionalMutualInfo (perturb ρ ε)) (𝓝[>] 0)
      (𝓝 (conditionalMutualInfo ρ)) :=
  (tendsto_conditionalMutualInfo ((tendsto_perturb_val ρ).mono_left nhdsWithin_le_nhds))

section Marginals

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype β] in
theorem partialTraceLeft_one_op :
    Matrix.partialTraceLeft (1 : Operator (α × β)) = (Fintype.card α : ℝ) • (1 : Operator β) := by
  ext i j
  simp only [Matrix.partialTraceLeft_apply, Matrix.one_apply, Prod.mk.injEq, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem partialTraceLeft_mixId [Nonempty α] (ε : ℝ) (X : Operator (α × β)) :
    Matrix.partialTraceLeft (mixId ε X) = mixId ε (Matrix.partialTraceLeft X) := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mixId
  ext i j
  have h := congrFun (congrFun (partialTraceLeft_one_op (α := α) (β := β)) i) j
  simp only [Matrix.partialTraceLeft_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.card_prod, Nat.cast_mul] at h ⊢
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, h]
  simp only [Complex.real_smul] at h ⊢
  push_cast
  field_simp

theorem partialTraceRight_mixId [Nonempty β] (ε : ℝ) (X : Operator (α × β)) :
    Matrix.partialTraceRight (mixId ε X) = mixId ε (Matrix.partialTraceRight X) := by
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mixId
  ext i j
  have h := congrFun (congrFun (Matrix.partialTraceRight_one (α := α) (β := β)) i) j
  simp only [Matrix.partialTraceRight_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.card_prod, Nat.cast_mul] at h ⊢
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, h]
  simp only [Complex.real_smul] at h ⊢
  push_cast
  field_simp

end Marginals

theorem pAB_mixId [Nonempty C] (ε : ℝ) (X : Operator (A × B × C)) :
    pAB (mixId ε X) = mixId ε (pAB X) := by
  unfold pAB
  have : (mixId ε X).submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) =
      mixId ε (X.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C)) := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    by_cases h : a = a' ∧ b = b' ∧ c = c'
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp [mixId, Matrix.one_apply, mul_assoc]
    · have h' : ¬ ((a, b), c) = ((a', b'), c') := by
        simpa [Prod.ext_iff, and_assoc] using h
      simp [mixId, Matrix.one_apply, Prod.ext_iff, and_assoc, h]
  rw [this, partialTraceRight_mixId]

theorem pBC_mixId [Nonempty A] (ε : ℝ) (X : Operator (A × B × C)) :
    pBC (mixId ε X) = mixId ε (pBC X) := partialTraceLeft_mixId ε X

theorem pB_mixId [Nonempty A] [Nonempty C] (ε : ℝ) (X : Operator (A × B × C)) :
    pB (mixId ε X) = mixId ε (pB X) := by
  unfold pB
  rw [pAB_mixId, partialTraceLeft_mixId]

/-- The `AB` marginal of the perturbation is the perturbation of the `AB` marginal. -/
theorem marginalAB_perturb [Nonempty A] [Nonempty B] [Nonempty C]
    (ρ : QState (A × B × C)) (ε : ℝ) :
    marginalAB (perturb ρ ε) = perturb (marginalAB ρ) ε := by
  apply QState.ext
  rw [marginalAB_val', perturb_val, perturb_val, pAB_mixId, marginalAB_val']

/-- The `BC` marginal of the perturbation is the perturbation of the `BC` marginal. -/
theorem marginalBC_perturb [Nonempty A] [Nonempty B] [Nonempty C]
    (ρ : QState (A × B × C)) (ε : ℝ) :
    marginalBC (perturb ρ ε) = perturb (marginalBC ρ) ε := by
  apply QState.ext
  rw [marginalBC_val', perturb_val, perturb_val, pBC_mixId, marginalBC_val']

/-- The `B` marginal of the perturbation is the perturbation of the `B` marginal. -/
theorem marginalB_perturb [Nonempty A] [Nonempty B] [Nonempty C]
    (ρ : QState (A × B × C)) (ε : ℝ) :
    marginalB (perturb ρ ε) = perturb (marginalB ρ) ε := by
  apply QState.ext
  rw [marginalB_val', perturb_val, perturb_val, pB_mixId, marginalB_val']

end ExtendibilityPaper.Recovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Recovery.continuousOn_entropyMat,
      ``ExtendibilityPaper.Recovery.tendsto_conditionalMutualInfo,
      ``ExtendibilityPaper.Recovery.conditionalMutualInfo_eq_relEnt,
      ``ExtendibilityPaper.Recovery.perturb_posDef,
      ``ExtendibilityPaper.Recovery.tendsto_conditionalMutualInfo_perturb,
      ``ExtendibilityPaper.Recovery.marginalAB_perturb,
      ``ExtendibilityPaper.Recovery.marginalBC_perturb,
      ``ExtendibilityPaper.Recovery.marginalB_perturb] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
