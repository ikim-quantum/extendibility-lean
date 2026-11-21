import ExtendibilityPaper.Quantum.LocalPurifiabilityBasic
import ExtendibilityPaper.Quantum.LocalPurifiabilitySupport
import ExtendibilityPaper.Quantum.LocalPurifiabilityHamiltonian
import ExtendibilityPaper.Quantum.LocalPurifiabilityEntropy
import ExtendibilityPaper.Quantum.LocalPurifiabilityRecovery

/-! Equivalent support formulations of local purifiability, including the
manuscript's consistency-to-support-to-marginal implication. -/

noncomputable section

open Matrix
open scoped ComplexOrder Kronecker

namespace ExtendibilityPaper

variable {B C : Type*}
variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

theorem canonicalPurification_isPure (σ : QState (B × C)) :
    LocalPurifiabilityEntropy.IsPure σ.purification :=
  ⟨purificationVector _, rfl⟩

/-- Repairing the canonical purification is exactly its quantum Markov property. -/
theorem locallyPurifiable_iff_purificationMarkov (σ : QState (B × C)) :
    LocallyPurifiable σ ↔ IsMarkov σ.purification.val
      σ.purification.positive.isHermitian := by
  rw [isMarkov_iff_exists_right_recovery]
  unfold LocallyPurifiable LocallyRecoverable
  apply exists_congr
  intro R
  change idTensorMapLM (R.toLinearMap.comp partialTraceRightLM) (canonicalPurification σ) =
      idTensorMapLM LinearMap.id (canonicalPurification σ) ↔ _
  rw [idTensorMapLM_comp, idTensorMapLM_id]
  rfl

theorem purification_marginalAC (σ : QState (B × C)) :
    (LocalPurifiabilityEntropy.marginalAC σ.purification).val =
      idTensorMap (QChannel.traceLeft B C).toLinearMap (canonicalPurification σ) := by
  ext ⟨a,c⟩ ⟨a',c'⟩
  change (∑ b, canonicalPurification σ (a,b,c) (a',b,c')) =
    ((QChannel.traceLeft B C).toLinearMap
      (bipartiteBlock (canonicalPurification σ) a a')) c c'
  rw [QChannel.traceLeft_apply]
  rfl

theorem purification_marginalBC (σ : QState (B × C)) :
    MarkovTensor.marginalBC σ.purification = σ := by
  apply QState.ext
  exact canonicalPurification_marginal σ

/-- The central equivalence of `def:loc_puri`: local quantum repair iff the
purifying system and the interior are independent. -/
theorem locallyPurifiable_iff_purificationDecoupled (σ : QState (B × C)) :
    LocallyPurifiable σ ↔ PurificationDecoupled σ := by
  rw [locallyPurifiable_iff_purificationMarkov,
    (canonicalPurification_isPure σ).isMarkov_iff_product_marginalAC]
  have hleft := congrArg QState.val
    (LocalPurifiabilityEntropy.marginalAC_left σ.purification)
  have hright := congrArg QState.val
    (LocalPurifiabilityEntropy.marginalAC_right σ.purification)
  rw [purification_marginalBC] at hright
  change partialTraceRight (LocalPurifiabilityEntropy.marginalAC σ.purification).val =
    partialTraceRight (canonicalPurification σ) at hleft
  change partialTraceLeft (LocalPurifiabilityEntropy.marginalAC σ.purification).val =
    partialTraceLeft σ.val at hright
  rw [hleft, hright, purification_marginalAC]
  simp only [PurificationDecoupled, purifiabilityMarginal, QChannel.mapState,
    QChannel.traceLeft_apply]

/-- The nonnegative entropy defect appearing in axiom A0. -/
def a0Defect (σ : QState (B × C)) : ℝ :=
  entropy σ + entropy (purifiabilityMarginal σ) -
    entropy ((QChannel.traceRight B C).mapState σ)

theorem purification_marginalB (σ : QState (B × C)) :
    marginalB σ.purification = (QChannel.traceRight B C).mapState σ := by
  apply QState.ext
  change partialTraceLeft (MarkovTensor.marginalAB σ.purification).val =
    partialTraceRight σ.val
  rw [← canonicalPurification_marginal σ]
  ext i j
  change (∑ a, ∑ c, canonicalPurification σ (a,i,c) (a,j,c)) =
    ∑ c, ∑ a, canonicalPurification σ (a,i,c) (a,j,c)
  exact Finset.sum_comm

/-- A0 is the CMI of the actual canonical purification, not a new entropy axiom. -/
theorem conditionalMutualInfo_purification_eq_a0Defect (σ : QState (B × C)) :
    conditionalMutualInfo σ.purification = a0Defect σ := by
  rw [(canonicalPurification_isPure σ).conditionalMutualInfo_eq_A0,
    purification_marginalBC, purification_marginalB]
  have hC : MarkovTensor.discardLeftChannel.mapState σ = purifiabilityMarginal σ := by
    apply QState.ext
    exact (QChannel.traceLeft_apply σ.val).symm
  rw [hC]
  rfl

theorem a0Defect_nonneg (σ : QState (B × C)) : 0 ≤ a0Defect σ := by
  rw [← conditionalMutualInfo_purification_eq_a0Defect]
  exact conditionalMutualInfo_nonneg σ.purification

/-- Local purifiability is exactly axiom A0 in its numerical entropy form. -/
theorem locallyPurifiable_iff_a0 (σ : QState (B × C)) :
    LocallyPurifiable σ ↔ a0Defect σ = 0 := by
  rw [locallyPurifiable_iff_purificationMarkov,
    ← conditionalMutualInfo_eq_zero_iff,
    conditionalMutualInfo_purification_eq_a0Defect]

/-- Conditions (3) and (4): a purification repair is equivalent to repair
of every density matrix in the reference support, using the same channel. -/
theorem locallyPurifiable_iff_supportedRepair (σ : QState (B × C)) :
    LocallyPurifiable σ ↔ SupportedRepair σ := by
  unfold LocallyPurifiable LocallyRecoverable SupportedRepair
  apply exists_congr
  intro R
  rw [RecoveryFor, purification_test_iff_supported_states]
  constructor
  · intro h τ hs
    apply QState.ext
    exact h τ hs
  · intro h τ hs
    exact congrArg QState.val (h τ hs)

/-- Conditions (1) and (5): decoupling the purifier is equivalent to a fixed
`C` marginal on every density matrix in the reference support. -/
theorem purificationDecoupled_iff_fixedSupportedMarginal (σ : QState (B × C)) :
    PurificationDecoupled σ ↔ FixedSupportedMarginal σ := by
  rw [purificationDecoupled_iff_test, purification_test_iff_supported_states]
  constructor
  · intro h τ hs
    apply QState.ext
    have hh := h τ hs
    simpa only [replacementMap_apply, τ.trace_one, one_smul,
      purifiabilityMarginal, QChannel.mapState] using hh

  · intro h τ hs
    have hh := congrArg QState.val (h τ hs)
    simpa only [replacementMap_apply, τ.trace_one, one_smul,
      purifiabilityMarginal, QChannel.mapState] using hh

/-- All four quantum conditions (1), (3), (4), (5) are equivalent. -/
theorem locallyPurifiable_iff_fixedSupportedMarginal (σ : QState (B × C)) :
    LocallyPurifiable σ ↔ FixedSupportedMarginal σ :=
  (locallyPurifiable_iff_purificationDecoupled σ).trans
    (purificationDecoupled_iff_fixedSupportedMarginal σ)

theorem LocallyPurifiable.marginal_eq_of_supported {σ : QState (B × C)}
    (h : LocallyPurifiable σ) (τ : QState (B × C)) (hs : τ.SupportedBy σ) :
    purifiabilityMarginal τ = purifiabilityMarginal σ :=
  (locallyPurifiable_iff_fixedSupportedMarginal σ).mp h τ hs

/-- The second implication in `cor:supp_puri`, without demanding that the
whole joint state equal the reference. -/
theorem PurificationDecoupled.marginal_eq_of_supported {σ : QState (B × C)}
    (h : PurificationDecoupled σ) (τ : QState (B × C)) (hs : τ.SupportedBy σ) :
    purifiabilityMarginal τ = purifiabilityMarginal σ :=
  (purificationDecoupled_iff_fixedSupportedMarginal σ).mp h τ hs

/-- The two implications of `cor:supp_puri`, expressed as an exact chain. -/
theorem consistency_support_marginal {σ : QState (B × C)}
    (h : PurificationDecoupled σ) (τ : QState (B × C)) :
    (τ = σ → τ.SupportedBy σ) ∧
      (τ.SupportedBy σ → purifiabilityMarginal τ = purifiabilityMarginal σ) := by
  constructor
  · intro heq
    subst τ
    exact σ.positive.isHermitian.supportProj_mul_self
  · exact h.marginal_eq_of_supported τ

/-- The support Hamiltonian realizes the fixed interior marginal as an exact
local indistinguishability property of all its zero-energy states. -/
theorem PurificationDecoupled.ground_marginal {σ : QState (B × C)}
    (h : PurificationDecoupled σ) (τ : QState (B × C))
    (hzero : energy (supportHamiltonian σ) τ = 0) :
    purifiabilityMarginal τ = purifiabilityMarginal σ :=
  ((purificationDecoupled_iff_fixedSupportedMarginal σ).mp h).ground_marginal τ hzero

/-- Local purifiability produces an explicit positive frustration-free
Hamiltonian whose ground states have the reference interior marginal. -/
theorem LocallyPurifiable.ground_marginal {σ : QState (B × C)}
    (h : LocallyPurifiable σ) (τ : QState (B × C))
    (hzero : energy (supportHamiltonian σ) τ = 0) :
    purifiabilityMarginal τ = purifiabilityMarginal σ :=
  ((locallyPurifiable_iff_fixedSupportedMarginal σ).mp h).ground_marginal τ hzero

end ExtendibilityPaper
