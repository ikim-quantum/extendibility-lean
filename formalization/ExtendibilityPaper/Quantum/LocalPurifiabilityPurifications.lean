import ExtendibilityPaper.Quantum.LocalPurifiability

/-! The local purifiability conditions are independent of the chosen
purification, including nonminimal purifications. -/

noncomputable section

open Matrix ExtendibilityPaper.MarkovTensor
open scoped ComplexOrder Kronecker

namespace ExtendibilityPaper

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

theorem marginalB_eq_of_marginalBC (ρ : QState (A × B × C))
    (σ : QState (B × C)) (hBC : marginalBC ρ = σ) :
    marginalB ρ = (QChannel.traceRight B C).mapState σ := by
  apply QState.ext
  have he := congrArg QState.val hBC
  change partialTraceLeft (marginalAB ρ).val = partialTraceRight σ.val
  change partialTraceLeft ρ.val = σ.val at he
  rw [← he]
  ext i j
  change (∑ a, ∑ c, ρ.val (a,i,c) (a,j,c)) =
    ∑ c, ∑ a, ρ.val (a,i,c) (a,j,c)
  exact Finset.sum_comm

/-- Any actual pure extension gives exactly the same numerical A0 defect. -/
theorem conditionalMutualInfo_eq_a0Defect_of_purification
    (ρ : QState (A × B × C)) (hρ : LocalPurifiabilityEntropy.IsPure ρ)
    (σ : QState (B × C)) (hBC : marginalBC ρ = σ) :
    conditionalMutualInfo ρ = a0Defect σ := by
  rw [hρ.conditionalMutualInfo_eq_A0, hBC, marginalB_eq_of_marginalBC ρ σ hBC]
  have hC : discardLeftChannel.mapState σ = purifiabilityMarginal σ := by
    apply QState.ext
    exact (QChannel.traceLeft_apply σ.val).symm
  rw [hC]
  rfl

/-- Condition (1) in the manuscript holds for any choice of purification,
with arbitrary finite purifying system and without minimality assumptions. -/
theorem locallyPurifiable_iff_product_of_purification
    (σ : QState (B × C)) (ρ : QState (A × B × C))
    (hρ : LocalPurifiabilityEntropy.IsPure ρ) (hBC : marginalBC ρ = σ) :
    LocallyPurifiable σ ↔
      (LocalPurifiabilityEntropy.marginalAC ρ).val =
        partialTraceRight (LocalPurifiabilityEntropy.marginalAC ρ).val ⊗ₖ
          partialTraceLeft (LocalPurifiabilityEntropy.marginalAC ρ).val := by
  rw [locallyPurifiable_iff_a0,
    ← conditionalMutualInfo_eq_a0Defect_of_purification ρ hρ σ hBC,
    conditionalMutualInfo_eq_zero_iff, hρ.isMarkov_iff_product_marginalAC]

/-- Condition (3), too, can be tested using any purification. -/
theorem locallyPurifiable_iff_recovery_of_purification
    (σ : QState (B × C)) (ρ : QState (A × B × C))
    (hρ : LocalPurifiabilityEntropy.IsPure ρ) (hBC : marginalBC ρ = σ) :
    LocallyPurifiable σ ↔
      ∃ R : QChannel B (B × C), idTensorMapLM R.toLinearMap (marginalAB ρ).val = ρ.val := by
  rw [locallyPurifiable_iff_a0,
    ← conditionalMutualInfo_eq_a0Defect_of_purification ρ hρ σ hBC,
    conditionalMutualInfo_eq_zero_iff, isMarkov_iff_exists_right_recovery]
  rfl

/-- Local purifiability decouples `C` from every external correlated extension,
not only from a chosen purifying system. -/
theorem LocallyPurifiable.decouples_extension {σ : QState (B × C)}
    (h : LocallyPurifiable σ) (ρ : QState (A × B × C))
    (hBC : marginalBC ρ = σ) :
    idTensorMap (QChannel.traceLeft B C).toLinearMap ρ.val =
      partialTraceRight ρ.val ⊗ₖ (purifiabilityMarginal σ).val :=
  ((locallyPurifiable_iff_purificationDecoupled σ).mp h).on_extension ρ
    (congrArg QState.val hBC)

end ExtendibilityPaper
