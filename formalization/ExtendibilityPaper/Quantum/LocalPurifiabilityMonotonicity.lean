import ExtendibilityPaper.Quantum.LocalPurifiabilityPurifications

/-! Enlarging the boundary preserves local purifiability, for arbitrary
correlations in the enlarged state. The proof uses actual SSA and A0. -/

noncomputable section

open Matrix ExtendibilityPaper.MarkovTensor
open scoped ComplexOrder

namespace ExtendibilityPaper

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- Adding an arbitrarily correlated exterior system to the boundary preserves
purifiability of the interior. This is the ambient-enlargement part of A0
monotonicity; no product-extension assumption is made. -/
theorem LocallyPurifiable.enlarge_boundary {σ : QState (B × C)}
    (h : LocallyPurifiable σ) (ρ : QState (A × B × C))
    (hBC : marginalBC ρ = σ) : LocallyPurifiable (groupLeft ρ) := by
  apply (locallyPurifiable_iff_a0 (groupLeft ρ)).mpr
  have hA0 := (locallyPurifiable_iff_a0 σ).mp h
  have hSSA := entropy_strongSubadditivity ρ
  rw [hBC, marginalB_eq_of_marginalBC ρ σ hBC] at hSSA
  have hnonneg := a0Defect_nonneg (groupLeft ρ)
  have hC : purifiabilityMarginal (groupLeft ρ) = purifiabilityMarginal σ := by
    have he := LocalPurifiabilityEntropy.groupLeft_right ρ
    rw [hBC] at he
    apply QState.ext
    simpa only [purifiabilityMarginal, QChannel.mapState, QChannel.traceLeft_apply,
      discardLeftChannel, discardLeft_apply] using congrArg QState.val he
  have hAB : (QChannel.traceRight (A × B) C).mapState (groupLeft ρ) = marginalAB ρ := by
    apply QState.ext
    rfl
  have hent : entropy (groupLeft ρ) = entropy ρ :=
    entropy_relabel (Equiv.prodAssoc A B C).symm ρ
  have heq : a0Defect (groupLeft ρ) =
      entropy ρ + entropy (purifiabilityMarginal σ) - entropy (marginalAB ρ) := by
    simp only [a0Defect, hC, hAB, hent]
  unfold a0Defect at hA0
  rw [heq] at hnonneg ⊢
  linarith

/-- Every positive component of a locally purifiable mixture remains locally
purifiable, with the same reference interior marginal. -/
theorem LocallyPurifiable.mixture_components {I : Type*} [Fintype I]
    {σ : QState (B × C)} (h : LocallyPurifiable σ)
    (τ : I → QState (B × C)) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hmix : ∑ i, p i • (τ i).val = σ.val) (i : I) (hi : 0 < p i) :
    LocallyPurifiable (τ i) ∧ purifiabilityMarginal (τ i) = purifiabilityMarginal σ := by
  have hs := QState.supportedBy_of_mixture σ τ p hp hmix i hi
  exact ⟨h.of_supported hs, h.marginal_eq_of_supported (τ i) hs⟩

end ExtendibilityPaper
