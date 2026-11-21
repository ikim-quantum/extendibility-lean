import ExtendibilityPaper.Quantum.LocalPurifiabilityPurifications
import ExtendibilityPaper.Quantum.LocalPurifiabilityFactorization

/-! Condition (2) of local purifiability, represented by an isometric inclusion
of `B₁ ⊗ B₂` into the boundary Hilbert space. Its orthogonal complement is
the manuscript's unused `Bᗮ` summand. No full-rank assumption is imposed. -/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace ExtendibilityPaper

variable {B C : Type*}
variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- The boundary contains two tensor factors, one carrying the mixed part and
the other purifying the interior. The remaining boundary subspace is unused. -/
def HasPurifyingSplit (σ : QState (B × C)) : Prop :=
  ∃ (n m : ℕ) (V : Matrix B (Fin n × Fin m) ℂ)
    (ρ : QState (Fin n)) (γ : QState (Fin m × C)),
    Vᴴ * V = 1 ∧ LocalPurifiabilityEntropy.IsPure γ ∧
      σ.val = LocalPurifiabilityStructure.encodedProductMap V γ ρ.val

/-- All the content of the manuscript's structural condition (2), including
the possibility of an unused boundary subspace, follows from local repair. -/
theorem LocallyPurifiable.hasPurifyingSplit {σ : QState (B × C)}
    (h : LocallyPurifiable σ) : HasPurifyingSplit σ := by
  have hproduct := (locallyPurifiable_iff_product_of_purification σ σ.purification
    (canonicalPurification_isPure σ) (purification_marginalBC σ)).mp h
  have hs := LocalPurifiabilityFactorization.exists_purifyingSplit_of_product
    σ.purification (canonicalPurification_isPure σ) hproduct
  rwa [purification_marginalBC] at hs

theorem HasPurifyingSplit.locallyPurifiable {σ : QState (B × C)}
    (h : HasPurifyingSplit σ) : LocallyPurifiable σ := by
  obtain ⟨n, m, V, ρ, γ, hV, hγ, hσ⟩ := h
  exact LocalPurifiabilityStructure.locallyPurifiable_of_isometric_structure
    V hV ρ γ hγ σ hσ

/-- The structural and operational definitions of local purifiability agree. -/
theorem locallyPurifiable_iff_hasPurifyingSplit (σ : QState (B × C)) :
    LocallyPurifiable σ ↔ HasPurifyingSplit σ :=
  ⟨LocallyPurifiable.hasPurifyingSplit, HasPurifyingSplit.locallyPurifiable⟩

/-- The five conditions in `def:loc_puri` and `prop:supp` are equivalent, with
the numerical A0 equation included explicitly. -/
theorem localPurifiability_equivalences (σ : QState (B × C)) :
    (LocallyPurifiable σ ↔ PurificationDecoupled σ) ∧
    (LocallyPurifiable σ ↔ HasPurifyingSplit σ) ∧
    (LocallyPurifiable σ ↔ SupportedRepair σ) ∧
    (LocallyPurifiable σ ↔ FixedSupportedMarginal σ) ∧
    (LocallyPurifiable σ ↔ a0Defect σ = 0) :=
  ⟨locallyPurifiable_iff_purificationDecoupled σ,
    locallyPurifiable_iff_hasPurifyingSplit σ,
    locallyPurifiable_iff_supportedRepair σ,
    locallyPurifiable_iff_fixedSupportedMarginal σ,
    locallyPurifiable_iff_a0 σ⟩

end ExtendibilityPaper
