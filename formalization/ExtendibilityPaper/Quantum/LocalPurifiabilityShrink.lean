import ExtendibilityPaper.Quantum.LocalPurifiabilityPurifications

/-!
# Moving interior degrees of freedom into the boundary

If the whole interior is decoupled from every exterior extension, so is any
smaller interior.  Applying this to a purification of the regrouped state
proves monotonicity without any assumption on ranks or product structure
inside the boundary.
-/

noncomputable section

open Matrix ExtendibilityPaper.MarkovTensor
open scoped ComplexOrder Kronecker

namespace ExtendibilityPaper

variable {B C₁ C₂ : Type*}
variable [Fintype B] [DecidableEq B] [Fintype C₁] [DecidableEq C₁]
variable [Fintype C₂] [DecidableEq C₂]

/-- Moving part of a locally purifiable interior into its boundary preserves
local purifiability of the remaining interior. -/
theorem LocallyPurifiable.shrink_interior {σ : QState (B × C₁ × C₂)}
    (h : LocallyPurifiable σ) : LocallyPurifiable (groupLeft σ) := by
  let E := (B × C₁) × C₂
  let ρ : QState (E × B × C₁ × C₂) :=
    relabel ((Equiv.refl E).prodCongr (Equiv.prodAssoc B C₁ C₂))
      (groupLeft σ).purification
  have hBC : marginalBC ρ = σ := by
    apply QState.ext
    ext ⟨b, c₁, c₂⟩ ⟨b', c₁', c₂'⟩
    exact congrArg (fun M => M ((b, c₁), c₂) ((b', c₁'), c₂'))
      (canonicalPurification_marginal (groupLeft σ))
  have hdec := h.decouples_extension ρ hBC
  have href : partialTraceRight ρ.val =
      partialTraceRight (canonicalPurification (groupLeft σ)) := by
    ext i j
    change (∑ bc : B × C₁ × C₂,
      canonicalPurification (groupLeft σ) (i, ((bc.1, bc.2.1), bc.2.2))
        (j, ((bc.1, bc.2.1), bc.2.2))) =
      ∑ bc : (B × C₁) × C₂,
        canonicalPurification (groupLeft σ) (i, bc) (j, bc)
    simp only [Fintype.sum_prod_type]
  have hC : partialTraceLeft (purifiabilityMarginal σ).val =
      (purifiabilityMarginal (groupLeft σ)).val := by
    ext c c'
    change (∑ c₁ : C₁, ∑ b : B, σ.val (b, c₁, c) (b, c₁, c')) =
      ∑ bc : B × C₁, σ.val (bc.1, bc.2, c) (bc.1, bc.2, c')
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  apply (locallyPurifiable_iff_purificationDecoupled (groupLeft σ)).mpr
  unfold PurificationDecoupled
  rw [← href, ← hC]
  calc
    _ = idTensorMap (QChannel.traceLeft C₁ C₂).toLinearMap
        (idTensorMap (QChannel.traceLeft B (C₁ × C₂)).toLinearMap ρ.val) := by
      ext ⟨i, c⟩ ⟨j, c'⟩
      change (∑ bc : B × C₁, canonicalPurification (groupLeft σ)
        (i, (bc, c)) (j, (bc, c'))) =
        ∑ c₁ : C₁, ∑ b : B, canonicalPurification (groupLeft σ)
          (i, ((b, c₁), c)) (j, ((b, c₁), c'))
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    _ = _ := by
      rw [hdec, idTensorMap_kronecker, QChannel.traceLeft_apply]

end ExtendibilityPaper
