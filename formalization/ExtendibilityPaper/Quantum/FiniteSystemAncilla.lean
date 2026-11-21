import ExtendibilityPaper.Quantum.FiniteSystemRecovery

/-! Finite-region recovery preserving a jointly correlated external ancilla. -/

noncomputable section
open scoped BigOperators
open Matrix

namespace ExtendibilityPaper.FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {D P K L : Finset Ω}
variable (A : Type*) [Fintype A] [DecidableEq A]

/-- Physical restrictions compose equally in the presence of an arbitrary ancilla. -/
theorem restriction_comp_ancilla {s t u : Finset Ω} (hts : t ⊆ s) (hut : u ⊆ t)
    (X : Operator (A × Basis H s)) :
    ((restriction hut).ancilla A).toLinearMap (((restriction hts).ancilla A).toLinearMap X) =
      ((restriction (hut.trans hts)).ancilla A).toLinearMap X := by
  have hc := idTensorMapLM_comp (δ := A)
    (restriction (H := H) hts).toLinearMap (restriction hut).toLinearMap
  rw [restriction_comp_linearMap] at hc
  exact (congrArg (fun F : Operator (A × Basis H s) →ₗ[ℂ] Operator (A × Basis H u) => F X) hc).symm

theorem restriction_comp_ancilla_state {s t u : Finset Ω} (hts : t ⊆ s) (hut : u ⊆ t)
    (ρ : QState (A × Basis H s)) :
    ((restriction hut).ancilla A).mapState (((restriction hts).ancilla A).mapState ρ) =
      ((restriction (hut.trans hts)).ancilla A).mapState ρ := by
  apply QState.ext
  exact restriction_comp_ancilla A hts hut ρ.val

/-- Group an arbitrary ancilla jointly with the physical exterior. -/
def unionSplitAncilla (hDP : Disjoint D P) :
    A × Basis H (D ∪ P) ≃ (A × Basis H D) × Basis H P :=
  (Equiv.prodCongr (Equiv.refl A) (unionSplit hDP)).trans
    (Equiv.prodAssoc A (Basis H D) (Basis H P)).symm

theorem restriction_union_subregion_ancilla (hDP : Disjoint D P) (hKP : K ⊆ P)
    (X : Operator (A × Basis H (D ∪ P))) :
    (QChannel.reindex (unionSplitAncilla A (hDP.mono_right hKP))).toLinearMap
      (((restriction (Finset.union_subset_union (Finset.Subset.refl D) hKP)).ancilla A).toLinearMap X) =
    ((restriction hKP).ancilla (A × Basis H D)).toLinearMap
      ((QChannel.reindex (unionSplitAncilla A hDP)).toLinearMap X) := by
  ext ⟨⟨a, d⟩, k⟩ ⟨⟨a', d'⟩, k'⟩
  exact congrFun (congrFun
    (restriction_union_subregion hDP hKP (bipartiteBlock X a a')) (d, k)) (d', k')

theorem extendOnUnion_tensor_ancilla (hDK : Disjoint D K) (hDL : Disjoint D L)
    (R : QChannel (Basis H K) (Basis H L)) (X : Operator (A × Basis H (D ∪ K))) :
    (QChannel.reindex (unionSplitAncilla A hDL)).toLinearMap
      (((extendOnUnion hDK hDL R).ancilla A).toLinearMap X) =
    (R.ancilla (A × Basis H D)).toLinearMap
      ((QChannel.reindex (unionSplitAncilla A hDK)).toLinearMap X) := by
  ext ⟨⟨a, d⟩, l⟩ ⟨⟨a', d'⟩, l'⟩
  exact congrFun (congrFun
    (extendOnUnion_tensor hDK hDL R (bipartiteBlock X a a')) (d, l)) (d', l')

/-- Removing the ancilla and exterior gives the actual physical patch marginal. -/
theorem unionSplitAncilla_marginal (hDP : Disjoint D P)
    (X : Operator (A × Basis H (D ∪ P))) :
    partialTraceLeft ((QChannel.reindex (unionSplitAncilla A hDP)).toLinearMap X) =
      (restriction Finset.subset_union_right).toLinearMap (partialTraceLeft X) := by
  rw [restriction_union_right hDP]
  ext p p'
  change (∑ ad : A × Basis H D,
    X (ad.1, (unionSplit hDP).symm (ad.2, p))
      (ad.1, (unionSplit hDP).symm (ad.2, p'))) =
    ∑ d : Basis H D, ∑ a : A,
      X (a, (unionSplit hDP).symm (d, p)) (a, (unionSplit hDP).symm (d, p'))
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- The same finite-region channel recovers every external ancilla jointly.
Only the local patch marginal is constrained; all exterior correlations are arbitrary. -/
theorem recovery_on_union_ancilla (hDP : Disjoint D P) (hKP : K ⊆ P) (hLP : L ⊆ P)
    {σ : QState (Basis H P)} {R : QChannel (Basis H K) (Basis H L)}
    (hR : RecoveryFor σ (restriction hKP) (restriction hLP) R)
    (ρ : QState (A × Basis H (D ∪ P)))
    (hρ : (restriction Finset.subset_union_right).toLinearMap (partialTraceLeft ρ.val) = σ.val) :
    ((extendOnUnion (hDP.mono_right hKP) (hDP.mono_right hLP) R).ancilla A).mapState
      (((restriction (Finset.union_subset_union (Finset.Subset.refl D) hKP)).ancilla A).mapState ρ) =
    ((restriction (Finset.union_subset_union (Finset.Subset.refl D) hLP)).ancilla A).mapState ρ := by
  let τ := (QChannel.reindex (unionSplitAncilla A hDP)).mapState ρ
  have hτ : partialTraceLeft τ.val = σ.val := by
    exact (unionSplitAncilla_marginal A hDP ρ.val).trans hρ
  have hh := hR.on_extension τ.val τ.positive hτ
  apply QState.ext
  apply reindex_injective (unionSplitAncilla (H := H) A (hDP.mono_right hLP))
  change (QChannel.reindex (unionSplitAncilla A (hDP.mono_right hLP))).toLinearMap
    (((extendOnUnion (hDP.mono_right hKP) (hDP.mono_right hLP) R).ancilla A).toLinearMap
      (((restriction (Finset.union_subset_union (Finset.Subset.refl D) hKP)).ancilla A).toLinearMap ρ.val)) =
    (QChannel.reindex (unionSplitAncilla A (hDP.mono_right hLP))).toLinearMap
      (((restriction (Finset.union_subset_union (Finset.Subset.refl D) hLP)).ancilla A).toLinearMap ρ.val)
  rw [extendOnUnion_tensor_ancilla, restriction_union_subregion_ancilla A hDP hKP,
    restriction_union_subregion_ancilla A hDP hLP]
  exact hh

end ExtendibilityPaper.FiniteSystem
