import ExtendibilityPaper.Quantum.FiniteSystemGates
import ExtendibilityPaper.Quantum.LocalRecovery

/-!
Recovery on a local finite region acts correctly on the entire physical exterior.
The tensor identities in this file connect the purification criterion to genuine
spin-system restriction maps, without assuming any reconstruction equation.
-/

noncomputable section
open scoped BigOperators
open Matrix

namespace ExtendibilityPaper.FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {D P K L : Finset Ω}

/-- The discarded coordinates of a local restriction, with its exterior retained. -/
def unionSubregionDiscard (hDP : Disjoint D P) (_hKP : K ⊆ P) :
    Basis H ((D ∪ P) \ (D ∪ K)) ≃ Basis H (P \ K) where
  toFun z := fun i => z ⟨i.val, by
    rcases Finset.mem_sdiff.mp i.property with ⟨hiP, hiK⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right D hiP, ?_⟩
    intro hi
    rcases Finset.mem_union.mp hi with hiD | hiK'
    · exact Finset.disjoint_left.mp hDP hiD hiP
    · exact hiK hiK'⟩
  invFun z := fun i => z ⟨i.val, by
    rcases Finset.mem_sdiff.mp i.property with ⟨hi, hnot⟩
    have hiD : i.val ∉ D := fun hiD => hnot (Finset.mem_union_left K hiD)
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hi).resolve_left hiD, ?_⟩
    exact fun hiK => hnot (Finset.mem_union_right D hiK)⟩
  left_inv _z := rfl
  right_inv _z := rfl

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
theorem unionSubregion_paste (hDP : Disjoint D P) (hKP : K ⊆ P)
    (d : Basis H D) (k : Basis H K) (z : Basis H (P \ K)) :
    paste (Finset.union_subset_union (Finset.Subset.refl D) hKP)
      ((unionSplit (hDP.mono_right hKP)).symm (d, k))
      ((unionSubregionDiscard hDP hKP).symm z) =
      (unionSplit hDP).symm (d, paste hKP k z) := by
  funext i
  by_cases hiD : i.val ∈ D
  · simp [paste, unionSplit, Finset.mem_union, hiD]
  · by_cases hiK : i.val ∈ K
    · simp [paste, unionSplit, Finset.mem_union, hiD, hiK]
    · simp [paste, unionSplit, unionSubregionDiscard, Finset.mem_union, hiD, hiK]

/-- Local physical restriction commutes with the entire exterior tensor factor. -/
theorem restriction_union_subregion (hDP : Disjoint D P) (hKP : K ⊆ P)
    (X : Operator (Basis H (D ∪ P))) :
    (QChannel.reindex (unionSplit (hDP.mono_right hKP))).toLinearMap
      ((restriction (Finset.union_subset_union (Finset.Subset.refl D) hKP)).toLinearMap X) =
    ((restriction hKP).ancilla (Basis H D)).toLinearMap
      ((QChannel.reindex (unionSplit hDP)).toLinearMap X) := by
  ext ⟨d, k⟩ ⟨d', k'⟩
  change (restriction _).toLinearMap X
    ((unionSplit (hDP.mono_right hKP)).symm (d, k))
    ((unionSplit (hDP.mono_right hKP)).symm (d', k')) =
    (restriction hKP).toLinearMap
      (bipartiteBlock ((QChannel.reindex (unionSplit hDP)).toLinearMap X) d d') k k'
  simp only [restriction_apply]
  change (∑ z, X (paste _ ((unionSplit _).symm (d, k)) z)
      (paste _ ((unionSplit _).symm (d', k')) z)) =
    ∑ z : Basis H (P \ K), X ((unionSplit hDP).symm (d, paste hKP k z))
      ((unionSplit hDP).symm (d', paste hKP k' z))
  have hs := Equiv.sum_comp (unionSubregionDiscard (H := H) hDP hKP).symm
    (fun z => X (paste (Finset.union_subset_union (Finset.Subset.refl D) hKP)
      ((unionSplit (hDP.mono_right hKP)).symm (d, k)) z)
      (paste (Finset.union_subset_union (Finset.Subset.refl D) hKP)
        ((unionSplit (hDP.mono_right hKP)).symm (d', k')) z))
  simp_rw [unionSubregion_paste] at hs
  exact hs.symm

/-- A local purification recovery channel recovers the entire finite exterior jointly. -/
theorem recovery_on_union (hDP : Disjoint D P) (hKP : K ⊆ P) (hLP : L ⊆ P)
    {σ : QState (Basis H P)} {R : QChannel (Basis H K) (Basis H L)}
    (hR : RecoveryFor σ (restriction hKP) (restriction hLP) R)
    (ρ : QState (Basis H (D ∪ P)))
    (hρ : restrictState Finset.subset_union_right ρ = σ) :
    (extendOnUnion (hDP.mono_right hKP) (hDP.mono_right hLP) R).mapState
      (restrictState (Finset.union_subset_union (Finset.Subset.refl D) hKP) ρ) =
    restrictState (Finset.union_subset_union (Finset.Subset.refl D) hLP) ρ := by
  let τ := (QChannel.reindex (unionSplit hDP)).mapState ρ
  have hτ : partialTraceLeft τ.val = σ.val := by
    exact (restriction_union_right hDP ρ.val).symm.trans (congrArg QState.val hρ)
  have hh := hR.on_extension τ.val τ.positive hτ
  apply QState.ext
  apply reindex_injective (unionSplit (H := H) (hDP.mono_right hLP))
  change (QChannel.reindex (unionSplit (hDP.mono_right hLP))).toLinearMap
    ((extendOnUnion (hDP.mono_right hKP) (hDP.mono_right hLP) R).toLinearMap
      ((restriction (Finset.union_subset_union (Finset.Subset.refl D) hKP)).toLinearMap ρ.val)) =
    (QChannel.reindex (unionSplit (hDP.mono_right hLP))).toLinearMap
      ((restriction (Finset.union_subset_union (Finset.Subset.refl D) hLP)).toLinearMap ρ.val)
  rw [extendOnUnion_tensor, restriction_union_subregion hDP hKP,
    restriction_union_subregion hDP hLP]
  exact hh

end ExtendibilityPaper.FiniteSystem
