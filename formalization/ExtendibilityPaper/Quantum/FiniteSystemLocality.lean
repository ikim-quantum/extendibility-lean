import ExtendibilityPaper.Quantum.FiniteSystemAncilla
import ExtendibilityPaper.Quantum.MarkovTensor

/-!
# Local gates commute with discarding distant exterior sites

All regions here are actual finite spin regions. Restricting the exterior
of an extended patch channel gives the same channel applied after the
corresponding input restriction. The equality holds on all operators,
and therefore also with every jointly correlated external ancilla.
-/

noncomputable section
open scoped BigOperators
open Matrix

namespace ExtendibilityPaper.FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {D J K L : Finset Ω}

/-- The discarded coordinates when only part of the exterior is retained. -/
def exteriorDiscard (hDK : Disjoint D K) (_hJD : J ⊆ D) :
    Basis H ((D ∪ K) \ (J ∪ K)) ≃ Basis H (D \ J) where
  toFun z := fun i => z ⟨i.val, by
    rcases Finset.mem_sdiff.mp i.property with ⟨hiD, hiJ⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left K hiD, ?_⟩
    intro hi
    rcases Finset.mem_union.mp hi with hiJ' | hiK
    · exact hiJ hiJ'
    · exact Finset.disjoint_left.mp hDK hiD hiK⟩
  invFun z := fun i => z ⟨i.val, by
    rcases Finset.mem_sdiff.mp i.property with ⟨hi, hnot⟩
    have hiK : i.val ∉ K := fun hiK => hnot (Finset.mem_union_right J hiK)
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hi).resolve_right hiK, ?_⟩
    exact fun hiJ => hnot (Finset.mem_union_left K hiJ)⟩
  left_inv _z := rfl
  right_inv _z := rfl

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
theorem exterior_paste (hDK : Disjoint D K) (hJD : J ⊆ D)
    (j : Basis H J) (k : Basis H K) (z : Basis H (D \ J)) :
    paste (Finset.union_subset_union hJD (Finset.Subset.refl K))
      ((unionSplit (hDK.mono_left hJD)).symm (j, k))
      ((exteriorDiscard hDK hJD).symm z) =
      (unionSplit hDK).symm (paste hJD j z, k) := by
  funext i
  by_cases hiD : i.val ∈ D
  · have hiK : i.val ∉ K := fun hiK => Finset.disjoint_left.mp hDK hiD hiK
    by_cases hiJ : i.val ∈ J
    · simp [paste, unionSplit, Finset.mem_union, hiD, hiK, hiJ]
    · simp [paste, unionSplit, exteriorDiscard, Finset.mem_union, hiD, hiK, hiJ]
  · have hiK : i.val ∈ K := (Finset.mem_union.mp i.property).resolve_left hiD
    have hiJ : i.val ∉ J := fun hiJ => hiD (hJD hiJ)
    simp [paste, unionSplit, Finset.mem_union, hiD, hiK, hiJ]

/-- Physical restriction of the exterior is the first-factor partial trace. -/
theorem restriction_union_exterior_tensor (hDK : Disjoint D K) (hJD : J ⊆ D)
    (X : Operator (Basis H (D ∪ K))) :
    (QChannel.reindex (unionSplit (hDK.mono_left hJD))).toLinearMap
      ((restriction (Finset.union_subset_union hJD (Finset.Subset.refl K))).toLinearMap X) =
    tensorMapIdLM (restriction hJD).toLinearMap
      ((QChannel.reindex (unionSplit hDK)).toLinearMap X) := by
  ext ⟨j, k⟩ ⟨j', k'⟩
  change (restriction _).toLinearMap X
    ((unionSplit (hDK.mono_left hJD)).symm (j, k))
    ((unionSplit (hDK.mono_left hJD)).symm (j', k')) =
    (restriction hJD).toLinearMap
      (bipartiteSlice ((QChannel.reindex (unionSplit hDK)).toLinearMap X) k k') j j'
  simp only [restriction_apply]
  change (∑ z, X (paste _ ((unionSplit _).symm (j, k)) z)
      (paste _ ((unionSplit _).symm (j', k')) z)) =
    ∑ z : Basis H (D \ J), X ((unionSplit hDK).symm (paste hJD j z, k))
      ((unionSplit hDK).symm (paste hJD j' z, k'))
  have hs := Equiv.sum_comp (exteriorDiscard (H := H) hDK hJD).symm
    (fun z => X (paste (Finset.union_subset_union hJD (Finset.Subset.refl K))
      ((unionSplit (hDK.mono_left hJD)).symm (j, k)) z)
      (paste (Finset.union_subset_union hJD (Finset.Subset.refl K))
        ((unionSplit (hDK.mono_left hJD)).symm (j', k')) z))
  simp_rw [exterior_paste] at hs
  exact hs.symm

/-- A local patch channel commutes with discarding any part of its exterior. -/
theorem extendOnUnion_restrict_exterior (hDK : Disjoint D K) (hDL : Disjoint D L)
    (hJD : J ⊆ D) (R : QChannel (Basis H K) (Basis H L))
    (X : Operator (Basis H (D ∪ K))) :
    (restriction (Finset.union_subset_union hJD (Finset.Subset.refl L))).toLinearMap
      ((extendOnUnion hDK hDL R).toLinearMap X) =
    (extendOnUnion (hDK.mono_left hJD) (hDL.mono_left hJD) R).toLinearMap
      ((restriction (Finset.union_subset_union hJD (Finset.Subset.refl K))).toLinearMap X) := by
  apply reindex_injective (unionSplit (H := H) (hDL.mono_left hJD))
  rw [restriction_union_exterior_tensor hDL hJD, extendOnUnion_tensor hDK hDL,
    extendOnUnion_tensor, restriction_union_exterior_tensor hDK hJD]
  exact (MarkovTensor.interchange (restriction hJD).toLinearMap R.toLinearMap
    ((QChannel.reindex (unionSplit hDK)).toLinearMap X)).symm

theorem extendOnUnion_restrict_exterior_linearMap (hDK : Disjoint D K) (hDL : Disjoint D L)
    (hJD : J ⊆ D) (R : QChannel (Basis H K) (Basis H L)) :
    (restriction (Finset.union_subset_union hJD (Finset.Subset.refl L))).toLinearMap.comp
      (extendOnUnion hDK hDL R).toLinearMap =
    (extendOnUnion (hDK.mono_left hJD) (hDL.mono_left hJD) R).toLinearMap.comp
      (restriction (Finset.union_subset_union hJD (Finset.Subset.refl K))).toLinearMap := by
  apply LinearMap.ext
  intro X
  exact extendOnUnion_restrict_exterior hDK hDL hJD R X

theorem extendOnUnion_restrict_exterior_state (hDK : Disjoint D K) (hDL : Disjoint D L)
    (hJD : J ⊆ D) (R : QChannel (Basis H K) (Basis H L))
    (ρ : QState (Basis H (D ∪ K))) :
    restrictState (Finset.union_subset_union hJD (Finset.Subset.refl L))
      ((extendOnUnion hDK hDL R).mapState ρ) =
    (extendOnUnion (hDK.mono_left hJD) (hDL.mono_left hJD) R).mapState
      (restrictState (Finset.union_subset_union hJD (Finset.Subset.refl K)) ρ) := by
  apply QState.ext
  exact extendOnUnion_restrict_exterior hDK hDL hJD R ρ.val

/-- The commuting square preserves all correlations with any external ancilla. -/
theorem extendOnUnion_restrict_exterior_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (hDK : Disjoint D K) (hDL : Disjoint D L) (hJD : J ⊆ D)
    (R : QChannel (Basis H K) (Basis H L)) (X : Operator (A × Basis H (D ∪ K))) :
    ((restriction (Finset.union_subset_union hJD (Finset.Subset.refl L))).ancilla A).toLinearMap
      (((extendOnUnion hDK hDL R).ancilla A).toLinearMap X) =
    ((extendOnUnion (hDK.mono_left hJD) (hDL.mono_left hJD) R).ancilla A).toLinearMap
      (((restriction (Finset.union_subset_union hJD (Finset.Subset.refl K))).ancilla A).toLinearMap X) := by
  ext ⟨a, x⟩ ⟨a', y⟩
  exact congrFun (congrFun
    (extendOnUnion_restrict_exterior hDK hDL hJD R (bipartiteBlock X a a')) x) y

theorem extendOnUnion_restrict_exterior_ancilla_state (A : Type*) [Fintype A] [DecidableEq A]
    (hDK : Disjoint D K) (hDL : Disjoint D L) (hJD : J ⊆ D)
    (R : QChannel (Basis H K) (Basis H L)) (ρ : QState (A × Basis H (D ∪ K))) :
    ((restriction (Finset.union_subset_union hJD (Finset.Subset.refl L))).ancilla A).mapState
      (((extendOnUnion hDK hDL R).ancilla A).mapState ρ) =
    ((extendOnUnion (hDK.mono_left hJD) (hDL.mono_left hJD) R).ancilla A).mapState
      (((restriction (Finset.union_subset_union hJD (Finset.Subset.refl K))).ancilla A).mapState ρ) := by
  apply QState.ext
  exact extendOnUnion_restrict_exterior_ancilla A hDK hDL hJD R ρ.val

/-- A target entirely in the exterior is unchanged, so an inactive gate can
be omitted from a backwards causal restriction. -/
theorem extendOnUnion_restrict_exterior_only (hDK : Disjoint D K) (hDL : Disjoint D L)
    (hJD : J ⊆ D) (R : QChannel (Basis H K) (Basis H L))
    (X : Operator (Basis H (D ∪ K))) :
    (restriction (hJD.trans (Finset.subset_union_left : D ⊆ D ∪ L))).toLinearMap
      ((extendOnUnion hDK hDL R).toLinearMap X) =
    (restriction (hJD.trans (Finset.subset_union_left : D ⊆ D ∪ K))).toLinearMap X := by
  rw [← restriction_comp (Finset.subset_union_left : D ⊆ D ∪ L) hJD,
    extendOnUnion_exterior, restriction_comp]

theorem extendOnUnion_restrict_exterior_only_state (hDK : Disjoint D K) (hDL : Disjoint D L)
    (hJD : J ⊆ D) (R : QChannel (Basis H K) (Basis H L))
    (ρ : QState (Basis H (D ∪ K))) :
    restrictState (hJD.trans (Finset.subset_union_left : D ⊆ D ∪ L))
      ((extendOnUnion hDK hDL R).mapState ρ) =
    restrictState (hJD.trans (Finset.subset_union_left : D ⊆ D ∪ K)) ρ := by
  apply QState.ext
  exact extendOnUnion_restrict_exterior_only hDK hDL hJD R ρ.val

theorem extendOnUnion_restrict_exterior_only_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (hDK : Disjoint D K) (hDL : Disjoint D L) (hJD : J ⊆ D)
    (R : QChannel (Basis H K) (Basis H L)) (X : Operator (A × Basis H (D ∪ K))) :
    ((restriction (hJD.trans (Finset.subset_union_left : D ⊆ D ∪ L))).ancilla A).toLinearMap
      (((extendOnUnion hDK hDL R).ancilla A).toLinearMap X) =
    ((restriction (hJD.trans (Finset.subset_union_left : D ⊆ D ∪ K))).ancilla A).toLinearMap X := by
  ext ⟨a, x⟩ ⟨a', y⟩
  exact congrFun (congrFun
    (extendOnUnion_restrict_exterior_only hDK hDL hJD R (bipartiteBlock X a a')) x) y

theorem extendOnUnion_restrict_exterior_only_ancilla_state (A : Type*) [Fintype A] [DecidableEq A]
    (hDK : Disjoint D K) (hDL : Disjoint D L) (hJD : J ⊆ D)
    (R : QChannel (Basis H K) (Basis H L)) (ρ : QState (A × Basis H (D ∪ K))) :
    ((restriction (hJD.trans (Finset.subset_union_left : D ⊆ D ∪ L))).ancilla A).mapState
      (((extendOnUnion hDK hDL R).ancilla A).mapState ρ) =
    ((restriction (hJD.trans (Finset.subset_union_left : D ⊆ D ∪ K))).ancilla A).mapState ρ := by
  apply QState.ext
  exact extendOnUnion_restrict_exterior_only_ancilla A hDK hDL hJD R ρ.val

end ExtendibilityPaper.FiniteSystem
