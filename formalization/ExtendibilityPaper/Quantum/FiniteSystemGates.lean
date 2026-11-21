import ExtendibilityPaper.Quantum.FiniteSystemTensor

/-! Physical local channels on finite spin regions, with unchanged spectator marginals. -/

noncomputable section
open scoped BigOperators
open Matrix

namespace ExtendibilityPaper.FiniteSystem

section TensorChannels
variable {A B D : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype D] [DecidableEq D]

theorem reindex_inverse_apply (e : A ≃ B) (X : Operator B) :
    (QChannel.reindex e).toLinearMap ((QChannel.reindex e.symm).toLinearMap X) = X := by
  ext i j
  simp [QChannel.reindex, equivReindexMap, Matrix.coe_reindexLinearEquiv,
    Matrix.reindex_apply]

theorem reindex_injective (e : A ≃ B) :
    Function.Injective (QChannel.reindex e).toLinearMap := by
  intro X Y h
  have hh := congrArg (QChannel.reindex e.symm).toLinearMap h
  exact (reindex_inverse_apply e.symm X).symm.trans
    (hh.trans (reindex_inverse_apply e.symm Y))

/-- Trace preservation fixes the entire spectator marginal, including its coherences. -/
theorem ancilla_traceRight (R : QChannel A B) (X : Operator (D × A)) :
    partialTraceRight ((R.ancilla D).toLinearMap X) = partialTraceRight X := by
  ext i j
  change Matrix.trace (R.toLinearMap (bipartiteBlock X i j)) =
    Matrix.trace (bipartiteBlock X i j)
  exact R.cptp.trace_map _

/-- The output marginal of a local channel is the channel applied to the input marginal. -/
theorem ancilla_traceLeft (R : QChannel A B) (X : Operator (D × A)) :
    partialTraceLeft ((R.ancilla D).toLinearMap X) = R.toLinearMap (partialTraceLeft X) := by
  have hX : partialTraceLeft X = ∑ d, bipartiteBlock X d d := by
    ext i j
    simp only [partialTraceLeft, Matrix.sum_apply, bipartiteBlock_apply]
  rw [hX, map_sum]
  ext i j
  simp only [partialTraceLeft, QChannel.ancilla, idTensorMapLM_apply, idTensorMap_apply,
    Matrix.sum_apply]

end TensorChannels

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {D K L : Finset Ω}

/-- Apply a patch channel while preserving the disjoint exterior system. -/
def extendOnUnion (hDK : Disjoint D K) (hDL : Disjoint D L)
    (R : QChannel (Basis H K) (Basis H L)) :
    QChannel (Basis H (D ∪ K)) (Basis H (D ∪ L)) :=
  (QChannel.reindex (unionSplit hDL).symm).comp
    ((R.ancilla (Basis H D)).comp (QChannel.reindex (unionSplit hDK)))

theorem extendOnUnion_tensor (hDK : Disjoint D K) (hDL : Disjoint D L)
    (R : QChannel (Basis H K) (Basis H L)) (X : Operator (Basis H (D ∪ K))) :
    (QChannel.reindex (unionSplit hDL)).toLinearMap
      ((extendOnUnion hDK hDL R).toLinearMap X) =
    (R.ancilla (Basis H D)).toLinearMap
      ((QChannel.reindex (unionSplit hDK)).toLinearMap X) := by
  simpa only [extendOnUnion, QChannel.comp, LinearMap.comp_apply] using
    (reindex_inverse_apply (unionSplit (H := H) hDL)
      ((R.ancilla (Basis H D)).toLinearMap
        ((QChannel.reindex (unionSplit hDK)).toLinearMap X)))

/-- A local CPTP gate preserves the physical exterior marginal. -/
theorem extendOnUnion_exterior (hDK : Disjoint D K) (hDL : Disjoint D L)
    (R : QChannel (Basis H K) (Basis H L)) (X : Operator (Basis H (D ∪ K))) :
    (restriction Finset.subset_union_left).toLinearMap
      ((extendOnUnion hDK hDL R).toLinearMap X) =
      (restriction Finset.subset_union_left).toLinearMap X := by
  rw [restriction_union_left hDL, extendOnUnion_tensor, ancilla_traceRight,
    ← restriction_union_left hDK]

/-- The physical output-patch marginal is the local gate applied to the input patch. -/
theorem extendOnUnion_patch (hDK : Disjoint D K) (hDL : Disjoint D L)
    (R : QChannel (Basis H K) (Basis H L)) (X : Operator (Basis H (D ∪ K))) :
    (restriction Finset.subset_union_right).toLinearMap
      ((extendOnUnion hDK hDL R).toLinearMap X) =
      R.toLinearMap ((restriction Finset.subset_union_right).toLinearMap X) := by
  rw [restriction_union_right hDL, extendOnUnion_tensor, ancilla_traceLeft,
    ← restriction_union_right hDK]

theorem extendOnUnion_exterior_state (hDK : Disjoint D K) (hDL : Disjoint D L)
    (R : QChannel (Basis H K) (Basis H L)) (ρ : QState (Basis H (D ∪ K))) :
    restrictState Finset.subset_union_left ((extendOnUnion hDK hDL R).mapState ρ) =
      restrictState Finset.subset_union_left ρ := by
  apply QState.ext
  exact extendOnUnion_exterior hDK hDL R ρ.val

theorem extendOnUnion_patch_state (hDK : Disjoint D K) (hDL : Disjoint D L)
    (R : QChannel (Basis H K) (Basis H L)) (ρ : QState (Basis H (D ∪ K))) :
    restrictState Finset.subset_union_right ((extendOnUnion hDK hDL R).mapState ρ) =
      R.mapState (restrictState Finset.subset_union_right ρ) := by
  apply QState.ext
  exact extendOnUnion_patch hDK hDL R ρ.val

end ExtendibilityPaper.FiniteSystem
