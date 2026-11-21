import ExtendibilityPaper.Quantum.PatchCausalRecovery

/-! Local-host causal recovery preserving every external ancilla jointly. -/

noncomputable section

namespace ExtendibilityPaper.PatchGeometry

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z Q V : Finset Ω} {ι : Type*}
variable {D : LocalConstraints H W ι} (p : PatchGeometry D Y Z)

theorem causalActive_reconstruct_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (R : QChannel (Basis H p.input) (Basis H p.output)) (hQZ : Q ⊆ Z)
    (hR : RecoveryFor (D.reference p.query)
      (restriction p.input_subset) (restriction p.output_subset) R)
    (σ : QState (A × Basis H V)) (hQV : Q ⊆ V) (hPV : D.patch p.query ⊆ V)
    (hσ : (restriction hPV).toLinearMap (Matrix.partialTraceLeft σ.val) = (D.reference p.query).val) :
    ((p.causalActiveChannel R hQZ).ancilla A).mapState
      (((restriction (p.causalActiveBase_subset_host hQV hPV)).ancilla A).mapState σ) =
      ((restriction hQV).ancilla A).mapState σ := by
  have hJV : (Q \ D.patch p.query) ∪ D.patch p.query ⊆ V :=
    Finset.union_subset (Finset.sdiff_subset.trans hQV) hPV
  let τ := ((restriction hJV).ancilla A).mapState σ
  have hτ : (restriction Finset.subset_union_right).toLinearMap
      (Matrix.partialTraceLeft τ.val) = (D.reference p.query).val := by
    dsimp [τ, QChannel.mapState]
    rw [ancilla_traceLeft, restriction_comp]
    exact hσ
  have hh := recovery_on_union_ancilla A (p.causalExterior_disjoint (Q := Q))
    p.input_subset p.output_subset hR τ hτ
  have hq := congrArg (((restriction (p.target_subset_causalOutput hQZ)).ancilla A).mapState) hh
  simp only [τ, restriction_comp_ancilla_state] at hq
  rw [causalActiveChannel, QChannel.mapState_ancilla_comp]
  exact hq

private theorem reindex_restrictState_of_eq_ancilla
    (A : Type*) [Fintype A] [DecidableEq A] {s t v : Finset Ω} (he : s = t)
    (hs : s ⊆ v) (ht : t ⊆ v) (σ : QState (A × Basis H v)) :
    ((QChannel.reindex (Equiv.cast (congrArg (Basis H) he))).ancilla A).mapState
      (((restriction hs).ancilla A).mapState σ) = ((restriction ht).ancilla A).mapState σ := by
  subst t
  apply QState.ext
  ext ⟨a, x⟩ ⟨a', y⟩
  rfl

/-- Local-host reconstruction uses the same physical causal map beside every
correlated ancilla, and constrains only references of active patches. -/
theorem causal_reconstruct_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (R : QChannel (Basis H p.input) (Basis H p.output)) (hQZ : Q ⊆ Z)
    (hR : RecoveryFor (D.reference p.query)
      (restriction p.input_subset) (restriction p.output_subset) R)
    (σ : QState (A × Basis H V)) (hQV : Q ⊆ V)
    (hPV : ¬ Disjoint Q (D.patch p.query) → D.patch p.query ⊆ V)
    (hσ : ∀ hd : ¬ Disjoint Q (D.patch p.query),
      (restriction (hPV hd)).toLinearMap (Matrix.partialTraceLeft σ.val) = (D.reference p.query).val) :
    ((p.causalChannel R hQZ).ancilla A).mapState
      (((restriction (p.causalBase_subset_host hQV hPV)).ancilla A).mapState σ) =
      ((restriction hQV).ancilla A).mapState σ := by
  by_cases hd : Disjoint Q (D.patch p.query)
  · rw [causalChannel, dite_eq_left hd]
    exact reindex_restrictState_of_eq_ancilla A (p.causalBase_of_disjoint hd) _ hQV σ
  · rw [causalChannel, dite_eq_right hd, QChannel.mapState_ancilla_comp,
      reindex_restrictState_of_eq_ancilla A (p.causalBase_of_not_disjoint hd)
        (p.causalBase_subset_host hQV hPV) (p.causalActiveBase_subset_host hQV (hPV hd))]
    exact p.causalActive_reconstruct_ancilla A R hQZ hR σ hQV (hPV hd) (hσ hd)

end ExtendibilityPaper.PatchGeometry
