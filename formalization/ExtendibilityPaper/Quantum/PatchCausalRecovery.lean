import ExtendibilityPaper.Quantum.PatchCausalStep

/-!
# Recovering a causal readout from a local host state

The host need only contain the target and, when the target meets the patch,
that one patch. No state on the original full visible region is required.
The original purification recovery test supplies all needed joint-exterior
correlations. Inactive steps require no patch reference.
-/

noncomputable section

namespace ExtendibilityPaper.PatchGeometry

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z Q V : Finset Ω} {ι : Type*}
variable {D : LocalConstraints H W ι} (p : PatchGeometry D Y Z)

theorem causalActiveBase_subset_host (hQV : Q ⊆ V) (hPV : D.patch p.query ⊆ V) :
    (Q \ D.patch p.query) ∪ p.input ⊆ V :=
  Finset.union_subset (Finset.sdiff_subset.trans hQV) (p.input_subset.trans hPV)

/-- Only active patches need to lie in the local host. -/
theorem causalBase_subset_host (hQV : Q ⊆ V)
    (hPV : ¬ Disjoint Q (D.patch p.query) → D.patch p.query ⊆ V) :
    p.causalBase Q ⊆ V := by
  by_cases hd : Disjoint Q (D.patch p.query)
  · rw [p.causalBase_of_disjoint hd]
    exact hQV
  · rw [p.causalBase_of_not_disjoint hd]
    exact p.causalActiveBase_subset_host hQV (hPV hd)

/-- A single local reference reconstructs an active causal target, including
its entire physical exterior within the host. -/
theorem causalActive_reconstruct
    (R : QChannel (Basis H p.input) (Basis H p.output)) (hQZ : Q ⊆ Z)
    (hR : RecoveryFor (D.reference p.query)
      (restriction p.input_subset) (restriction p.output_subset) R)
    (σ : QState (Basis H V)) (hQV : Q ⊆ V) (hPV : D.patch p.query ⊆ V)
    (hσ : restrictState hPV σ = D.reference p.query) :
    (p.causalActiveChannel R hQZ).mapState
      (restrictState (p.causalActiveBase_subset_host hQV hPV) σ) =
      restrictState hQV σ := by
  have hJV : (Q \ D.patch p.query) ∪ D.patch p.query ⊆ V :=
    Finset.union_subset (Finset.sdiff_subset.trans hQV) hPV
  let τ := restrictState hJV σ
  have hτ : restrictState Finset.subset_union_right τ = D.reference p.query := by
    dsimp [τ]
    rw [restrictState_trans]
    exact hσ
  have hh := recovery_on_union (p.causalExterior_disjoint (Q := Q))
    p.input_subset p.output_subset hR τ hτ
  have hq := congrArg (restrictState (H := H) (p.target_subset_causalOutput hQZ)) hh
  simp only [τ, restrictState_trans] at hq
  change restrictState (p.target_subset_causalOutput hQZ)
    ((extendOnUnion (p.causalExterior_disjoint.mono_right p.input_subset)
      (p.causalExterior_disjoint.mono_right p.output_subset) R).mapState
      (restrictState (p.causalActiveBase_subset_host hQV hPV) σ)) = restrictState hQV σ
  exact hq

private theorem reindex_restrictState_of_eq {s t v : Finset Ω} (he : s = t)
    (hs : s ⊆ v) (ht : t ⊆ v) (σ : QState (Basis H v)) :
    (QChannel.reindex (Equiv.cast (congrArg (Basis H) he))).mapState
      (restrictState hs σ) = restrictState ht σ := by
  subst t
  apply QState.ext
  rfl

/-- The actual causal channel reconstructs its target from a local host.
When the target misses the patch, neither patch containment nor its reference
state is required. This does not assume a global consistent witness. -/
theorem causal_reconstruct
    (R : QChannel (Basis H p.input) (Basis H p.output)) (hQZ : Q ⊆ Z)
    (hR : RecoveryFor (D.reference p.query)
      (restriction p.input_subset) (restriction p.output_subset) R)
    (σ : QState (Basis H V)) (hQV : Q ⊆ V)
    (hPV : ¬ Disjoint Q (D.patch p.query) → D.patch p.query ⊆ V)
    (hσ : ∀ hd : ¬ Disjoint Q (D.patch p.query),
      restrictState (hPV hd) σ = D.reference p.query) :
    (p.causalChannel R hQZ).mapState
      (restrictState (p.causalBase_subset_host hQV hPV) σ) = restrictState hQV σ := by
  by_cases hd : Disjoint Q (D.patch p.query)
  · rw [causalChannel, dite_eq_left hd]
    exact reindex_restrictState_of_eq (p.causalBase_of_disjoint hd) _ hQV σ
  · rw [causalChannel, dite_eq_right hd, QChannel.mapState_comp,
      reindex_restrictState_of_eq (p.causalBase_of_not_disjoint hd)
        (p.causalBase_subset_host hQV hPV) (p.causalActiveBase_subset_host hQV (hPV hd))]
    exact p.causalActive_reconstruct R hQZ hR σ hQV (hPV hd) (hσ hd)

end ExtendibilityPaper.PatchGeometry
