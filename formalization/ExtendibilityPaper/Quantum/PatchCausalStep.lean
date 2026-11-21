import ExtendibilityPaper.Quantum.PatchReplacement
import ExtendibilityPaper.Quantum.FiniteSystemLocality

/-!
# One-step causal factorization of an actual patch channel

The factorization holds for every operator, without a consistent witness
or any recovery assumption. A target disjoint from the patch retains its
own input. Otherwise its causal input consists of its exterior sites and
the patch channel's entire input region.
-/

noncomputable section

namespace ExtendibilityPaper.PatchGeometry

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z Q : Finset Ω} {ι : Type*}
variable {D : LocalConstraints H W ι} (p : PatchGeometry D Y Z)

/-- The portion of an output target outside the patch comes from the old exterior. -/
theorem causalExterior_subset (hQ : Q ⊆ Z) :
    Q \ D.patch p.query ⊆ Y \ D.patch p.query := by
  intro x hx
  rcases Finset.mem_sdiff.mp hx with ⟨hxQ, hxP⟩
  rcases Finset.mem_union.mp (p.target_available (hQ hxQ)) with hxY | hxO
  · exact hxY
  · exact False.elim (hxP (p.output_subset hxO))

theorem target_subset_causalOutput (hQ : Q ⊆ Z) :
    Q ⊆ (Q \ D.patch p.query) ∪ p.output := by
  intro x hx
  rcases Finset.mem_union.mp (p.target_available (hQ hx)) with hxY | hxO
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, (Finset.mem_sdiff.mp hxY).2⟩)
  · exact Finset.mem_union_right _ hxO

theorem causalExterior_disjoint : Disjoint (Q \ D.patch p.query) (D.patch p.query) := by
  apply Finset.disjoint_left.mpr
  intro x hx hxP
  exact (Finset.mem_sdiff.mp hx).2 hxP

theorem causalActiveBase_subset (hQ : Q ⊆ Z) :
    (Q \ D.patch p.query) ∪ p.input ⊆ Y :=
  Finset.union_subset ((p.causalExterior_subset hQ).trans Finset.sdiff_subset) p.input_available

theorem causalInactiveBase_subset_exterior (hQ : Q ⊆ Z)
    (hd : Disjoint Q (D.patch p.query)) : Q ⊆ Y \ D.patch p.query := by
  intro x hx
  apply p.causalExterior_subset hQ
  exact Finset.mem_sdiff.mpr ⟨hx, fun hxP => Finset.disjoint_left.mp hd hx hxP⟩

/-- The backwards causal base of one patch step. -/
def causalBase (Q : Finset Ω) : Finset Ω :=
  if Disjoint Q (D.patch p.query) then Q else (Q \ D.patch p.query) ∪ p.input

theorem causalBase_of_disjoint (hd : Disjoint Q (D.patch p.query)) : p.causalBase Q = Q :=
  ite_eq_left hd

theorem causalBase_of_not_disjoint (hd : ¬ Disjoint Q (D.patch p.query)) :
    p.causalBase Q = (Q \ D.patch p.query) ∪ p.input := ite_eq_right hd

theorem causalBase_subset (hQ : Q ⊆ Z) : p.causalBase Q ⊆ Y := by
  unfold causalBase
  split_ifs with hd
  · exact (p.causalInactiveBase_subset_exterior hQ hd).trans Finset.sdiff_subset
  · exact p.causalActiveBase_subset hQ

/-- One backwards step adds ancestors only from the queried physical patch. -/
theorem causalBase_subset_target_union_patch : p.causalBase Q ⊆ Q ∪ D.patch p.query := by
  unfold causalBase
  split_ifs
  · exact Finset.subset_union_left
  · exact Finset.union_subset_union Finset.sdiff_subset p.input_subset

/-- On an active target, retain its exterior, apply the original patch map,
and trace away outputs not queried by the target. -/
def causalActiveChannel (R : QChannel (Basis H p.input) (Basis H p.output))
    (hQ : Q ⊆ Z) : QChannel (Basis H ((Q \ D.patch p.query) ∪ p.input)) (Basis H Q) :=
  (restriction (p.target_subset_causalOutput hQ)).comp
    (extendOnUnion (p.causalExterior_disjoint.mono_right p.input_subset)
      (p.causalExterior_disjoint.mono_right p.output_subset) R)

theorem causalActive_factorization
    (R : QChannel (Basis H p.input) (Basis H p.output)) (hQ : Q ⊆ Z)
    (X : Operator (Basis H Y)) :
    (restriction hQ).toLinearMap ((p.channel R).toLinearMap X) =
      (p.causalActiveChannel R hQ).toLinearMap
        ((restriction (p.causalActiveBase_subset hQ)).toLinearMap X) := by
  change (restriction hQ).toLinearMap
    ((restriction p.target_available).toLinearMap
      ((extendOnUnion (p.exterior_disjoint.mono_right p.input_subset)
        (p.exterior_disjoint.mono_right p.output_subset) R).toLinearMap
        ((restriction (Finset.union_subset Finset.sdiff_subset p.input_available)).toLinearMap X))) =
    (restriction (p.target_subset_causalOutput hQ)).toLinearMap
      ((extendOnUnion (p.causalExterior_disjoint.mono_right p.input_subset)
        (p.causalExterior_disjoint.mono_right p.output_subset) R).toLinearMap
        ((restriction (p.causalActiveBase_subset hQ)).toLinearMap X))
  rw [restriction_comp]
  rw [← restriction_comp
    (Finset.union_subset_union (p.causalExterior_subset hQ) (Finset.Subset.refl p.output))
    (p.target_subset_causalOutput hQ)]
  rw [extendOnUnion_restrict_exterior
    (p.exterior_disjoint.mono_right p.input_subset)
    (p.exterior_disjoint.mono_right p.output_subset) (p.causalExterior_subset hQ),
    restriction_comp]

theorem causalInactive_factorization
    (R : QChannel (Basis H p.input) (Basis H p.output)) (hQ : Q ⊆ Z)
    (hd : Disjoint Q (D.patch p.query)) (X : Operator (Basis H Y)) :
    (restriction hQ).toLinearMap ((p.channel R).toLinearMap X) =
      (restriction ((p.causalInactiveBase_subset_exterior hQ hd).trans Finset.sdiff_subset)).toLinearMap X := by
  change (restriction hQ).toLinearMap
    ((restriction p.target_available).toLinearMap
      ((extendOnUnion (p.exterior_disjoint.mono_right p.input_subset)
        (p.exterior_disjoint.mono_right p.output_subset) R).toLinearMap
        ((restriction (Finset.union_subset Finset.sdiff_subset p.input_available)).toLinearMap X))) = _
  rw [restriction_comp,
    extendOnUnion_restrict_exterior_only (p.exterior_disjoint.mono_right p.input_subset)
      (p.exterior_disjoint.mono_right p.output_subset) (p.causalInactiveBase_subset_exterior hQ hd),
    restriction_comp]

private theorem reindex_restriction_of_eq {s t v : Finset Ω} (he : s = t)
    (hs : s ⊆ v) (ht : t ⊆ v) (X : Operator (Basis H v)) :
    (QChannel.reindex (Equiv.cast (congrArg (Basis H) he))).toLinearMap
      ((restriction hs).toLinearMap X) = (restriction ht).toLinearMap X := by
  subst t
  rfl

/-- The physical channel from the actual backwards causal base to the target.
Canonical basis relabelings handle the two possible descriptions of that base. -/
def causalChannel (R : QChannel (Basis H p.input) (Basis H p.output))
    (hQ : Q ⊆ Z) : QChannel (Basis H (p.causalBase Q)) (Basis H Q) :=
  if hd : Disjoint Q (D.patch p.query) then
    QChannel.reindex (Equiv.cast (congrArg (Basis H) (p.causalBase_of_disjoint hd)))
  else
    (p.causalActiveChannel R hQ).comp
      (QChannel.reindex (Equiv.cast (congrArg (Basis H) (p.causalBase_of_not_disjoint hd))))

/-- Exact one-step causal factorization, independent of any state constraint. -/
theorem causal_factorization (R : QChannel (Basis H p.input) (Basis H p.output))
    (hQ : Q ⊆ Z) (X : Operator (Basis H Y)) :
    (restriction hQ).toLinearMap ((p.channel R).toLinearMap X) =
      (p.causalChannel R hQ).toLinearMap
        ((restriction (p.causalBase_subset hQ)).toLinearMap X) := by
  by_cases hd : Disjoint Q (D.patch p.query)
  · rw [causalChannel, dite_eq_left hd,
      reindex_restriction_of_eq (p.causalBase_of_disjoint hd) (p.causalBase_subset hQ)
        ((p.causalInactiveBase_subset_exterior hQ hd).trans Finset.sdiff_subset)]
    exact p.causalInactive_factorization R hQ hd X
  · rw [causalChannel, dite_eq_right hd]
    change _ = (p.causalActiveChannel R hQ).toLinearMap
      ((QChannel.reindex (Equiv.cast (congrArg (Basis H) (p.causalBase_of_not_disjoint hd)))).toLinearMap
        ((restriction (p.causalBase_subset hQ)).toLinearMap X))
    rw [reindex_restriction_of_eq (p.causalBase_of_not_disjoint hd) (p.causalBase_subset hQ)
      (p.causalActiveBase_subset hQ)]
    exact p.causalActive_factorization R hQ X

theorem causal_factorization_linearMap
    (R : QChannel (Basis H p.input) (Basis H p.output)) (hQ : Q ⊆ Z) :
    (restriction hQ).toLinearMap.comp (p.channel R).toLinearMap =
      (p.causalChannel R hQ).toLinearMap.comp (restriction (p.causalBase_subset hQ)).toLinearMap := by
  apply LinearMap.ext
  intro X
  exact p.causal_factorization R hQ X

theorem causal_factorization_state
    (R : QChannel (Basis H p.input) (Basis H p.output)) (hQ : Q ⊆ Z)
    (ρ : QState (Basis H Y)) :
    restrictState hQ ((p.channel R).mapState ρ) =
      (p.causalChannel R hQ).mapState (restrictState (p.causalBase_subset hQ) ρ) := by
  apply QState.ext
  exact p.causal_factorization R hQ ρ.val

/-- The same causal channel factors every jointly correlated ancilla readout. -/
theorem causal_factorization_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (R : QChannel (Basis H p.input) (Basis H p.output)) (hQ : Q ⊆ Z)
    (X : Operator (A × Basis H Y)) :
    ((restriction hQ).ancilla A).toLinearMap (((p.channel R).ancilla A).toLinearMap X) =
      ((p.causalChannel R hQ).ancilla A).toLinearMap
        (((restriction (p.causalBase_subset hQ)).ancilla A).toLinearMap X) := by
  ext ⟨a, x⟩ ⟨a', y⟩
  exact congrFun (congrFun (p.causal_factorization R hQ (Matrix.bipartiteBlock X a a')) x) y

theorem causal_factorization_ancilla_state (A : Type*) [Fintype A] [DecidableEq A]
    (R : QChannel (Basis H p.input) (Basis H p.output)) (hQ : Q ⊆ Z)
    (ρ : QState (A × Basis H Y)) :
    ((restriction hQ).ancilla A).mapState (((p.channel R).ancilla A).mapState ρ) =
      ((p.causalChannel R hQ).ancilla A).mapState
        (((restriction (p.causalBase_subset hQ)).ancilla A).mapState ρ) := by
  apply QState.ext
  exact p.causal_factorization_ancilla A R hQ ρ.val

/-- Ancilla-valued target readouts depend only on the input causal base. -/
theorem causal_readout_eq (A : Type*) [Fintype A] [DecidableEq A]
    (R : QChannel (Basis H p.input) (Basis H p.output)) (hQ : Q ⊆ Z)
    (ρ τ : QState (A × Basis H Y))
    (h : ((restriction (p.causalBase_subset hQ)).ancilla A).mapState ρ =
      ((restriction (p.causalBase_subset hQ)).ancilla A).mapState τ) :
    ((restriction hQ).ancilla A).mapState (((p.channel R).ancilla A).mapState ρ) =
      ((restriction hQ).ancilla A).mapState (((p.channel R).ancilla A).mapState τ) := by
  rw [p.causal_factorization_ancilla_state, p.causal_factorization_ancilla_state, h]

end ExtendibilityPaper.PatchGeometry
