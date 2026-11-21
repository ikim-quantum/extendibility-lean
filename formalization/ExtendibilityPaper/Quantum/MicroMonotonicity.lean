import ExtendibilityPaper.Quantum.FiniteLocalAxioms
import ExtendibilityPaper.Quantum.FiniteSystemAncilla
import ExtendibilityPaper.Quantum.Ancilla

/-!
# Geometric monotonicity of local extendibility

This is manuscript Proposition `prop:g_mono` on concrete finite physical
regions.  A stronger configuration supplies one recovery channel.  Restricting
the new input, retaining its additional boundary as a spectator, and restricting
the recovered output gives a channel for the weaker configuration.
-/

noncomputable section

open Matrix

namespace ExtendibilityPaper.FiniteLocalAxioms.Configuration

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {p q r : Configuration Ω}

/-- The manuscript's four inclusions, ordered by strength of the recovery
condition rather than by the sizes of individual regions. -/
structure Stronger (p q : Configuration Ω) : Prop where
  input_subset : p.input ⊆ q.input
  discarded_subset : p.D ∪ p.E ⊆ q.D ∪ q.E
  interior_subset : q.C ⊆ p.C
  support_subset : p.support ⊆ q.support

namespace Stronger

theorem refl (p : Configuration Ω) : Stronger p p :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _⟩

theorem trans (hpq : Stronger p q) (hqr : Stronger q r) : Stronger p r :=
  ⟨hpq.input_subset.trans hqr.input_subset,
    hpq.discarded_subset.trans hqr.discarded_subset,
    hqr.interior_subset.trans hpq.interior_subset,
    hpq.support_subset.trans hqr.support_subset⟩

/-- The additional boundary retained beside the original recovery. -/
def exterior (p q : Configuration Ω) : Finset Ω := q.B \ p.output

theorem exterior_disjoint (h : Stronger p q) : Disjoint (exterior p q) p.support := by
  apply Finset.disjoint_left.mpr
  intro x hx hs
  obtain ⟨hxq, hxp⟩ := Finset.mem_sdiff.mp hx
  have hnotB : x ∉ p.B := fun hxB => hxp (Finset.mem_union_left _ hxB)
  have hnotC : x ∉ p.C := fun hxC => hxp (Finset.mem_union_right _ hxC)
  have hxDE : x ∈ p.D ∪ p.E := by
    rcases Finset.mem_union.mp hs with hxB | hxCDE
    · exact False.elim (hnotB hxB)
    · exact (Finset.mem_union.mp hxCDE).resolve_left hnotC
  rcases Finset.mem_union.mp (h.discarded_subset hxDE) with hxD | hxE
  · exact Finset.disjoint_left.mp q.disjoint_BD hxq hxD
  · exact Finset.disjoint_left.mp q.disjoint_BE hxq hxE

theorem exterior_input_subset (h : Stronger p q) :
    exterior p q ∪ p.input ⊆ q.input := by
  apply Finset.union_subset
  · exact Finset.sdiff_subset.trans Finset.subset_union_left
  · exact h.input_subset

theorem output_subset_exterior (h : Stronger p q) :
    q.output ⊆ exterior p q ∪ p.output := by
  intro x hx
  rcases Finset.mem_union.mp hx with hxB | hxC
  · by_cases hp : x ∈ p.output
    · exact Finset.mem_union_right _ hp
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxB, hp⟩)
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (h.interior_subset hxC))

theorem exterior_support_subset (h : Stronger p q) :
    exterior p q ∪ p.support ⊆ q.support :=
  Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left) h.support_subset

variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- The derived channel uses the original recovery once and genuine partial
traces before and after it.  It is chosen independently of any later ancilla. -/
def channel (h : Stronger p q)
    (R : QChannel (Basis H p.input) (Basis H p.output)) :
    QChannel (Basis H q.input) (Basis H q.output) :=
  (restriction h.output_subset_exterior).comp
    ((extendOnUnion (h.exterior_disjoint.mono_right p.input_subset)
      (h.exterior_disjoint.mono_right p.output_subset) R).comp
        (restriction h.exterior_input_subset))

/-- A purification recovery test for the original configuration implies the
new test for the explicit derived channel. -/
theorem recoveryFor (h : Stronger p q) (σ : QState (Basis H q.support))
    (R : QChannel (Basis H p.input) (Basis H p.output))
    (hR : RecoveryFor (p.reference H h.support_subset σ)
      (p.inputReadout H) (p.outputReadout H) R) :
    RecoveryFor σ (q.inputReadout H) (q.outputReadout H) (h.channel H R) := by
  let A := Basis H q.support
  let τ := ((restriction h.exterior_support_subset).ancilla A).mapState σ.purification
  have hτ : (restriction Finset.subset_union_right).toLinearMap
      (partialTraceLeft τ.val) = (p.reference H h.support_subset σ).val := by
    dsimp [τ, QChannel.mapState, QState.purification]
    rw [ancilla_traceLeft, restriction_comp, canonicalPurification_marginal]
    rfl
  have hh := recovery_on_union_ancilla A h.exterior_disjoint
    p.input_subset p.output_subset hR τ hτ
  have hz := congrArg (((restriction h.output_subset_exterior).ancilla A).mapState) hh
  simp only [τ, restriction_comp_ancilla_state] at hz
  have hstate : ((h.channel H R).ancilla A).mapState
      (((q.inputReadout H).ancilla A).mapState σ.purification) =
      ((q.outputReadout H).ancilla A).mapState σ.purification := by
    simpa only [channel, QChannel.mapState_ancilla_comp, inputReadout,
      outputReadout, restriction_comp_ancilla_state] using hz
  change idTensorMapLM ((h.channel H R).toLinearMap.comp (q.inputReadout H).toLinearMap)
      (canonicalPurification σ) =
    idTensorMapLM (q.outputReadout H).toLinearMap (canonicalPurification σ)
  rw [idTensorMapLM_comp]
  exact congrArg QState.val hstate

/-- Geometric monotonicity, with the reference explicitly taken from the
larger configuration's actual density matrix. -/
theorem extendible (h : Stronger p q) (σ : QState (Basis H q.support))
    (hσ : p.Extendible H (p.reference H h.support_subset σ)) :
    q.Extendible H σ := by
  obtain ⟨R, hR⟩ := hσ
  exact ⟨h.channel H R, h.recoveryFor H σ R hR⟩

/-- The same monotonicity for a state on any larger finite source, using only
its actual configuration marginals. -/
theorem extendible_reference (h : Stronger p q) {V : Finset Ω}
    (hqV : q.support ⊆ V) (σ : QState (Basis H V))
    (hσ : p.Extendible H (p.reference H (h.support_subset.trans hqV) σ)) :
    q.Extendible H (q.reference H hqV σ) := by
  apply h.extendible H (q.reference H hqV σ)
  change p.Extendible H (p.reference H h.support_subset (restrictState hqV σ))
  rw [reference_restrict]
  exact hσ

end Stronger
end ExtendibilityPaper.FiniteLocalAxioms.Configuration

namespace ExtendibilityPaper.FiniteLocalAxioms.FinitePatchA1

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {V : Finset Ω} {σ : QState (Basis H V)}
variable {Λ Λ' : Set (Configuration Ω)}

/-- A family of stronger configuration tests implies the requested weaker
family. The stronger support remains inside the same finite source. -/
theorem of_stronger_family (hσ : FinitePatchA1 H V σ Λ)
    (hΛ : ∀ q ∈ Λ', ∃ p ∈ Λ, p.Stronger q) :
    FinitePatchA1 H V σ Λ' := by
  intro q hq hqV
  obtain ⟨p, hp, hpq⟩ := hΛ q hq
  exact hpq.extendible_reference H hqV σ
    (hσ p hp (hpq.support_subset.trans hqV))

end ExtendibilityPaper.FiniteLocalAxioms.FinitePatchA1
