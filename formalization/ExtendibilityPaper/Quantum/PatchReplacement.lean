import ExtendibilityPaper.Quantum.LocalConstraints
import ExtendibilityPaper.Quantum.FiniteSystemAncilla
import ExtendibilityPaper.Quantum.Ancilla
import ExtendibilityPaper.Quantum.ProtectedStateSet

/-!
# Physical replacement of possibly nonnested finite regions

Local purification recovery and actual partial traces give channels between
possibly nonnested visible regions. Both regions are marginals of the same
class of positive states satisfying `LocalConstraints`. Two such recoveries
give an isomorphism on these visible state sets and preserve joint readouts.

This is the algebraic replacement step used in the manuscript's isomorphism
proof. Geometric applications must establish the required patch geometry and
common witness class.
-/

noncomputable section

namespace ExtendibilityPaper

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z : Finset Ω} {ι : Type*}

/-- Availability of one reference patch for a replacement from Y to Z.
Neither visible region is required to contain the other. -/
structure PatchGeometry (D : LocalConstraints H W ι) (Y Z : Finset Ω) where
  /-- The reference patch used for recovery. -/
  query : ι
  /-- Retained factors supplied to the recovery channel. -/
  input : Finset Ω
  /-- Factors produced by the recovery channel. -/
  output : Finset Ω
  input_subset : input ⊆ D.patch query
  output_subset : output ⊆ D.patch query
  /-- All recovery inputs are present in the initial visible region. -/
  input_available : input ⊆ Y
  /-- The unchanged exterior and recovered output contain the target. -/
  target_available : Z ⊆ (Y \ D.patch query) ∪ output

namespace PatchGeometry

variable {D : LocalConstraints H W ι} (p : PatchGeometry D Y Z)

theorem exterior_disjoint : Disjoint (Y \ D.patch p.query) (D.patch p.query) := by
  apply Finset.disjoint_left.mpr
  intro x hx hp
  exact (Finset.mem_sdiff.mp hx).2 hp

/-- Restrict to the available input and unchanged exterior, apply `R` on the
input factors, and restrict the result to Z. -/
def channel (R : QChannel (Basis H p.input) (Basis H p.output)) :
    QChannel (Basis H Y) (Basis H Z) :=
  (restriction p.target_available).comp
    ((extendOnUnion (p.exterior_disjoint.mono_right p.input_subset)
      (p.exterior_disjoint.mono_right p.output_subset) R).comp
        (restriction (Finset.union_subset Finset.sdiff_subset p.input_available)))

/-- The geometric availability conditions turn patch recovery into a physical
map between the visible regions of every admitted common witness. -/
theorem realizes (hY : Y ⊆ W) (hZ : Z ⊆ W)
    {R : QChannel (Basis H p.input) (Basis H p.output)}
    (hR : RecoveryFor (D.reference p.query)
      (restriction p.input_subset) (restriction p.output_subset) R) :
    Realizes D.witnessStates (restriction hY) (restriction hZ) (p.channel R) := by
  intro σ hσ
  have hWP : (Y \ D.patch p.query) ∪ D.patch p.query ⊆ W :=
    Finset.union_subset (Finset.sdiff_subset.trans hY) (D.patch_subset p.query)
  let τ := restrictState hWP σ
  have hτ : restrictState Finset.subset_union_right τ = D.reference p.query := by
    dsimp [τ]
    rw [restrictState_trans]
    exact hσ p.query
  have hh := recovery_on_union p.exterior_disjoint p.input_subset p.output_subset hR τ hτ
  have hz := congrArg (restrictState p.target_available) hh
  simp only [τ, restrictState_trans] at hz
  change restrictState p.target_available
    ((extendOnUnion (p.exterior_disjoint.mono_right p.input_subset)
      (p.exterior_disjoint.mono_right p.output_subset) R).mapState
        (restrictState (Finset.union_subset Finset.sdiff_subset p.input_available)
          (restrictState hY σ))) = restrictState hZ σ
  simpa only [restrictState_trans] using hz

end PatchGeometry

namespace LocalConstraints

/-- Joint spectator–W states whose physical W marginal satisfies every local
constraint. Correlations with the spectator are unrestricted. -/
def witnessStatesWithAncilla (D : LocalConstraints H W ι)
    (A : Type*) [Fintype A] [DecidableEq A] : StateSet (A × Basis H W) :=
  {σ | D.IsConsistent ((QChannel.traceLeft A (Basis H W)).mapState σ)}

/-- Visible spectator–Y states obtained by restricting one positive joint
witness satisfying all constraints on W. -/
def informationConvexWithAncilla (D : LocalConstraints H W ι)
    (A : Type*) [Fintype A] [DecidableEq A] (hY : Y ⊆ W) : StateSet (A × Basis H Y) :=
  visibleStates (D.witnessStatesWithAncilla A) ((restriction hY).ancilla A)

end LocalConstraints

namespace PatchGeometry

variable {D : LocalConstraints H W ι} (p : PatchGeometry D Y Z)

/-- Exactly the same physical replacement channel works beside every finite ancilla. -/
theorem realizes_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (hY : Y ⊆ W) (hZ : Z ⊆ W)
    {R : QChannel (Basis H p.input) (Basis H p.output)}
    (hR : RecoveryFor (D.reference p.query)
      (restriction p.input_subset) (restriction p.output_subset) R) :
    Realizes (D.witnessStatesWithAncilla A)
      ((restriction hY).ancilla A) ((restriction hZ).ancilla A) ((p.channel R).ancilla A) := by
  intro σ hσ
  have hWP : (Y \ D.patch p.query) ∪ D.patch p.query ⊆ W :=
    Finset.union_subset (Finset.sdiff_subset.trans hY) (D.patch_subset p.query)
  let τ := ((restriction hWP).ancilla A).mapState σ
  have hτ : (restriction Finset.subset_union_right).toLinearMap
      (Matrix.partialTraceLeft τ.val) = (D.reference p.query).val := by
    dsimp [τ, QChannel.mapState]
    rw [ancilla_traceLeft, restriction_comp]
    have hh := congrArg QState.val (hσ p.query)
    simpa only [restrictState, QChannel.mapState, QChannel.traceLeft_apply] using hh
  have hh := recovery_on_union_ancilla A p.exterior_disjoint
    p.input_subset p.output_subset hR τ hτ
  have hz := congrArg (((restriction p.target_available).ancilla A).mapState) hh
  simp only [τ, restriction_comp_ancilla_state] at hz
  simpa only [channel, QChannel.mapState_ancilla_comp, restriction_comp_ancilla_state] using hz

/-- Forward and backward patch recoveries induce inverse channels on the two
visible state sets of the same constraints. No nesting or nonemptiness is
required; the inverse identities hold on the constrained state sets. -/
def iso (q : PatchGeometry D Z Y) (hY : Y ⊆ W) (hZ : Z ⊆ W)
    (R : QChannel (Basis H p.input) (Basis H p.output))
    (L : QChannel (Basis H q.input) (Basis H q.output))
    (hR : RecoveryFor (D.reference p.query) (restriction p.input_subset)
      (restriction p.output_subset) R)
    (hL : RecoveryFor (D.reference q.query) (restriction q.input_subset)
      (restriction q.output_subset) L) :
    ChannelIso (D.informationConvex hY) (D.informationConvex hZ) :=
  commonWitnessIso _ _ _ (p.channel R) (q.channel L)
    (p.realizes hY hZ hR) (q.realizes hZ hY hL)

/-- The same forward and backward physical channels give an isomorphism
beside every finite spectator, retaining all its correlations. -/
def isoWithAncilla (q : PatchGeometry D Z Y)
    (A : Type*) [Fintype A] [DecidableEq A] (hY : Y ⊆ W) (hZ : Z ⊆ W)
    (R : QChannel (Basis H p.input) (Basis H p.output))
    (L : QChannel (Basis H q.input) (Basis H q.output))
    (hR : RecoveryFor (D.reference p.query) (restriction p.input_subset)
      (restriction p.output_subset) R)
    (hL : RecoveryFor (D.reference q.query) (restriction q.input_subset)
      (restriction q.output_subset) L) :
    ChannelIso (D.informationConvexWithAncilla A hY) (D.informationConvexWithAncilla A hZ) :=
  commonWitnessIso _ _ _ ((p.channel R).ancilla A) ((q.channel L).ancilla A)
    (p.realizes_ancilla A hY hZ hR) (q.realizes_ancilla A hZ hY hL)

/-- Preserve the entire joint spectator–K density for every K common to the
two visible regions, even when K meets the recovery patch. -/
theorem preserves_joint (A : Type*) [Fintype A] [DecidableEq A]
    (hY : Y ⊆ W) (hZ : Z ⊆ W) {K : Finset Ω} (hKY : K ⊆ Y) (hKZ : K ⊆ Z)
    {R : QChannel (Basis H p.input) (Basis H p.output)}
    (hR : RecoveryFor (D.reference p.query) (restriction p.input_subset)
      (restriction p.output_subset) R)
    (ρ : QState (A × Basis H Y)) (hρ : ρ ∈ D.informationConvexWithAncilla A hY) :
    ((restriction hKZ).ancilla A).mapState (((p.channel R).ancilla A).mapState ρ) =
      ((restriction hKY).ancilla A).mapState ρ := by
  apply (p.realizes_ancilla A hY hZ hR).preserves_readout
    ((restriction hKY).ancilla A) ((restriction hKZ).ancilla A) ?_ ρ hρ
  intro σ _
  simp only [restriction_comp_ancilla_state]

/-- Restrict the same physical isomorphism to states with prescribed joint
spectator–K marginal `τ`. Incompatible fibers are allowed to be empty. -/
def isoOnJointFiber (q : PatchGeometry D Z Y)
    (A : Type*) [Fintype A] [DecidableEq A] (hY : Y ⊆ W) (hZ : Z ⊆ W)
    {K : Finset Ω} (hKY : K ⊆ Y) (hKZ : K ⊆ Z)
    (R : QChannel (Basis H p.input) (Basis H p.output))
    (L : QChannel (Basis H q.input) (Basis H q.output))
    (hR : RecoveryFor (D.reference p.query) (restriction p.input_subset)
      (restriction p.output_subset) R)
    (hL : RecoveryFor (D.reference q.query) (restriction q.input_subset)
      (restriction q.output_subset) L) (τ : QState (A × Basis H K)) :
    ChannelIso
      ((D.informationConvexWithAncilla A hY).fiber ((restriction hKY).ancilla A) τ)
      ((D.informationConvexWithAncilla A hZ).fiber ((restriction hKZ).ancilla A) τ) :=
  (p.isoWithAncilla q A hY hZ R L hR hL).onFiber _ _
    (p.preserves_joint A hY hZ hKY hKZ hR)
    (q.preserves_joint A hZ hY hKZ hKY hL) τ

/-- Two successive replacements agree with a direct replacement on visible
states admitted by the same constraint class, with every finite spectator. -/
theorem coherence {T : Finset Ω} (q : PatchGeometry D Z T) (r : PatchGeometry D Y T)
    (A : Type*) [Fintype A] [DecidableEq A]
    (hY : Y ⊆ W) (hZ : Z ⊆ W) (hT : T ⊆ W)
    {R : QChannel (Basis H p.input) (Basis H p.output)}
    {L : QChannel (Basis H q.input) (Basis H q.output)}
    {J : QChannel (Basis H r.input) (Basis H r.output)}
    (hR : RecoveryFor (D.reference p.query) (restriction p.input_subset)
      (restriction p.output_subset) R)
    (hL : RecoveryFor (D.reference q.query) (restriction q.input_subset)
      (restriction q.output_subset) L)
    (hJ : RecoveryFor (D.reference r.query) (restriction r.input_subset)
      (restriction r.output_subset) J)
    (ρ : QState (A × Basis H Y)) (hρ : ρ ∈ D.informationConvexWithAncilla A hY) :
    ((q.channel L).ancilla A).mapState (((p.channel R).ancilla A).mapState ρ) =
      ((r.channel J).ancilla A).mapState ρ :=
  commonWitness_coherence (p.realizes_ancilla A hY hZ hR)
    (q.realizes_ancilla A hZ hT hL) (r.realizes_ancilla A hY hT hJ) ρ hρ

end PatchGeometry
end ExtendibilityPaper
