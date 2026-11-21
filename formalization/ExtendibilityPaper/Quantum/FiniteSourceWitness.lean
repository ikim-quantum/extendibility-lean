import ExtendibilityPaper.Quantum.BallFiniteSource
import ExtendibilityPaper.Quantum.DoubledOccurrenceReadout
import ExtendibilityPaper.Quantum.ImmersedLocalWitness
import ExtendibilityPaper.Quantum.ImmersedSourcePullback
import ExtendibilityPaper.Quantum.RecoveryRelabel

/-!
# Actual source witnesses supplied by a finite physical state

A finite density matrix satisfies the ball data defined by its own literal
partial traces. The physical-to-source coordinates preserve every branch
readout. Arbitrary correlated states with that physical marginal therefore
supply positive witnesses, and the same channel pulls them to embedded
subsources. Neither consistency nor witness existence is an extra premise.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Topology
namespace ExtendibilityPaper.FiniteSourceWitness
open ImmersedConstraints FiniteSystem
universe u v w uA
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable (H : AmbientSpinSystem.{u,v} E) {U : Set E} [CompactSpace U]
variable (hU : Bornology.IsBounded U)
local notation "sU" => DoubledOccurrenceReadout.physicalSource H U

/-- The unique source occurrence over each occupied physical point of U. -/
def occurrenceEquiv : (sU).regionSites univ ≃ H.regionSites U hU where
  toFun i := ⟨i.val.val.1,(H.mem_regionSites U hU _).mpr
    (i.val.property ▸ i.val.val.2.property)⟩
  invFun i := ⟨⟨(i.val,⟨H.position i.val,(H.mem_regionSites U hU _).mp i.property⟩),rfl⟩,
    ((sU).mem_regionSites univ _).mpr (mem_univ _)⟩
  left_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Subtype.ext i.val.property.symm
  right_inv i := by apply Subtype.ext; rfl

@[simp] theorem occurrenceEquiv_label (i : (sU).regionSites univ) :
    (occurrenceEquiv H hU i).val = i.val.val.1 := rfl

/-- The local physical spin basis at each label is unchanged. -/
def basisEquiv : (sU).RegionBasis univ ≃ H.RegionBasis U hU :=
  Equiv.piCongrLeft' (fun i : (sU).regionSites univ => (sU).localBasis i.val) (occurrenceEquiv H hU)

def toPhysical : QChannel ((sU).RegionBasis univ) (H.RegionBasis U hU) :=
  QChannel.reindex (basisEquiv H hU)

def fromPhysical : QChannel (H.RegionBasis U hU) ((sU).RegionBasis univ) :=
  QChannel.reindex (basisEquiv H hU).symm

@[simp] theorem toPhysical_fromPhysical (σ : H.RegionState U hU) :
    (toPhysical H hU).mapState ((fromPhysical H hU).mapState σ) = σ :=
  QState.ext (FiniteSystem.reindex_inverse_apply (basisEquiv H hU) σ.val)

variable {center : E} {r : ℝ}

omit [CompactSpace U] [ProperSpace E] in
theorem branch_patch_iff (b : BallSection sU center r) (x : U) :
    x ∈ b.patch ↔ x.val ∈ ball center r := by
  constructor
  · exact b.map_mem_ball
  · intro hx
    exact ⟨⟨x.val,hx⟩,Subtype.ext (b.right_inverse ⟨x.val,hx⟩)⟩

omit [CompactSpace U] [ProperSpace E] in
theorem branch_ball_subset (b : BallSection sU center r) : ball center r ⊆ U := by
  intro x hx
  have h := (b.section ⟨x,hx⟩).property
  have he : (b.section ⟨x,hx⟩).val = x := b.right_inverse ⟨x,hx⟩
  exact he ▸ h

private theorem branch_mem_iff (b : BallSection sU center r) (i : (sU).regionSites univ) :
    i.val ∈ (sU).regionSites b.patch ↔
      (occurrenceEquiv H hU i).val ∈ H.regionSites (ball center r) isBounded_ball := by
  rw [(sU).mem_regionSites,branch_patch_iff,H.mem_regionSites]
  exact i.val.property ▸ Iff.rfl

private theorem relabelBasis_occurrenceEquiv :
    relabelBasis (occurrenceEquiv H hU) (fun i => Equiv.refl ((sU).localBasis i.val)) =
      basisEquiv H hU := by
  apply Equiv.ext
  intro ψ
  funext i
  rfl

private theorem branch_subsetBasisEquiv (b : BallSection sU center r) :
    subsetBasisEquiv (H:=(sU).localBasis) (H':=H.siteBasis) (occurrenceEquiv H hU)
      (fun i => Equiv.refl ((sU).localBasis i.val))
      ((sU).regionSites_mono (subset_univ b.patch))
      (H.regionSites_mono isBounded_ball hU (branch_ball_subset H b))
      (branch_mem_iff H hU b) = b.basisEquiv := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  exact (b.basisEquiv_symm_apply ψ i).symm

/-- Every actual source branch reads exactly the physical finite marginal. -/
theorem branch_readout (b : BallSection sU center r) (X : Operator ((sU).RegionBasis univ)) :
    b.toPhysical.toLinearMap (((sU).restriction (subset_univ b.patch)).toLinearMap X) =
      (H.restriction isBounded_ball hU (branch_ball_subset H b)).toLinearMap
        ((toPhysical H hU).toLinearMap X) := by
  have h := restriction_relabel (H:=(sU).localBasis) (H':=H.siteBasis) (occurrenceEquiv H hU)
    (fun i => Equiv.refl ((sU).localBasis i.val))
    ((sU).regionSites_mono (subset_univ b.patch))
    (H.regionSites_mono isBounded_ball hU (branch_ball_subset H b))
    (branch_mem_iff H hU b) X
  rw [relabelBasis_occurrenceEquiv,branch_subsetBasisEquiv] at h
  exact h.symm

variable {R : ℝ}

/-- The supplied finite physical state is an actual positive consistent
source witness for the ball data induced by that same state. -/
theorem fromPhysical_isConsistent (σ : H.RegionState U hU) (hr : r≤R) :
    IsConsistentOn sU (BallDataOn.ofFiniteState (R:=R) hU σ) univ r hr
      ((fromPhysical H hU).mapState σ) := by
  apply (isConsistentOn_iff_reference_equations sU _ univ hr _).mpr
  intro q
  have he : q.branch.toPhysical.mapState
      (((sU).restriction q.patch_subset).mapState ((fromPhysical H hU).mapState σ)) =
      (H.restriction isBounded_ball hU (branch_ball_subset H q.branch)).mapState σ := by
    have h : q.branch.toPhysical.mapState
        (((sU).restriction q.patch_subset).mapState ((fromPhysical H hU).mapState σ)) =
        (H.restriction isBounded_ball hU (branch_ball_subset H q.branch)).mapState
          ((toPhysical H hU).mapState ((fromPhysical H hU).mapState σ)) := by
      apply QState.ext
      exact branch_readout H hU q.branch ((fromPhysical H hU).mapState σ).val
    simpa only [toPhysical_fromPhysical] using h
  rw [he]
  change _ = (H.restriction isBounded_ball isBounded_ball (ball_subset_ball hr)).mapState
    ((H.restriction isBounded_ball hU q.data_admitted).mapState σ)
  rw [H.restriction_trans]

/-- The same literal tensor-coordinate channel keeps every spectator
correlation. A purification is a special case; only its marginal is needed. -/
theorem fromPhysical_mem_witnessStatesWithAncilla (σ : H.RegionState U hU) (hr : r≤R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU))
    (hρ : (QChannel.traceLeft A _).mapState ρ = σ) :
    ((fromPhysical H hU).ancilla A).mapState ρ ∈
      (constraints sU (BallDataOn.ofFiniteState (R:=R) hU σ) univ r hr).witnessStatesWithAncilla A := by
  change IsConsistentOn sU _ univ r hr _
  have ht : (QChannel.traceLeft A _).mapState (((fromPhysical H hU).ancilla A).mapState ρ) =
      (fromPhysical H hU).mapState ((QChannel.traceLeft A _).mapState ρ) := by
    apply QState.ext
    exact FiniteSystem.ancilla_traceLeft (fromPhysical H hU) ρ.val
  rw [ht,hρ]
  exact fromPhysical_isConsistent H hU σ hr

variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P}

/-- An embedded physical source inside U has the literal inclusion into the
physical subtype source. No branch or consistency certificate is selected. -/
def physicalEmbedding (hs : Function.Injective s.map) (himage : range s.map ⊆ U) :
    SourceEmbedding s sU where
  map x := ⟨s.map x,himage ⟨x,rfl⟩⟩
  injective := fun _ _ h => hs (congrArg Subtype.val h)
  physical _ := rfl

omit [ProperSpace E] [CompactSpace U] in
/-- Compact embedded sources carry their original topology under this
physical inclusion. -/
theorem isEmbedding_physicalEmbedding (hs : Function.Injective s.map)
    (himage : range s.map ⊆ U) :
    Topology.IsEmbedding (physicalEmbedding H hs himage).map :=
  ((s.continuous_map.subtype_mk _).isClosedEmbedding
    (physicalEmbedding H hs himage).injective).isEmbedding

variable (e : SourceEmbedding s (DoubledOccurrenceReadout.physicalSource H U))

/-- One channel sends the supplied physical state to any host in the embedded
subsource. It is chosen independently of the state and spectator. -/
def toSubsource (W : Set P) : QChannel (H.RegionBasis U hU) (s.RegionBasis W) :=
  (e.pullback (subset_univ (e.map '' W))).comp (fromPhysical H hU)

/-- Every complete branch of the subsource host has the actual finite-state
ball reference. -/
theorem toSubsource_isConsistent (he : Topology.IsEmbedding e.map)
    (σ : H.RegionState U hU) (W : Set P) (hr : r≤R) :
    IsConsistentOn s (BallDataOn.ofFiniteState (R:=R) hU σ) W r hr
      ((toSubsource H hU e W).mapState σ) := by
  rw [toSubsource,QChannel.mapState_comp]
  exact e.pullback_isConsistent he _ _ hr _ (fromPhysical_isConsistent H hU σ hr)

/-- Any joint state with the supplied physical marginal gives an actual
positive outer witness on every embedded source host. -/
theorem toSubsource_mem_witnessStatesWithAncilla (he : Topology.IsEmbedding e.map)
    (σ : H.RegionState U hU) (W : Set P) (hr : r≤R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU))
    (hρ : (QChannel.traceLeft A _).mapState ρ = σ) :
    ((toSubsource H hU e W).ancilla A).mapState ρ ∈
      (constraints s (BallDataOn.ofFiniteState (R:=R) hU σ) W r hr).witnessStatesWithAncilla A := by
  rw [toSubsource,QChannel.mapState_ancilla_comp]
  exact e.pullback_mem_witnessStatesWithAncilla he _ _ hr A _
    (fromPhysical_mem_witnessStatesWithAncilla H hU σ hr A ρ hρ)

/-- Visible partial traces commute with this fixed physical-to-source
channel, with every correlated spectator. -/
theorem restriction_toSubsource_ancilla {V W : Set P} (hVW : V⊆W)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU)) :
    ((s.restriction hVW).ancilla A).mapState
      (((toSubsource H hU e W).ancilla A).mapState ρ) =
    ((toSubsource H hU e V).ancilla A).mapState ρ := by
  simp only [toSubsource,QChannel.mapState_ancilla_comp]
  apply QState.ext
  exact e.restriction_pullback_ancilla hVW _ A _

/-- The supplied correlated physical state gives visible information-convex
membership using an actual positive state on the entire requested witness. -/
theorem toSubsource_mem_informationConvexWithAncilla (he : Topology.IsEmbedding e.map)
    (σ : H.RegionState U hU) {V W : Set P} (hVW : V⊆W) (hr : r≤R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU))
    (hρ : (QChannel.traceLeft A _).mapState ρ = σ) :
    ((toSubsource H hU e V).ancilla A).mapState ρ ∈
      (constraints s (BallDataOn.ofFiniteState (R:=R) hU σ) W r hr).informationConvexWithAncilla A (s.regionSites_mono hVW) := by
  exact ⟨((toSubsource H hU e W).ancilla A).mapState ρ,
    toSubsource_mem_witnessStatesWithAncilla H hU e he σ W hr A ρ hρ,
    restriction_toSubsource_ancilla H hU e hVW A ρ⟩

/-- The physical density itself supplies ordinary visible membership. -/
theorem toSubsource_mem_informationConvexOn (he : Topology.IsEmbedding e.map)
    (σ : H.RegionState U hU) {V W : Set P} (hVW : V⊆W) (hr : r≤R) :
    (toSubsource H hU e V).mapState σ ∈
      informationConvexOn s (BallDataOn.ofFiniteState (R:=R) hU σ) V W hVW r hr := by
  refine ⟨(toSubsource H hU e W).mapState σ,
    toSubsource_isConsistent H hU e he σ W hr,?_⟩
  simp only [toSubsource,QChannel.mapState_comp]
  apply QState.ext
  exact e.restriction_pullback hVW _ _

end ExtendibilityPaper.FiniteSourceWitness

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteSourceWitness.occurrenceEquiv,
      ``ExtendibilityPaper.FiniteSourceWitness.toPhysical_fromPhysical,
      ``ExtendibilityPaper.FiniteSourceWitness.branch_readout,
      ``ExtendibilityPaper.FiniteSourceWitness.fromPhysical_isConsistent,
      ``ExtendibilityPaper.FiniteSourceWitness.fromPhysical_mem_witnessStatesWithAncilla,
      ``ExtendibilityPaper.FiniteSourceWitness.isEmbedding_physicalEmbedding,
      ``ExtendibilityPaper.FiniteSourceWitness.toSubsource_isConsistent,
      ``ExtendibilityPaper.FiniteSourceWitness.toSubsource_mem_witnessStatesWithAncilla,
      ``ExtendibilityPaper.FiniteSourceWitness.restriction_toSubsource_ancilla,
      ``ExtendibilityPaper.FiniteSourceWitness.toSubsource_mem_informationConvexWithAncilla,
      ``ExtendibilityPaper.FiniteSourceWitness.toSubsource_mem_informationConvexOn] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
