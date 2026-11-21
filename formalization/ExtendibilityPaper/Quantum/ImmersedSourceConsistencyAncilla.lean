import ExtendibilityPaper.Quantum.ImmersedSourceConsistency
import ExtendibilityPaper.Quantum.PatchReplacement

/-!
# Source consistency with an arbitrary correlated auxiliary system

The same physical source-coordinate channel transports every correlated
positive witness and every visible joint state. Only the physical marginal
of a witness is constrained. Neither factorization nor witness existence is
assumed, and the physical channels are independent of the auxiliary system.
-/

noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints.SourceEmbedding

open FiniteSystem Matrix
universe u v w w' uA
variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable {Q : Type w'} [TopologicalSpace Q] [CompactSpace Q]
variable {s : Source H P} {t : Source H Q} (e : SourceEmbedding s t)

/-- Discarding the auxiliary factor commutes with the physical source channel. -/
theorem traceLeft_toTarget_state (W : Set P) (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × s.RegionBasis W)) :
    (QChannel.traceLeft A (t.RegionBasis (e.map '' W))).mapState
      (((e.toTarget W).ancilla A).mapState ρ) =
    (e.toTarget W).mapState ((QChannel.traceLeft A (s.RegionBasis W)).mapState ρ) := by
  apply QState.ext
  change (QChannel.traceLeft A (t.RegionBasis (e.map '' W))).toLinearMap
      (((e.toTarget W).ancilla A).toLinearMap ρ.val) =
    (e.toTarget W).toLinearMap ((QChannel.traceLeft A (s.RegionBasis W)).toLinearMap ρ.val)
  rw [QChannel.traceLeft_apply, QChannel.traceLeft_apply]
  exact ancilla_traceLeft (e.toTarget W) ρ.val

theorem fromTarget_toTarget_ancilla_state (W : Set P)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × s.RegionBasis W)) :
    ((e.fromTarget W).ancilla A).mapState (((e.toTarget W).ancilla A).mapState ρ) = ρ := by
  apply QState.ext
  exact e.fromTarget_toTarget_ancilla W A ρ.val

theorem toTarget_fromTarget_ancilla_state (W : Set P)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.RegionBasis (e.map '' W))) :
    ((e.toTarget W).ancilla A).mapState (((e.fromTarget W).ancilla A).mapState ρ) = ρ := by
  apply QState.ext
  exact e.toTarget_fromTarget_ancilla W A ρ.val

theorem restriction_toTarget_ancilla_state {V W : Set P} (hVW : V ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × s.RegionBasis W)) :
    ((t.restriction (Set.image_mono hVW)).ancilla A).mapState
      (((e.toTarget W).ancilla A).mapState ρ) =
    ((e.toTarget V).ancilla A).mapState (((s.restriction hVW).ancilla A).mapState ρ) := by
  apply QState.ext
  exact e.restriction_toTarget_ancilla hVW A ρ.val

theorem restriction_fromTarget_ancilla_state {V W : Set P} (hVW : V ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.RegionBasis (e.map '' W))) :
    ((s.restriction hVW).ancilla A).mapState (((e.fromTarget W).ancilla A).mapState ρ) =
    ((e.fromTarget V).ancilla A).mapState
      (((t.restriction (Set.image_mono hVW)).ancilla A).mapState ρ) := by
  apply QState.ext
  exact e.restriction_fromTarget_ancilla hVW A ρ.val

variable [ProperSpace E] {U : Set E} {R r : ℝ}

/-- Full correlated-witness membership is preserved and reflected. -/
theorem witnessStatesWithAncilla_toTarget_iff (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U R) (W : Set P) (hr : r ≤ R)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × s.RegionBasis W)) :
    ρ ∈ (constraints s data W r hr).witnessStatesWithAncilla A ↔
      ((e.toTarget W).ancilla A).mapState ρ ∈
        (constraints t data (e.map '' W) r hr).witnessStatesWithAncilla A := by
  change IsConsistentOn s data W r hr
      ((QChannel.traceLeft A (s.RegionBasis W)).mapState ρ) ↔
    IsConsistentOn t data (e.map '' W) r hr
      ((QChannel.traceLeft A (t.RegionBasis (e.map '' W))).mapState
        (((e.toTarget W).ancilla A).mapState ρ))
  rw [e.traceLeft_toTarget_state]
  exact e.isConsistentOn_toTarget_iff he data W hr _

theorem witnessStatesWithAncilla_fromTarget_iff (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U R) (W : Set P) (hr : r ≤ R)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.RegionBasis (e.map '' W))) :
    ρ ∈ (constraints t data (e.map '' W) r hr).witnessStatesWithAncilla A ↔
      ((e.fromTarget W).ancilla A).mapState ρ ∈
        (constraints s data W r hr).witnessStatesWithAncilla A := by
  have hh := e.witnessStatesWithAncilla_toTarget_iff he data W hr A
    (((e.fromTarget W).ancilla A).mapState ρ)
  rw [e.toTarget_fromTarget_ancilla_state] at hh
  exact hh.symm

/-- A visible correlated state has an actual consistent positive joint
witness exactly when its relabeling does. The same witness is transported. -/
theorem informationConvexWithAncilla_toTarget_iff (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U R) (V W : Set P) (hVW : V ⊆ W) (hr : r ≤ R)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × s.RegionBasis V)) :
    ρ ∈ (constraints s data W r hr).informationConvexWithAncilla A (s.regionSites_mono hVW) ↔
      ((e.toTarget V).ancilla A).mapState ρ ∈
        (constraints t data (e.map '' W) r hr).informationConvexWithAncilla A
          (t.regionSites_mono (Set.image_mono hVW)) := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨((e.toTarget W).ancilla A).mapState σ,
      (e.witnessStatesWithAncilla_toTarget_iff he data W hr A σ).mp hσ, ?_⟩
    exact e.restriction_toTarget_ancilla_state hVW A σ
  · rintro ⟨σ, hσ, hread⟩
    refine ⟨((e.fromTarget W).ancilla A).mapState σ,
      (e.witnessStatesWithAncilla_fromTarget_iff he data W hr A σ).mp hσ, ?_⟩
    exact (e.restriction_fromTarget_ancilla_state hVW A σ).trans
      ((congrArg ((e.fromTarget V).ancilla A).mapState hread).trans
        (e.fromTarget_toTarget_ancilla_state V A ρ))

theorem informationConvexWithAncilla_fromTarget_iff (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U R) (V W : Set P) (hVW : V ⊆ W) (hr : r ≤ R)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.RegionBasis (e.map '' V))) :
    ρ ∈ (constraints t data (e.map '' W) r hr).informationConvexWithAncilla A
        (t.regionSites_mono (Set.image_mono hVW)) ↔
      ((e.fromTarget V).ancilla A).mapState ρ ∈
        (constraints s data W r hr).informationConvexWithAncilla A (s.regionSites_mono hVW) := by
  have hh := e.informationConvexWithAncilla_toTarget_iff he data V W hVW hr A
    (((e.fromTarget V).ancilla A).mapState ρ)
  rw [e.toTarget_fromTarget_ancilla_state] at hh
  exact hh.symm

/-- Inverse CPTP channels act on every full correlated information-convex
state, for any finite auxiliary system. -/
def informationConvexWithAncilla_channelIso (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U R) (V W : Set P) (hVW : V ⊆ W) (hr : r ≤ R)
    (A : Type*) [Fintype A] [DecidableEq A] :
    ChannelIso
      ((constraints s data W r hr).informationConvexWithAncilla A (s.regionSites_mono hVW))
      ((constraints t data (e.map '' W) r hr).informationConvexWithAncilla A
        (t.regionSites_mono (Set.image_mono hVW))) where
  forward := (e.toTarget V).ancilla A
  backward := (e.fromTarget V).ancilla A
  forward_mem ρ hρ := (e.informationConvexWithAncilla_toTarget_iff he data V W hVW hr A ρ).mp hρ
  backward_mem ρ hρ := (e.informationConvexWithAncilla_fromTarget_iff he data V W hVW hr A ρ).mp hρ
  backward_forward ρ _ := e.fromTarget_toTarget_ancilla_state V A ρ
  forward_backward ρ _ := e.toTarget_fromTarget_ancilla_state V A ρ

/-- The physical forward and backward channels are chosen before the
auxiliary system; only tensoring with its identity depends on that system. -/
theorem exists_uniform_informationConvexWithAncilla_channelIso
    (he : Topology.IsEmbedding e.map) (data : BallDataOn H U R)
    (V W : Set P) (hVW : V ⊆ W) (hr : r ≤ R) :
    ∃ F : QChannel (s.RegionBasis V) (t.RegionBasis (e.map '' V)),
      ∃ G : QChannel (t.RegionBasis (e.map '' V)) (s.RegionBasis V),
        ∀ (A : Type uA) [Fintype A] [DecidableEq A],
          ∃ iso : ChannelIso
            ((constraints s data W r hr).informationConvexWithAncilla A (s.regionSites_mono hVW))
            ((constraints t data (e.map '' W) r hr).informationConvexWithAncilla A
              (t.regionSites_mono (Set.image_mono hVW))),
            iso.forward = F.ancilla A ∧ iso.backward = G.ancilla A := by
  refine ⟨e.toTarget V, e.fromTarget V, ?_⟩
  intro A _ _
  exact ⟨e.informationConvexWithAncilla_channelIso he data V W hVW hr A, rfl, rfl⟩

end ExtendibilityPaper.ImmersedConstraints.SourceEmbedding

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.traceLeft_toTarget_state,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.witnessStatesWithAncilla_toTarget_iff,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.witnessStatesWithAncilla_fromTarget_iff,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexWithAncilla_toTarget_iff,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexWithAncilla_fromTarget_iff,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexWithAncilla_channelIso,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.exists_uniform_informationConvexWithAncilla_channelIso] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
