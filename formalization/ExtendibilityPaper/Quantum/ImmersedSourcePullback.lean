import ExtendibilityPaper.Quantum.ImmersedSourceConsistencyAncilla
import ExtendibilityPaper.Quantum.ImmersedSourceRestrictionAncilla

/-!
# Restricting positive witnesses to an embedded subsource

The host and subsource may have different source spaces. Their full witness
regions are related by an actual source embedding, and restriction keeps
every reference-ball branch contained in the smaller witness. The same
physical channel acts with any correlated spectator. In particular, visible
containment alone is never used to assert existence of a positive witness.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.ImmersedConstraints.SourceEmbedding

open FiniteSystem Matrix Set
universe u v w w'
variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable {Q : Type w'} [TopologicalSpace Q] [CompactSpace Q]
variable {s : Source H P} {t : Source H Q} (e : SourceEmbedding s t)

/-- Literal host partial trace followed by the subsource's own occurrence
coordinates. Defined before any state, spectator, or local data are chosen. -/
def pullback {V : Set P} {W : Set Q} (hVW : e.map '' V ⊆ W) :
    QChannel (t.RegionBasis W) (s.RegionBasis V) :=
  (e.fromTarget V).comp (t.restriction hVW)

/-- Nested source restriction commutes on all operators. -/
theorem restriction_pullback {V Z : Set P} {W : Set Q}
    (hVZ : V ⊆ Z) (hZW : e.map '' Z ⊆ W) (X : Operator (t.RegionBasis W)) :
    (s.restriction hVZ).toLinearMap ((e.pullback hZW).toLinearMap X) =
      (e.pullback ((Set.image_mono hVZ).trans hZW)).toLinearMap X := by
  change (s.restriction hVZ).toLinearMap
    ((e.fromTarget Z).toLinearMap ((t.restriction hZW).toLinearMap X)) =
    (e.fromTarget V).toLinearMap
      ((t.restriction ((Set.image_mono hVZ).trans hZW)).toLinearMap X)
  rw [e.restriction_fromTarget]
  apply congrArg (e.fromTarget V).toLinearMap
  exact restriction_comp (H := t.localBasis) (t.regionSites_mono hZW)
    (t.regionSites_mono (Set.image_mono hVZ)) X

/-- Enlarging the host has the same literal restriction channel. -/
theorem pullback_restriction {V : Set P} {W Z : Set Q}
    (hVW : e.map '' V ⊆ W) (hWZ : W ⊆ Z) (X : Operator (t.RegionBasis Z)) :
    (e.pullback hVW).toLinearMap ((t.restriction hWZ).toLinearMap X) =
      (e.pullback (hVW.trans hWZ)).toLinearMap X := by
  change (e.fromTarget V).toLinearMap
      ((t.restriction hVW).toLinearMap ((t.restriction hWZ).toLinearMap X)) =
    (e.fromTarget V).toLinearMap ((t.restriction (hVW.trans hWZ)).toLinearMap X)
  apply congrArg (e.fromTarget V).toLinearMap
  exact restriction_comp (H := t.localBasis) (t.regionSites_mono hWZ)
    (t.regionSites_mono hVW) X

theorem restriction_pullback_ancilla {V Z : Set P} {W : Set Q}
    (hVZ : V ⊆ Z) (hZW : e.map '' Z ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × t.RegionBasis W)) :
    ((s.restriction hVZ).ancilla A).toLinearMap (((e.pullback hZW).ancilla A).toLinearMap X) =
      ((e.pullback ((Set.image_mono hVZ).trans hZW)).ancilla A).toLinearMap X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (e.restriction_pullback hVZ hZW (bipartiteBlock X a b)) x) y

theorem pullback_restriction_ancilla {V : Set P} {W Z : Set Q}
    (hVW : e.map '' V ⊆ W) (hWZ : W ⊆ Z)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × t.RegionBasis Z)) :
    ((e.pullback hVW).ancilla A).toLinearMap (((t.restriction hWZ).ancilla A).toLinearMap X) =
      ((e.pullback (hVW.trans hWZ)).ancilla A).toLinearMap X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (e.pullback_restriction hVW hWZ (bipartiteBlock X a b)) x) y

theorem traceLeft_pullback {V : Set P} {W : Set Q} (hVW : e.map '' V ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × t.RegionBasis W)) :
    (QChannel.traceLeft A (s.RegionBasis V)).mapState
      (((e.pullback hVW).ancilla A).mapState ρ) =
    (e.pullback hVW).mapState ((QChannel.traceLeft A (t.RegionBasis W)).mapState ρ) :=
  QState.ext (ancilla_traceLeft (e.pullback hVW) ρ.val)

variable [ProperSpace E] {U : Set E} {R r : ℝ}
variable (he : Topology.IsEmbedding e.map) (data : BallDataOn H U R)
include he

/-- Whole-branch consistency follows from the actual positive host state. -/
theorem pullback_isConsistent {V : Set P} {W : Set Q}
    (hVW : e.map '' V ⊆ W) (hr : r ≤ R) (ρ : t.RegionState W)
    (hρ : IsConsistentOn t data W r hr ρ) :
    IsConsistentOn s data V r hr ((e.pullback hVW).mapState ρ) := by
  rw [pullback, QChannel.mapState_comp]
  exact (e.isConsistentOn_fromTarget_iff he data V hr _).mp
    (IsConsistentOn.restrict t data hρ hVW)

/-- The physical pullback preserves arbitrary spectator correlations while
testing every complete ball branch in the subsource's witness. -/
theorem pullback_mem_witnessStatesWithAncilla {V : Set P} {W : Set Q}
    (hVW : e.map '' V ⊆ W) (hr : r ≤ R)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × t.RegionBasis W))
    (hρ : ρ ∈ (constraints t data W r hr).witnessStatesWithAncilla A) :
    ((e.pullback hVW).ancilla A).mapState ρ ∈
      (constraints s data V r hr).witnessStatesWithAncilla A := by
  change IsConsistentOn s data V r hr
    ((QChannel.traceLeft A (s.RegionBasis V)).mapState
      (((e.pullback hVW).ancilla A).mapState ρ))
  rw [e.traceLeft_pullback]
  exact e.pullback_isConsistent he data hVW hr _ hρ

/-- A visible host state is restricted using its actual outer witness;
the smaller witness must itself embed into the host witness. -/
theorem pullback_mem_informationConvexOn {V W : Set P} {X Y : Set Q}
    (hVW : V ⊆ W) (hXY : X ⊆ Y)
    (hVX : e.map '' V ⊆ X) (hWY : e.map '' W ⊆ Y) (hr : r ≤ R)
    (ρ : t.RegionState X) (hρ : ρ ∈ informationConvexOn t data X Y hXY r hr) :
    (e.pullback hVX).mapState ρ ∈ informationConvexOn s data V W hVW r hr := by
  obtain ⟨σ,hσ,rfl⟩ := hρ
  refine ⟨(e.pullback hWY).mapState σ,e.pullback_isConsistent he data hWY hr σ hσ,?_⟩
  apply QState.ext
  exact (e.restriction_pullback hVW hWY σ.val).trans
    (e.pullback_restriction hVX hXY σ.val).symm

theorem pullback_mem_informationConvexWithAncilla {V W : Set P} {X Y : Set Q}
    (hVW : V ⊆ W) (hXY : X ⊆ Y)
    (hVX : e.map '' V ⊆ X) (hWY : e.map '' W ⊆ Y) (hr : r ≤ R)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × t.RegionBasis X))
    (hρ : ρ ∈ (constraints t data Y r hr).informationConvexWithAncilla A
      (t.regionSites_mono hXY)) :
    ((e.pullback hVX).ancilla A).mapState ρ ∈
      (constraints s data W r hr).informationConvexWithAncilla A (s.regionSites_mono hVW) := by
  obtain ⟨σ,hσ,rfl⟩ := hρ
  refine ⟨((e.pullback hWY).ancilla A).mapState σ,
    e.pullback_mem_witnessStatesWithAncilla he data hWY hr A σ hσ,?_⟩
  apply QState.ext
  exact (e.restriction_pullback_ancilla hVW hWY A σ.val).trans
    (e.pullback_restriction_ancilla hVX hXY A σ.val).symm

end ExtendibilityPaper.ImmersedConstraints.SourceEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_pullback,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_restriction,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_pullback_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_restriction_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.traceLeft_pullback,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_isConsistent,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_mem_witnessStatesWithAncilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_mem_informationConvexOn,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_mem_informationConvexWithAncilla] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
