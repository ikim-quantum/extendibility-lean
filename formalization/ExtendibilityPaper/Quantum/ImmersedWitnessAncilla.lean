import ExtendibilityPaper.Quantum.ImmersedConstraints
import ExtendibilityPaper.Quantum.PatchReplacement

/-!
# Positive witness construction beside arbitrary spectators

When one physical channel constructs a consistent outer witness from each
admissible input witness, its tensor extension does the same beside every
finite spectator. The joint output itself is the positive witness; its
visible restriction therefore belongs to the correlated information convex.
-/

noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints

open FiniteSystem

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {U : Set E} {R r : ℝ} (data : BallDataOn H U R)
variable {W Y Z V : Set P} (hr : r ≤ R) (hY : Y ⊆ W)
variable (Φ : QChannel (s.RegionBasis Y) (s.RegionBasis Z))

omit [ProperSpace E] in
/-- The physical marginal commutes with the same local channel and input
restriction, with no condition on spectator correlations. -/
theorem witness_output_traceLeft (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × s.RegionBasis W)) :
    (QChannel.traceLeft A (s.RegionBasis Z)).mapState
        ((Φ.ancilla A).mapState (((s.restriction hY).ancilla A).mapState ρ)) =
      Φ.mapState ((s.restriction hY).mapState
        ((QChannel.traceLeft A (s.RegionBasis W)).mapState ρ)) := by
  apply QState.ext
  exact (ancilla_traceLeft Φ (((s.restriction hY).ancilla A).toLinearMap ρ.val)).trans
    (congrArg Φ.toLinearMap (ancilla_traceLeft (s.restriction hY) ρ.val))

/-- A proved physical witness-construction property automatically holds for
the unchanged physical channel beside every finite spectator. -/
theorem witness_output_consistent_ancilla
    (hΦ : ∀ ρ : s.RegionState W, IsConsistentOn s data W r hr ρ →
      IsConsistentOn s data Z r hr (Φ.mapState ((s.restriction hY).mapState ρ)))
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × s.RegionBasis W))
    (hρ : ρ ∈ (constraints s data W r hr).witnessStatesWithAncilla A) :
    (Φ.ancilla A).mapState (((s.restriction hY).ancilla A).mapState ρ) ∈
      (constraints s data Z r hr).witnessStatesWithAncilla A := by
  change IsConsistentOn s data Z r hr
    ((QChannel.traceLeft A (s.RegionBasis Z)).mapState
      ((Φ.ancilla A).mapState (((s.restriction hY).ancilla A).mapState ρ)))
  rw [witness_output_traceLeft]
  exact hΦ _ hρ

/-- The constructed joint witness realizes every visible output restriction,
so no separate extension-existence premise is introduced. -/
theorem witness_output_mem_informationConvexWithAncilla (hV : V ⊆ Z)
    (hΦ : ∀ ρ : s.RegionState W, IsConsistentOn s data W r hr ρ →
      IsConsistentOn s data Z r hr (Φ.mapState ((s.restriction hY).mapState ρ)))
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × s.RegionBasis W))
    (hρ : ρ ∈ (constraints s data W r hr).witnessStatesWithAncilla A) :
    ((s.restriction hV).ancilla A).mapState
        ((Φ.ancilla A).mapState (((s.restriction hY).ancilla A).mapState ρ)) ∈
      (constraints s data Z r hr).informationConvexWithAncilla A (s.regionSites_mono hV) :=
  ⟨_, witness_output_consistent_ancilla s data hr hY Φ hΦ A ρ hρ, rfl⟩

omit [ProperSpace E] in
/-- Trace preservation retains the spectator density exactly, even before
imposing any reference equations on the input. -/
theorem witness_output_preserves_spectator (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × s.RegionBasis W)) :
    Matrix.partialTraceRight
        ((Φ.ancilla A).mapState (((s.restriction hY).ancilla A).mapState ρ)).val =
      Matrix.partialTraceRight ρ.val :=
  (ancilla_traceRight Φ (((s.restriction hY).ancilla A).toLinearMap ρ.val)).trans
    (ancilla_traceRight (s.restriction hY) ρ.val)

end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.ImmersedConstraints.witness_output_traceLeft,
      ``ExtendibilityPaper.ImmersedConstraints.witness_output_consistent_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.witness_output_mem_informationConvexWithAncilla,
      ``ExtendibilityPaper.ImmersedConstraints.witness_output_preserves_spectator] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
