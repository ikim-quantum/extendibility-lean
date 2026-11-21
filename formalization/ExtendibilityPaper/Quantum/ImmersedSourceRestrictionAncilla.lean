import ExtendibilityPaper.Quantum.ImmersedConstraintsBasic
import ExtendibilityPaper.Quantum.FiniteSystemAncilla

/-! Literal source partial traces compose with every correlated spectator. -/
noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints.Source

universe u v w
variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]

theorem restriction_trans_ancilla (s : Source H P) {V W Z : Set P}
    (hVW : V ⊆ W) (hWZ : W ⊆ Z)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × s.RegionBasis Z)) :
    ((s.restriction hVW).ancilla A).mapState
      (((s.restriction hWZ).ancilla A).mapState ρ) =
    ((s.restriction (hVW.trans hWZ)).ancilla A).mapState ρ := by
  apply QState.ext
  exact FiniteSystem.restriction_comp_ancilla (H := s.localBasis) A
    (s := s.regionSites Z) (t := s.regionSites W) (u := s.regionSites V)
    (s.regionSites_mono hWZ) (s.regionSites_mono hVW) ρ.val

end ExtendibilityPaper.ImmersedConstraints.Source

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.ImmersedConstraints.Source.restriction_trans_ancilla do
    unless allowed.contains ax do
      throwError "Source restriction composition depends on forbidden axiom {ax}"
