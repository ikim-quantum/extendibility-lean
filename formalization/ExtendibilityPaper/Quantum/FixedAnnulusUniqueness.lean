import ExtendibilityPaper.Quantum.ImmersedAdmittedCircuit
import ExtendibilityPaper.Quantum.ImmersedSourceRestrictionAncilla

/-!
# Fixed-marginal uniqueness from an admitted reconstruction circuit

This is the quantum step for a terminal fixed annulus. An actual geometric
circuit must grow the fixed collar to the entire visible source, with every
complete reference-ball branch inside the chosen witness region. Raw local
extendibility then produces a single physical recovery channel, uniform in
spectators and witnesses. No uniqueness or quantum recovery is a premise.

The construction of such a circuit across the entire terminal annulus is a
separate geometric obligation; the existing depth-five-radius circuit alone
does not discharge it.
-/

noncomputable section
namespace ExtendibilityPaper.FixedAnnulusUniqueness

open Set ImmersedConstraints Geometry.MicroRecipe
universe u v w uA
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
variable [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {U : Set E} {R r : ℝ} (data : BallDataOn H U R)
variable {B V W : Set P} {Γ : Set (Configuration E)} {C : Geometry.Circuit P}
variable (hC : C.Transforms B V)
variable (hp : HasAdmittedRecipeProvenance s (U := U) (R := R) W r Γ C)
variable (hBV : B ⊆ V) (hVW : V ⊆ W) (hr : r ≤ R)
variable (hdata : Admission.IsReferenceExtendible data Γ)

include hC hp hdata

/-- A geometric reconstruction supplies one actual physical recovery for
all positive visible states admitted by the witness and all spectators. -/
theorem exists_recovery_of_admittedCircuit :
    ∃ Φ : QChannel (s.RegionBasis B) (s.RegionBasis V),
      ∀ (A : Type uA) [Fintype A] [DecidableEq A],
        ∀ ρ ∈ (constraints s data W r hr).informationConvexWithAncilla A
          (s.regionSites_mono hVW),
          (Φ.ancilla A).mapState (((s.restriction hBV).ancilla A).mapState ρ) = ρ := by
  obtain ⟨Φ,hΦ⟩ := exists_channel_of_admittedCircuit s data hC hp (hBV.trans hVW) hVW hr hdata
  refine ⟨Φ,?_⟩
  intro A _ _ ρ hρ
  obtain ⟨σ,hσ,rfl⟩ := hρ
  change (Φ.ancilla A).mapState
    (((s.restriction hBV).ancilla A).mapState (((s.restriction hVW).ancilla A).mapState σ)) = _
  rw [s.restriction_trans_ancilla hBV hVW A σ]
  exact hΦ A σ hσ

/-- Equality of the fixed joint marginal determines the whole visible
state, derived from the original local extendibility and actual gate provenance. -/
theorem readout_injOn_of_admittedCircuit (A : Type uA) [Fintype A] [DecidableEq A] :
    InjOn ((s.restriction hBV).ancilla A).mapState
      ((constraints s data W r hr).informationConvexWithAncilla A (s.regionSites_mono hVW)) := by
  obtain ⟨Φ,hΦ⟩ := exists_recovery_of_admittedCircuit s data hC hp hBV hVW hr hdata
  intro ρ hρ σ hσ heq
  exact (hΦ A ρ hρ).symm.trans
    ((congrArg (Φ.ancilla A).mapState heq).trans (hΦ A σ hσ))

/-- Each prescribed joint collar state has at most one positive extension
in the actual witness-defined visible information convex. -/
theorem fixed_fiber_subsingleton_of_admittedCircuit
    (A : Type uA) [Fintype A] [DecidableEq A] (τ : QState (A × s.RegionBasis B)) :
    ({ρ ∈ (constraints s data W r hr).informationConvexWithAncilla A
      (s.regionSites_mono hVW) | ((s.restriction hBV).ancilla A).mapState ρ = τ} :
        Set (QState (A × s.RegionBasis V))).Subsingleton := by
  intro ρ hρ σ hσ
  exact readout_injOn_of_admittedCircuit s data hC hp hBV hVW hr hdata A
    hρ.1 hσ.1 (hρ.2.trans hσ.2.symm)

/-- An actual consistent positive witness gives the unique relative state.
This records nonemptiness separately from the reconstruction argument. -/
theorem fixed_fiber_eq_singleton_of_admittedCircuit
    (A : Type uA) [Fintype A] [DecidableEq A]
    (σ : QState (A × s.RegionBasis W))
    (hσ : σ ∈ (constraints s data W r hr).witnessStatesWithAncilla A) :
    {ρ ∈ (constraints s data W r hr).informationConvexWithAncilla A
      (s.regionSites_mono hVW) | ((s.restriction hBV).ancilla A).mapState ρ =
        ((s.restriction (hBV.trans hVW)).ancilla A).mapState σ} =
      {((s.restriction hVW).ancilla A).mapState σ} := by
  apply (fixed_fiber_subsingleton_of_admittedCircuit s data hC hp hBV hVW hr hdata A _).eq_singleton_of_mem
  exact ⟨⟨σ,hσ,rfl⟩,s.restriction_trans_ancilla hBV hVW A σ⟩

end ExtendibilityPaper.FixedAnnulusUniqueness

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FixedAnnulusUniqueness.exists_recovery_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusUniqueness.readout_injOn_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusUniqueness.fixed_fiber_subsingleton_of_admittedCircuit,
      ``ExtendibilityPaper.FixedAnnulusUniqueness.fixed_fiber_eq_singleton_of_admittedCircuit] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
