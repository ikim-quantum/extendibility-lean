import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness

/-!
# A smaller purified reference inside a larger finite data domain

The ball data come from the supplied density on U. The correlated reference
lives only on X₀⊆U, and its marginal is the restriction of that density. A
selected source host physically contained in X₀ therefore receives an actual
positive witness for the original data on U. No extension of the joint state
from X₀ to U is assumed or constructed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology

namespace ExtendibilityPaper.FiniteEmbeddedReferenceWindow
open ImmersedConstraints FiniteSystem Matrix
universe u v w uA
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {W V : Set P} (hW : InjOn s.map W)
variable {U X₀ : Set E} (hU : Bornology.IsBounded U) (hX : Bornology.IsBounded X₀)
variable (hXU : X₀⊆U) (hWX : s.map '' W ⊆ X₀)

/-- Restriction through the smaller reference window is the same physical
channel as restricting directly from the larger data domain. -/
theorem toSource_restrict_operator (X : Operator (H.RegionBasis U hU)) :
    (FiniteEmbeddedWitness.toSource s hW hX hWX).toLinearMap
      ((H.restriction hX hU hXU).toLinearMap X) =
      (FiniteEmbeddedWitness.toSource s hW hU (hWX.trans hXU)).toLinearMap X := by
  exact congrArg (FiniteEmbeddedWitness.fromPhysical s hW (hX.subset hWX)).toLinearMap
    (FiniteSystem.restriction_comp (H:=H.siteBasis) (H.regionSites_mono hX hU hXU)
      (H.regionSites_mono (hX.subset hWX) hX hWX) X)

theorem toSource_restrict (σ : H.RegionState U hU) :
    (FiniteEmbeddedWitness.toSource s hW hX hWX).mapState
      ((H.restriction hX hU hXU).mapState σ) =
      (FiniteEmbeddedWitness.toSource s hW hU (hWX.trans hXU)).mapState σ :=
  QState.ext (toSource_restrict_operator s hW hU hX hXU hWX σ.val)

theorem toSource_restrict_ancilla (A : Type uA) [Fintype A] [DecidableEq A]
    (X : Operator (A × H.RegionBasis U hU)) :
    ((FiniteEmbeddedWitness.toSource s hW hX hWX).ancilla A).toLinearMap
      (((H.restriction hX hU hXU).ancilla A).toLinearMap X) =
      ((FiniteEmbeddedWitness.toSource s hW hU (hWX.trans hXU)).ancilla A).toLinearMap X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (toSource_restrict_operator s hW hU hX hXU hWX
    (bipartiteBlock X a b)) x) y

variable {R r : ℝ}

/-- The smaller reference marginal satisfies every complete admitted branch
of the source host for the unchanged ball data on U. -/
theorem toSource_isConsistent (σ : H.RegionState U hU) (hr : r≤R) :
    IsConsistentOn s (BallDataOn.ofFiniteState (R:=R) hU σ) W r hr
      ((FiniteEmbeddedWitness.toSource s hW hX hWX).mapState
        ((H.restriction hX hU hXU).mapState σ)) := by
  rw [toSource_restrict]
  exact FiniteEmbeddedWitness.toSource_isConsistent s hW hU (hWX.trans hXU) σ hr

/-- An arbitrary correlated extension of the X₀ marginal supplies a positive
source witness for the data on U. It need not extend to a state on A×U. -/
theorem toSource_mem_witnessStatesWithAncilla (σ : H.RegionState U hU) (hr : r≤R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis X₀ hX))
    (hρ : (QChannel.traceLeft A _).mapState ρ = (H.restriction hX hU hXU).mapState σ) :
    ((FiniteEmbeddedWitness.toSource s hW hX hWX).ancilla A).mapState ρ ∈
      (constraints s (BallDataOn.ofFiniteState (R:=R) hU σ) W r hr).witnessStatesWithAncilla A := by
  change IsConsistentOn s _ W r hr _
  have ht : (QChannel.traceLeft A _).mapState
      (((FiniteEmbeddedWitness.toSource s hW hX hWX).ancilla A).mapState ρ) =
      (FiniteEmbeddedWitness.toSource s hW hX hWX).mapState ((QChannel.traceLeft A _).mapState ρ) := by
    apply QState.ext
    exact FiniteSystem.ancilla_traceLeft (FiniteEmbeddedWitness.toSource s hW hX hWX) ρ.val
  rw [ht,hρ]
  exact toSource_isConsistent s hW hU hX hXU hWX σ hr

/-- Visible joint information-convex membership has an actual positive
selected-host witness, while its reference window remains X₀. -/
theorem toSource_mem_informationConvexWithAncilla (σ : H.RegionState U hU)
    (hVW : V⊆W) (hr : r≤R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis X₀ hX))
    (hρ : (QChannel.traceLeft A _).mapState ρ = (H.restriction hX hU hXU).mapState σ) :
    ((FiniteEmbeddedWitness.toSource s (hW.mono hVW) hX
      ((image_mono hVW).trans hWX)).ancilla A).mapState ρ ∈
      (constraints s (BallDataOn.ofFiniteState (R:=R) hU σ) W r hr).informationConvexWithAncilla A
        (s.regionSites_mono hVW) := by
  exact ⟨((FiniteEmbeddedWitness.toSource s hW hX hWX).ancilla A).mapState ρ,
    toSource_mem_witnessStatesWithAncilla s hW hU hX hXU hWX σ hr A ρ hρ,
    FiniteEmbeddedWitness.restriction_toSource_ancilla s hW hX hWX hVW A ρ⟩

theorem toSource_mem_informationConvexOn (σ : H.RegionState U hU)
    (hVW : V⊆W) (hr : r≤R) :
    (FiniteEmbeddedWitness.toSource s (hW.mono hVW) hX
      ((image_mono hVW).trans hWX)).mapState ((H.restriction hX hU hXU).mapState σ) ∈
      informationConvexOn s (BallDataOn.ofFiniteState (R:=R) hU σ) V W hVW r hr := by
  exact ⟨(FiniteEmbeddedWitness.toSource s hW hX hWX).mapState
    ((H.restriction hX hU hXU).mapState σ),
    toSource_isConsistent s hW hU hX hXU hWX σ hr,
    FiniteEmbeddedWitness.restriction_toSource s hW hX hWX hVW
      ((H.restriction hX hU hXU).mapState σ)⟩

end ExtendibilityPaper.FiniteEmbeddedReferenceWindow

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_restrict_operator,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_restrict,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_restrict_ancilla,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_isConsistent,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_mem_witnessStatesWithAncilla,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_mem_informationConvexWithAncilla,
      ``ExtendibilityPaper.FiniteEmbeddedReferenceWindow.toSource_mem_informationConvexOn] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
