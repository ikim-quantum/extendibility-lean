import ExtendibilityPaper.Quantum.ImmersedSourceCircuit
import ExtendibilityPaper.Quantum.PatchUntouched

/-!
# Untouched common-core identity for the actual immersed branch channels

The same channels selected from the admitted reference recoveries preserve
every readout disjoint from all actual geometric gate supports. This holds
on all operators and beside arbitrary spectators, without a consistency or
positive-witness assumption. Source-region circuits retain their literal
occurrences, including distinct immersed sheets at the same physical site.
-/

noncomputable section
namespace ExtendibilityPaper.ImmersedBranchCircuit
open FiniteSystem FiniteLocalAxioms ImmersedConstraints PatchCircuit

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R} {Λ : Set (Configuration H.Site)} {ι : Type*}
variable {F : ConfigurationFamily s data W r Λ ι} {Y Z Q : Finset s.Occurrence}

namespace LayerCircuit

theorem readout_untouched (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set s.Occurrence) (L.gate i).support)
    (X : Operator (Basis s.localBasis Y)) :
    (restriction (H := s.localBasis) hQZ).toLinearMap ((c.channel hr hdata).toLinearMap X) =
      (restriction (H := s.localBasis) hQY).toLinearMap X :=
  (c.toPlan hr hdata).readout_untouched hQY hQZ
    (by simpa only [c.toPlan_geometric] using hdis) X

theorem readout_untouched_linearMap (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set s.Occurrence) (L.gate i).support) :
    (restriction (H := s.localBasis) hQZ).toLinearMap.comp (c.channel hr hdata).toLinearMap =
      (restriction (H := s.localBasis) hQY).toLinearMap := by
  apply LinearMap.ext
  intro X
  exact c.readout_untouched hr hdata hQY hQZ hdis X

theorem readout_untouched_state (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set s.Occurrence) (L.gate i).support)
    (ρ : QState (Basis s.localBasis Y)) :
    (restriction (H := s.localBasis) hQZ).mapState ((c.channel hr hdata).mapState ρ) =
      (restriction (H := s.localBasis) hQY).mapState ρ :=
  QState.ext (c.readout_untouched hr hdata hQY hQZ hdis ρ.val)

theorem readout_untouched_ancilla (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set s.Occurrence) (L.gate i).support)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × Basis s.localBasis Y)) :
    ((restriction (H := s.localBasis) hQZ).ancilla A).toLinearMap
      (((c.channel hr hdata).ancilla A).toLinearMap X) =
      ((restriction (H := s.localBasis) hQY).ancilla A).toLinearMap X :=
  (c.toPlan hr hdata).readout_untouched_ancilla hQY hQZ
    (by simpa only [c.toPlan_geometric] using hdis) A X

theorem readout_untouched_ancilla_state (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set s.Occurrence) (L.gate i).support)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × Basis s.localBasis Y)) :
    ((restriction (H := s.localBasis) hQZ).ancilla A).mapState
      (((c.channel hr hdata).ancilla A).mapState ρ) =
      ((restriction (H := s.localBasis) hQY).ancilla A).mapState ρ :=
  QState.ext (c.readout_untouched_ancilla hr hdata hQY hQZ hdis A ρ.val)

end LayerCircuit
end ExtendibilityPaper.ImmersedBranchCircuit

namespace ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit
open FiniteSystem Geometry.MicroRecipe

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R} {Γ : Set (Configuration E)} {ι : Type*}
variable {F : GeometricConfigurationFamily s data W r Γ ι} {Y Z Q : Set P}

theorem toFiniteCircuit_untouched (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint Q (L.gate i).support) :
    ∀ L ∈ (c.toFiniteCircuit hr).geometric, ∀ i,
      Disjoint (s.regionSites Q : Set s.Occurrence) (L.gate i).support := by
  rw [c.toFiniteCircuit_geometric]
  intro L hL i
  change L ∈ c.geometric.map (fun L => L.pullback s.sourcePoint) at hL
  obtain ⟨L',hL',he⟩ := List.mem_map.mp hL
  subst L
  apply Set.disjoint_left.mpr
  intro x hxQ hxL
  exact Set.disjoint_left.mp (hdis L' hL' i) ((s.mem_regionSites Q x).mp hxQ) hxL

theorem readout_untouched (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint Q (L.gate i).support)
    (X : Operator (s.RegionBasis Y)) :
    (s.restriction hQZ).toLinearMap ((c.channel hr hdata).toLinearMap X) =
      (s.restriction hQY).toLinearMap X :=
  (c.toFiniteCircuit hr).readout_untouched hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)
    (s.regionSites_mono hQY) (s.regionSites_mono hQZ) (c.toFiniteCircuit_untouched hr hdis) X

theorem readout_untouched_linearMap (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint Q (L.gate i).support) :
    (s.restriction hQZ).toLinearMap.comp (c.channel hr hdata).toLinearMap =
      (s.restriction hQY).toLinearMap := by
  apply LinearMap.ext
  intro X
  exact c.readout_untouched hr hdata hQY hQZ hdis X

theorem readout_untouched_state (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint Q (L.gate i).support)
    (ρ : s.RegionState Y) :
    (s.restriction hQZ).mapState ((c.channel hr hdata).mapState ρ) =
      (s.restriction hQY).mapState ρ :=
  QState.ext (c.readout_untouched hr hdata hQY hQZ hdis ρ.val)

theorem readout_untouched_ancilla (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint Q (L.gate i).support)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × s.RegionBasis Y)) :
    ((s.restriction hQZ).ancilla A).toLinearMap (((c.channel hr hdata).ancilla A).toLinearMap X) =
      ((s.restriction hQY).ancilla A).toLinearMap X :=
  (c.toFiniteCircuit hr).readout_untouched_ancilla hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)
    (s.regionSites_mono hQY) (s.regionSites_mono hQZ) (c.toFiniteCircuit_untouched hr hdis) A X

theorem readout_untouched_ancilla_state (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint Q (L.gate i).support)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × s.RegionBasis Y)) :
    ((s.restriction hQZ).ancilla A).mapState (((c.channel hr hdata).ancilla A).mapState ρ) =
      ((s.restriction hQY).ancilla A).mapState ρ :=
  QState.ext (c.readout_untouched_ancilla hr hdata hQY hQZ hdis A ρ.val)

end ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.readout_untouched,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.readout_untouched_linearMap,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.readout_untouched_ancilla_state,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_untouched,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.readout_untouched,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.readout_untouched_ancilla_state] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
