import ExtendibilityPaper.Quantum.ImmersedSourceCircuit

/-!
# Circuit outputs from a fixed branch reference

An ordinary layer circuit reconstructs the target marginal of every positive
outer witness satisfying all ball-section tests. Starting at a tested branch
therefore computes the only possible target state. This gives a singleton
upper bound without assuming a witness exists; equality with that singleton
requires an explicit consistent positive witness.
-/

noncomputable section
namespace ExtendibilityPaper
open FiniteSystem

namespace PatchCircuit.LayerPlan
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z : Finset Ω} {ι : Type*} {D : LocalConstraints H W ι}

/-- Ordinary reconstruction follows from the actual serialized recovery
circuit and its final physical partial trace. -/
theorem realizes (p : LayerPlan D Y Z) :
    Realizes D.witnessStates (restriction p.source_subset)
      (restriction p.target_subset) p.channel := by
  intro σ hσ
  rw [channel, QChannel.mapState_comp, p.serialized.realizes σ hσ]
  exact restrictState_trans _ _ _

namespace Sequence

theorem realizes (c : Sequence D Y Z) :
    Realizes D.witnessStates (restriction c.source_subset)
      (restriction c.target_subset) c.channel := by
  induction c with
  | nil hY =>
    intro σ _
    exact restrictState_trans _ _ _
  | cons p t ih =>
    intro σ hσ
    rw [channel, QChannel.mapState_comp, p.realizes σ hσ]
    exact ih σ hσ

end Sequence
end PatchCircuit.LayerPlan

namespace ImmersedBranchCircuit
open ImmersedConstraints FiniteLocalAxioms
universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R} {Λ : Set (Configuration H.Site)} {ι : Type*}
variable {F : ConfigurationFamily s data W r Λ ι} {Y Z : Finset s.Occurrence}

theorem LayerStep.realizes (p : LayerStep F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) :
    Realizes (ImmersedConstraints.constraints s data W r hr).witnessStates
      (restriction (H := s.localBasis) p.source_subset)
      (restriction (H := s.localBasis) p.target_subset) (p.channel hr hdata) := by
  intro σ hσ
  exact (p.toPlan hr hdata).realizes σ (F.witnessStates_subset hr hσ)

namespace LayerCircuit

/-- The compiled circuit realizes the full ball-reference family, although
its gates use only the selected microscopic configurations. -/
theorem realizes (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) :
    Realizes (ImmersedConstraints.constraints s data W r hr).witnessStates
      (restriction (H := s.localBasis) c.source_subset)
      (restriction (H := s.localBasis) c.target_subset) (c.channel hr hdata) := by
  intro σ hσ
  exact (c.toPlan hr hdata).realizes σ (F.witnessStates_subset hr hσ)

/-- A normalized candidate target density, computed solely from the supplied
branch reference and the circuit's actual CPTP channel. -/
def referenceOutput (q : ReferenceQuery s U W R r)
    (c : LayerCircuit F (s.regionSites q.branch.patch) Y)
    (hr : r ≤ R) (hdata : data.IsExtendible Λ) : QState (Basis s.localBasis Y) :=
  (c.channel hr hdata).mapState (q.branch.reference data hr q.data_admitted)

/-- Every consistent positive outer witness has this exact target density. -/
theorem reference_output_eq (q : ReferenceQuery s U W R r)
    (c : LayerCircuit F (s.regionSites q.branch.patch) Y)
    (hr : r ≤ R) (hdata : data.IsExtendible Λ) (ρ : s.RegionState W)
    (hρ : IsConsistentOn s data W r hr ρ) :
    restrictState (H := s.localBasis) c.target_subset ρ = c.referenceOutput q hr hdata := by
  have hseed : (restriction (H := s.localBasis) c.source_subset).mapState ρ =
      q.branch.reference data hr q.data_admitted := hρ q
  exact (c.realizes hr hdata ρ hρ).symm.trans
    (congrArg (c.channel hr hdata).mapState hseed)

theorem reference_output_mem_eq (q : ReferenceQuery s U W R r)
    (c : LayerCircuit F (s.regionSites q.branch.patch) Y)
    (hr : r ≤ R) (hdata : data.IsExtendible Λ) (ρ : QState (Basis s.localBasis Y))
    (hρ : ρ ∈ (ImmersedConstraints.constraints s data W r hr).informationConvex c.target_subset) :
    ρ = c.referenceOutput q hr hdata := by
  obtain ⟨σ, hσ, rfl⟩ := hρ
  exact c.reference_output_eq q hr hdata σ hσ

/-- This upper bound is valid even if there is no consistent outer witness. -/
theorem reference_output_subset_singleton (q : ReferenceQuery s U W R r)
    (c : LayerCircuit F (s.regionSites q.branch.patch) Y)
    (hr : r ≤ R) (hdata : data.IsExtendible Λ) :
    (ImmersedConstraints.constraints s data W r hr).informationConvex c.target_subset ⊆
      {c.referenceOutput q hr hdata} := by
  intro ρ hρ
  exact Set.mem_singleton_iff.mpr (c.reference_output_mem_eq q hr hdata ρ hρ)

theorem reference_output_subsingleton (q : ReferenceQuery s U W R r)
    (c : LayerCircuit F (s.regionSites q.branch.patch) Y)
    (hr : r ≤ R) (hdata : data.IsExtendible Λ) :
    ((ImmersedConstraints.constraints s data W r hr).informationConvex c.target_subset).Subsingleton := by
  intro ρ hρ σ hσ
  exact (c.reference_output_mem_eq q hr hdata ρ hρ).trans
    (c.reference_output_mem_eq q hr hdata σ hσ).symm

/-- Existence of a positive consistent outer witness promotes the upper
bound to equality; no such witness is constructed from pairwise data alone. -/
theorem reference_output_eq_singleton (q : ReferenceQuery s U W R r)
    (c : LayerCircuit F (s.regionSites q.branch.patch) Y)
    (hr : r ≤ R) (hdata : data.IsExtendible Λ)
    (hne : ∃ ρ : s.RegionState W, IsConsistentOn s data W r hr ρ) :
    (ImmersedConstraints.constraints s data W r hr).informationConvex c.target_subset =
      {c.referenceOutput q hr hdata} := by
  apply Set.Subset.antisymm (c.reference_output_subset_singleton q hr hdata)
  intro ρ hρ
  obtain ⟨σ, hσ⟩ := hne
  exact ⟨σ, hσ, (c.reference_output_eq q hr hdata σ hσ).trans
    (Set.mem_singleton_iff.mp hρ).symm⟩

/-- The precise remaining requirement for singleton equality is an actual
consistent positive outer witness. -/
theorem reference_output_eq_singleton_iff (q : ReferenceQuery s U W R r)
    (c : LayerCircuit F (s.regionSites q.branch.patch) Y)
    (hr : r ≤ R) (hdata : data.IsExtendible Λ) :
    (ImmersedConstraints.constraints s data W r hr).informationConvex c.target_subset =
        {c.referenceOutput q hr hdata} ↔
      ∃ ρ : s.RegionState W, IsConsistentOn s data W r hr ρ := by
  constructor
  · intro hh
    apply ((ImmersedConstraints.constraints s data W r hr).informationConvex_nonempty_iff
      c.target_subset).mp
    rw [hh]
    exact Set.singleton_nonempty _
  · exact c.reference_output_eq_singleton q hr hdata

end LayerCircuit
end ImmersedBranchCircuit

namespace ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit
open Geometry.MicroRecipe
universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R} {Γ : Set (Configuration E)} {ι : Type*}
variable {F : GeometricConfigurationFamily s data W r Γ ι} {Y Z : Set P}

theorem realizes (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) :
    Realizes (ImmersedConstraints.constraints s data W r hr).witnessStates
      (s.restriction c.source_subset) (s.restriction c.target_subset) (c.channel hr hdata) :=
  (c.toFiniteCircuit hr).realizes hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)

def referenceOutput (q : ReferenceQuery s U W R r) (c : SourceLayerCircuit F q.branch.patch Y)
    (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ) : s.RegionState Y :=
  (c.channel hr hdata).mapState (q.branch.reference data hr q.data_admitted)

theorem reference_output_eq (q : ReferenceQuery s U W R r)
    (c : SourceLayerCircuit F q.branch.patch Y) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) (ρ : s.RegionState W)
    (hρ : IsConsistentOn s data W r hr ρ) :
    (s.restriction c.target_subset).mapState ρ = c.referenceOutput q hr hdata :=
  (c.toFiniteCircuit hr).reference_output_eq q hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata) ρ hρ

theorem reference_output_subset_singleton (q : ReferenceQuery s U W R r)
    (c : SourceLayerCircuit F q.branch.patch Y) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) :
    informationConvexOn s data Y W c.target_subset r hr ⊆ {c.referenceOutput q hr hdata} :=
  (c.toFiniteCircuit hr).reference_output_subset_singleton q hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)

theorem reference_output_subsingleton (q : ReferenceQuery s U W R r)
    (c : SourceLayerCircuit F q.branch.patch Y) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) :
    (informationConvexOn s data Y W c.target_subset r hr).Subsingleton :=
  (c.toFiniteCircuit hr).reference_output_subsingleton q hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)

theorem reference_output_eq_singleton (q : ReferenceQuery s U W R r)
    (c : SourceLayerCircuit F q.branch.patch Y) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ)
    (hne : ∃ ρ : s.RegionState W, IsConsistentOn s data W r hr ρ) :
    informationConvexOn s data Y W c.target_subset r hr = {c.referenceOutput q hr hdata} :=
  (c.toFiniteCircuit hr).reference_output_eq_singleton q hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata) hne

end ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.realizes,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.realizes,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.realizes,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.reference_output_eq,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.reference_output_subset_singleton,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.reference_output_subsingleton,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.reference_output_eq_singleton_iff,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.realizes,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.reference_output_eq,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.reference_output_subsingleton,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.reference_output_eq_singleton] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
