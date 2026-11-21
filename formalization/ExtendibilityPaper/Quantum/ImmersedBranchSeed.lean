import ExtendibilityPaper.Quantum.ImmersedBranchReference

/-!
# Reconstruction from a subregion of a tested reference ball

A circuit may begin at a closed seed strictly inside an open reference
ball. The input marginal is still fixed by that ball's reference equation.
This preserves the open/closed boundary convention, including sites on a
sphere, and yields uniqueness without assuming a positive witness exists.
-/

noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit

open FiniteSystem Geometry.MicroRecipe

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R} {Γ : Set (Configuration E)} {ι : Type*}
variable {F : GeometricConfigurationFamily s data W r Γ ι} {Y Z : Set P}

/-- The seed marginal is an actual partial trace of the admitted ball state. -/
def seedReference (q : ReferenceQuery s U W R r) (hY : Y ⊆ q.branch.patch)
    (hr : r ≤ R) : s.RegionState Y :=
  (s.restriction hY).mapState (q.branch.reference data hr q.data_admitted)

/-- The circuit chooses its output from the reference seed alone. -/
def seedOutput (c : SourceLayerCircuit F Y Z)
    (q : ReferenceQuery s U W R r) (hY : Y ⊆ q.branch.patch)
    (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ) : s.RegionState Z :=
  (c.channel hr hdata).mapState (seedReference (data := data) q hY hr)

/-- Every consistent outer witness induces the same density on the smaller
seed, even when that seed contains its own boundary sites. -/
theorem seed_restriction_eq (q : ReferenceQuery s U W R r)
    (hY : Y ⊆ q.branch.patch) (hYW : Y ⊆ W) (hr : r ≤ R)
    (ρ : s.RegionState W) (hρ : IsConsistentOn s data W r hr ρ) :
    (s.restriction hYW).mapState ρ = seedReference (data := data) q hY hr := by
  unfold seedReference
  have hq : (s.restriction q.patch_subset).mapState ρ =
      q.branch.reference data hr q.data_admitted := hρ q
  rw [← hq]
  apply QState.ext
  exact (restriction_comp (H := s.localBasis)
    (s := s.regionSites W) (t := s.regionSites q.branch.patch) (u := s.regionSites Y)
    (s.regionSites_mono q.patch_subset) (s.regionSites_mono hY) ρ.val).symm

theorem seed_output_eq (c : SourceLayerCircuit F Y Z)
    (q : ReferenceQuery s U W R r) (hY : Y ⊆ q.branch.patch)
    (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ)
    (ρ : s.RegionState W) (hρ : IsConsistentOn s data W r hr ρ) :
    (s.restriction c.target_subset).mapState ρ = c.seedOutput q hY hr hdata := by
  exact (c.realizes hr hdata ρ hρ).symm.trans
    (congrArg (c.channel hr hdata).mapState
      (seed_restriction_eq q hY c.source_subset hr ρ hρ))

theorem seed_output_mem_eq (c : SourceLayerCircuit F Y Z)
    (q : ReferenceQuery s U W R r) (hY : Y ⊆ q.branch.patch)
    (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ)
    (ρ : s.RegionState Z)
    (hρ : ρ ∈ informationConvexOn s data Z W c.target_subset r hr) :
    ρ = c.seedOutput q hY hr hdata := by
  obtain ⟨σ,hσ,rfl⟩ := hρ
  exact c.seed_output_eq q hY hr hdata σ hσ

/-- Only a tested enclosing ball is needed for the initial region. No
consistent positive witness is assumed or manufactured by uniqueness. -/
theorem seed_output_subsingleton (c : SourceLayerCircuit F Y Z)
    (q : ReferenceQuery s U W R r) (hY : Y ⊆ q.branch.patch)
    (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ) :
    (informationConvexOn s data Z W c.target_subset r hr).Subsingleton := by
  intro ρ hρ σ hσ
  exact (c.seed_output_mem_eq q hY hr hdata ρ hρ).trans
    (c.seed_output_mem_eq q hY hr hdata σ hσ).symm

theorem seed_output_eq_singleton (c : SourceLayerCircuit F Y Z)
    (q : ReferenceQuery s U W R r) (hY : Y ⊆ q.branch.patch)
    (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ)
    (hne : ∃ ρ : s.RegionState W, IsConsistentOn s data W r hr ρ) :
    informationConvexOn s data Z W c.target_subset r hr =
      {c.seedOutput q hY hr hdata} := by
  ext ρ
  constructor
  · intro hρ
    exact Set.mem_singleton_iff.mpr (c.seed_output_mem_eq q hY hr hdata ρ hρ)
  · intro hρ
    obtain ⟨σ,hσ⟩ := hne
    exact ⟨σ,hσ,(c.seed_output_eq q hY hr hdata σ hσ).trans
      (Set.mem_singleton_iff.mp hρ).symm⟩

end ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seed_restriction_eq,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seed_output_eq,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seed_output_subsingleton,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.seed_output_eq_singleton] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
