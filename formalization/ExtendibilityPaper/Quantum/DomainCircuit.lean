import ExtendibilityPaper.Quantum.DomainConstraints
import ExtendibilityPaper.Quantum.PatchCircuit

/-!
# Reference-ball consistency supplies circuit recovery references

Every recovery configuration fits a geometrically admitted smaller reference
ball inside the actual witness domain. Its required local density is then
derived by partial tracing that ball's consistency equation.
-/
noncomputable section
namespace ExtendibilityPaper.BallDataOn
open FiniteSystem FiniteLocalAxioms
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U V : Set E} {R r : ℝ}
variable (data : BallDataOn H U R)
variable {hV : Bornology.IsBounded V} {Λ : Set (Configuration H.Site)} {ι : Type*}

/-- Canonical geometric ball constraints imply the actual configuration
constraints, provided every full configuration fits an available reference. -/
theorem IsConsistentOn.configurationConstraints {hr : r ≤ R}
    {σ : H.RegionState V hV} (hσ : data.IsConsistentOn V hV r hr σ)
    (F : data.ConfigurationFamily (H.regionSites V hV) Λ ι)
    (href : ∀ i, Metric.ball (F.center i) r ⊆ V)
    (hpatch : ∀ i, (F.configuration i).support ⊆
      H.regionSites (Metric.ball (F.center i) r) Metric.isBounded_ball) :
    (data.configurationConstraints F).IsConsistent σ := by
  unfold LocalConstraints.IsConsistent ExtendibilityPaper.BallDataOn.configurationConstraints
  intro i
  let q : DomainReference U V R r := ⟨F.center i, href i, F.data_admitted i⟩
  have hq : restrictState (H := H.siteBasis)
      (H.regionSites_mono (U := Metric.ball (F.center i) r) (V := V)
        Metric.isBounded_ball hV (href i)) σ =
      data.reference r hr (F.center i) (F.data_admitted i) := hσ q
  have hh := congrArg (restrictState (H := H.siteBasis) (hpatch i)) hq
  have hre : data.reference r hr (F.center i) (F.data_admitted i) =
      restrictState (H := H.siteBasis)
        (H.regionSites_mono (U := Metric.ball (F.center i) r) (V := Metric.ball (F.center i) R)
          Metric.isBounded_ball Metric.isBounded_ball
          (Metric.ball_subset_ball hr)) (data.state (F.center i) (F.data_admitted i)) := rfl
  rw [hre] at hh
  simpa only [restrictState_trans, finiteMarginal] using hh

/-- The actual circuit reconstructs on canonical geometric outer witnesses;
its microscopic references are obtained from their admitted ball tests. -/
theorem circuit_on_domainWitness {hr : r ≤ R}
    {σ : H.RegionState V hV} (hσ : data.IsConsistentOn V hV r hr σ)
    (F : data.ConfigurationFamily (H.regionSites V hV) Λ ι)
    (href : ∀ i, Metric.ball (F.center i) r ⊆ V)
    (hpatch : ∀ i, (F.configuration i).support ⊆
      H.regionSites (Metric.ball (F.center i) r) Metric.isBounded_ball)
    {Y Z : Finset H.Site} (C : PatchCircuit.Circuit (data.configurationConstraints F) Y Z) :
    C.channel.mapState (restrictState (H := H.siteBasis) C.source_subset σ) =
      restrictState (H := H.siteBasis) C.target_subset σ :=
  C.realizes σ (IsConsistentOn.configurationConstraints data hσ F href hpatch)

/-- A geometrically admitted circuit from one fixed configuration reference
determines the entire visible information-convex state. This is uniqueness
only; constructing such a circuit and a nonempty witness remain separate. -/
theorem informationConvexOn_subsingleton_of_circuit {hr : r ≤ R}
    {Y : Set E} (hY : Bornology.IsBounded Y) (hYV : Y ⊆ V)
    (F : data.ConfigurationFamily (H.regionSites V hV) Λ ι)
    (href : ∀ i, Metric.ball (F.center i) r ⊆ V)
    (hpatch : ∀ i, (F.configuration i).support ⊆
      H.regionSites (Metric.ball (F.center i) r) Metric.isBounded_ball)
    (seed : ι)
    (C : PatchCircuit.Circuit (data.configurationConstraints F)
      ((data.configurationConstraints F).patch seed) (H.regionSites Y hY)) :
    (data.informationConvexOn Y V hY hV hYV r hr).Subsingleton := by
  rintro ρ ⟨σ, hσ, rfl⟩ τ ⟨ω, hω, rfl⟩
  apply C.reference_output_subsingleton seed
  · exact ⟨σ, IsConsistentOn.configurationConstraints data hσ F href hpatch, rfl⟩
  · exact ⟨ω, IsConsistentOn.configurationConstraints data hω F href hpatch, rfl⟩

end ExtendibilityPaper.BallDataOn

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.BallDataOn.IsConsistentOn.configurationConstraints,
      ``ExtendibilityPaper.BallDataOn.circuit_on_domainWitness,
      ``ExtendibilityPaper.BallDataOn.informationConvexOn_subsingleton_of_circuit] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
