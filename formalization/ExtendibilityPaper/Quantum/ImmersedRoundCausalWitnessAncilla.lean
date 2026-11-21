import ExtendibilityPaper.Quantum.ImmersedRoundCausalWitness
import ExtendibilityPaper.Quantum.ImmersedWitnessAncilla

/-!
# Constructed round-comparison witnesses with every spectator

The original physical recovery circuit creates one positive joint outer
witness. Its physical marginal is consistent by the proved round-comparison
argument. Every visible joint restriction is therefore in the correlated
information convex. The channel is chosen before the spectator or state.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit

open Geometry Geometry.MicroRecipe ImmersedConstraints FiniteSystem

universe u v
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {P : Type v} [TopologicalSpace P] [CompactSpace P]
variable {s : ImmersedConstraints.Source H P} {U : Set (Ambient d)} {R r micro : ℝ}
variable {data : BallDataOn H U R} {W Y V Winput : Set P} {ι : Type*}
variable {F : ConfigurationFamily s data W r
  (Admission.admittedConfigurations H U R (standardScheduledConfigurations d micro r)) ι}

/-- Actual round comparisons prove consistency of the physical marginal
of the constructed joint output, for the unchanged circuit channel. -/
theorem standard_output_consistent_of_roundCovers_ancilla
    (c : LayerCircuit F (s.regionSites Y) (s.regionSites V))
    (hrpos : 0 < r) (hrR : r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ Winput)
    (covers : ∀ t : ReferenceQuery s U V R r,
      RoundCausalCover c hrpos hrR (standardFiniteExtendible hdata) Winput
        (s.regionSites t.branch.patch))
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × s.RegionBasis Winput))
    (hρ : ρ ∈ (constraints s data Winput r hrR).witnessStatesWithAncilla A) :
    ((c.channel hrR (standardFiniteExtendible hdata)).ancilla A).mapState
        (((s.restriction hY).ancilla A).mapState ρ) ∈
      (constraints s data V r hrR).witnessStatesWithAncilla A :=
  witness_output_consistent_ancilla s data hrR hY (c.channel hrR (standardFiniteExtendible hdata))
    (c.standard_output_consistent_of_roundCovers hrpos hrR hmicro hmicroMax hdata hY covers) A ρ hρ

/-- The output's visible restriction has this very same positive correlated
outer witness; membership does not assume a separately constructed extension. -/
theorem standard_output_mem_informationConvexWithAncilla_of_roundCovers {Z : Set P}
    (c : LayerCircuit F (s.regionSites Y) (s.regionSites V))
    (hrpos : 0 < r) (hrR : r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ Winput) (hZ : Z ⊆ V)
    (covers : ∀ t : ReferenceQuery s U V R r,
      RoundCausalCover c hrpos hrR (standardFiniteExtendible hdata) Winput
        (s.regionSites t.branch.patch))
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × s.RegionBasis Winput))
    (hρ : ρ ∈ (constraints s data Winput r hrR).witnessStatesWithAncilla A) :
    ((s.restriction hZ).ancilla A).mapState
        (((c.channel hrR (standardFiniteExtendible hdata)).ancilla A).mapState
          (((s.restriction hY).ancilla A).mapState ρ)) ∈
      (constraints s data V r hrR).informationConvexWithAncilla A (s.regionSites_mono hZ) :=
  ⟨_, c.standard_output_consistent_of_roundCovers_ancilla
    hrpos hrR hmicro hmicroMax hdata hY covers A ρ hρ, rfl⟩

/-- One physical channel works uniformly for every compatible input witness
and every finite spectator; it is the channel of the constructed circuit. -/
theorem exists_uniform_witness_channel_of_roundCovers
    (c : LayerCircuit F (s.regionSites Y) (s.regionSites V))
    (hrpos : 0 < r) (hrR : r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ Winput)
    (covers : ∀ t : ReferenceQuery s U V R r,
      RoundCausalCover c hrpos hrR (standardFiniteExtendible hdata) Winput
        (s.regionSites t.branch.patch)) :
    ∃ Φ : QChannel (s.RegionBasis Y) (s.RegionBasis V),
      Φ = c.channel hrR (standardFiniteExtendible hdata) ∧
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × s.RegionBasis Winput)),
        ρ ∈ (constraints s data Winput r hrR).witnessStatesWithAncilla A →
        (Φ.ancilla A).mapState (((s.restriction hY).ancilla A).mapState ρ) ∈
          (constraints s data V r hrR).witnessStatesWithAncilla A :=
  ⟨_, rfl, c.standard_output_consistent_of_roundCovers_ancilla
    hrpos hrR hmicro hmicroMax hdata hY covers⟩

end ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standard_output_consistent_of_roundCovers_ancilla,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standard_output_mem_informationConvexWithAncilla_of_roundCovers,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.exists_uniform_witness_channel_of_roundCovers] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
