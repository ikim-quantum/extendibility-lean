import ExtendibilityPaper.Quantum.ImmersedRoundCausalWitness
import ExtendibilityPaper.Quantum.ImmersedBranchUntouched
import ExtendibilityPaper.Quantum.ImmersedWitnessAncilla

/-!
# Round comparison or an unchanged original reference test

A target test either has a geometric round causal cover, or its whole
source branch lies in the input witness host and avoids every original
geometric gate support. The latter test is inherited literally from the
input density. Both cases concern the same actual circuit channel.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit
open Geometry Geometry.MicroRecipe ImmersedConstraints FiniteSystem

universe u v
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {P : Type v} [TopologicalSpace P] [CompactSpace P]
variable {s : ImmersedConstraints.Source H P} {U : Set (Ambient d)} {R r : ℝ}
variable {data : BallDataOn H U R} {W : Set P}
variable {Λ : Set (FiniteLocalAxioms.Configuration H.Site)} {ι : Type*}
variable {F : ConfigurationFamily s data W r Λ ι} {Y Z Q : Finset s.Occurrence}

omit [NeZero d] in
/-- An untouched output occurrence was necessarily present in the input;
no separate input-containment premise is needed. -/
theorem untouched_source_subset (c : LayerCircuit F Y Z) (hrR : r ≤ R)
    (hfinite : data.IsExtendible Λ) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set s.Occurrence) (L.gate i).support) :
    Q ⊆ Y :=
  (c.toPlan hrR hfinite).untouched_source_subset hQZ
    (by simpa only [c.toPlan_geometric] using hdis)

omit [NeZero d] in
/-- A complete original query untouched by the actual circuit retains its
reference exactly, on the supplied locally consistent input host. -/
theorem output_reference_of_untouched {V Winput : Set P}
    (c : LayerCircuit F Y (s.regionSites V)) (hrR : r ≤ R)
    (hfinite : data.IsExtendible Λ) (hY : Y ⊆ s.regionSites Winput)
    (t : ReferenceQuery s U V R r) (ht : t.branch.patch ⊆ Winput)
    (hdis : ∀ L ∈ c.geometric, ∀ i,
      Disjoint (s.regionSites t.branch.patch : Set s.Occurrence) (L.gate i).support)
    (σ : s.RegionState Winput) (hσ : IsConsistentOn s data Winput r hrR σ) :
    restrictState (H := s.localBasis) (s.regionSites_mono t.patch_subset)
        ((c.channel hrR hfinite).mapState (restrictState (H := s.localBasis) hY σ)) =
      t.branch.reference data hrR t.data_admitted := by
  let q : ReferenceQuery s U Winput R r := ⟨t.center,t.branch,ht,t.data_admitted⟩
  have hq : restrictState (H := s.localBasis) (s.regionSites_mono ht) σ =
      t.branch.reference data hrR t.data_admitted := hσ q
  have hQY := c.untouched_source_subset hrR hfinite (s.regionSites_mono t.patch_subset) hdis
  apply QState.ext
  calc
    _ = (restriction (H := s.localBasis) hQY).toLinearMap
        ((restriction (H := s.localBasis) hY).toLinearMap σ.val) :=
      c.readout_untouched hrR hfinite hQY (s.regionSites_mono t.patch_subset) hdis
        ((restriction (H := s.localBasis) hY).toLinearMap σ.val)
    _ = (restriction (H := s.localBasis) (s.regionSites_mono ht)).toLinearMap σ.val :=
      restriction_comp (H := s.localBasis) (s := s.regionSites Winput) (t := Y)
        (u := s.regionSites t.branch.patch) hY hQY σ.val
    _ = _ := congrArg QState.val hq

/-- Pure geometry for one output test: an embedded round comparison, or a
complete input-host query disjoint from every actual gate support. -/
def RoundCausalOrUntouched {V : Set P} (c : LayerCircuit F Y (s.regionSites V))
    (hrpos : 0 < r) (hrR : r ≤ R) (hfinite : data.IsExtendible Λ)
    (Winput : Set P) (t : ReferenceQuery s U V R r) : Prop :=
  Nonempty (RoundCausalCover c hrpos hrR hfinite Winput (s.regionSites t.branch.patch)) ∨
    (t.branch.patch ⊆ Winput ∧ ∀ L ∈ c.geometric, ∀ i,
      Disjoint (s.regionSites t.branch.patch : Set s.Occurrence) (L.gate i).support)

/-- Each alternative proves its own target reference equation for the
unchanged circuit output. No quantum equality appears in the hypotheses. -/
theorem output_consistent_of_roundCausalOrUntouched {V Winput : Set P}
    (c : LayerCircuit F Y (s.regionSites V)) (hrpos : 0 < r) (hrR : r ≤ R)
    (hfinite : data.IsExtendible Λ) {micro : ℝ} (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ s.regionSites Winput)
    (cases : ∀ t : ReferenceQuery s U V R r, RoundCausalOrUntouched c hrpos hrR hfinite Winput t)
    (σ : s.RegionState Winput) (hσ : IsConsistentOn s data Winput r hrR σ) :
    IsConsistentOn s data V r hrR
      ((c.channel hrR hfinite).mapState (restrictState (H := s.localBasis) hY σ)) := by
  intro t
  rcases cases t with hcover | ⟨ht,hdis⟩
  · obtain ⟨cover⟩ := hcover
    exact c.output_reference_of_cone hrR hfinite t.branch t.data_admitted
      (s.regionSites_mono t.patch_subset) cover.branch cover.branchRadius_le cover.branch_admitted
      cover.cone_subset (restrictState (H := s.localBasis) hY σ)
      (c.round_causalBase_eq hrpos hrR hfinite hmicro hmicroMax hdata hY
        (s.regionSites_mono t.patch_subset) cover σ hσ)
  · exact c.output_reference_of_untouched hrR hfinite hY t ht hdis σ hσ

section StandardFamily
variable {micro : ℝ}
variable {F : ConfigurationFamily s data W r
  (Admission.admittedConfigurations H U R (standardScheduledConfigurations d micro r)) ι}
variable {Y V Winput : Set P}

theorem standard_output_consistent_of_roundCausalOrUntouched
    (c : LayerCircuit F (s.regionSites Y) (s.regionSites V))
    (hrpos : 0 < r) (hrR : r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ Winput)
    (cases : ∀ t : ReferenceQuery s U V R r,
      RoundCausalOrUntouched c hrpos hrR (standardFiniteExtendible hdata) Winput t)
    (σ : s.RegionState Winput) (hσ : IsConsistentOn s data Winput r hrR σ) :
    IsConsistentOn s data V r hrR
      ((c.channel hrR (standardFiniteExtendible hdata)).mapState ((s.restriction hY).mapState σ)) :=
  c.output_consistent_of_roundCausalOrUntouched hrpos hrR (standardFiniteExtendible hdata)
    hmicro hmicroMax hdata (s.regionSites_mono hY) cases σ hσ

/-- This is the existing physical witness channel, with the new weaker
geometric hypothesis replacing uniform round-cover availability. -/
theorem standardWitnessChannel_preserves_consistency_of_dichotomy
    (c : LayerCircuit F (s.regionSites Y) (s.regionSites V))
    (hrpos : 0 < r) (hrR : r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ Winput)
    (cases : ∀ t : ReferenceQuery s U V R r,
      RoundCausalOrUntouched c hrpos hrR (standardFiniteExtendible hdata) Winput t)
    (σ : s.RegionState Winput) (hσ : IsConsistentOn s data Winput r hrR σ) :
    IsConsistentOn s data V r hrR ((c.standardWitnessChannel hrR hdata hY).mapState σ) :=
  c.standard_output_consistent_of_roundCausalOrUntouched hrpos hrR hmicro hmicroMax hdata hY cases σ hσ

theorem standard_output_consistent_of_roundCausalOrUntouched_ancilla
    (c : LayerCircuit F (s.regionSites Y) (s.regionSites V))
    (hrpos : 0 < r) (hrR : r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ Winput)
    (cases : ∀ t : ReferenceQuery s U V R r,
      RoundCausalOrUntouched c hrpos hrR (standardFiniteExtendible hdata) Winput t)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × s.RegionBasis Winput))
    (hρ : ρ ∈ (constraints s data Winput r hrR).witnessStatesWithAncilla A) :
    ((c.channel hrR (standardFiniteExtendible hdata)).ancilla A).mapState
        (((s.restriction hY).ancilla A).mapState ρ) ∈
      (constraints s data V r hrR).witnessStatesWithAncilla A :=
  witness_output_consistent_ancilla s data hrR hY (c.channel hrR (standardFiniteExtendible hdata))
    (c.standard_output_consistent_of_roundCausalOrUntouched hrpos hrR hmicro hmicroMax hdata hY cases) A ρ hρ

theorem standard_output_mem_informationConvexWithAncilla_of_dichotomy {Z : Set P}
    (c : LayerCircuit F (s.regionSites Y) (s.regionSites V))
    (hrpos : 0 < r) (hrR : r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ Winput) (hZ : Z ⊆ V)
    (cases : ∀ t : ReferenceQuery s U V R r,
      RoundCausalOrUntouched c hrpos hrR (standardFiniteExtendible hdata) Winput t)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × s.RegionBasis Winput))
    (hρ : ρ ∈ (constraints s data Winput r hrR).witnessStatesWithAncilla A) :
    ((s.restriction hZ).ancilla A).mapState
        (((c.channel hrR (standardFiniteExtendible hdata)).ancilla A).mapState
          (((s.restriction hY).ancilla A).mapState ρ)) ∈
      (constraints s data V r hrR).informationConvexWithAncilla A (s.regionSites_mono hZ) :=
  ⟨_,c.standard_output_consistent_of_roundCausalOrUntouched_ancilla
    hrpos hrR hmicro hmicroMax hdata hY cases A ρ hρ,rfl⟩

theorem exists_uniform_witness_channel_of_dichotomy
    (c : LayerCircuit F (s.regionSites Y) (s.regionSites V))
    (hrpos : 0 < r) (hrR : r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ Winput)
    (cases : ∀ t : ReferenceQuery s U V R r,
      RoundCausalOrUntouched c hrpos hrR (standardFiniteExtendible hdata) Winput t) :
    ∃ Φ : QChannel (s.RegionBasis Y) (s.RegionBasis V),
      Φ = c.channel hrR (standardFiniteExtendible hdata) ∧
      ∀ (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × s.RegionBasis Winput)),
        ρ ∈ (constraints s data Winput r hrR).witnessStatesWithAncilla A →
        (Φ.ancilla A).mapState (((s.restriction hY).ancilla A).mapState ρ) ∈
          (constraints s data V r hrR).witnessStatesWithAncilla A :=
  ⟨_,rfl,c.standard_output_consistent_of_roundCausalOrUntouched_ancilla
    hrpos hrR hmicro hmicroMax hdata hY cases⟩

end StandardFamily
end ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.untouched_source_subset,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_reference_of_untouched,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_consistent_of_roundCausalOrUntouched,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standardWitnessChannel_preserves_consistency_of_dichotomy,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standard_output_consistent_of_roundCausalOrUntouched_ancilla,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standard_output_mem_informationConvexWithAncilla_of_dichotomy,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.exists_uniform_witness_channel_of_dichotomy] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
