import ExtendibilityPaper.Quantum.ImmersedBranchWitness
import ExtendibilityPaper.Quantum.RoundBallConsistency

/-!
# Positive circuit witnesses from embedded round-ball comparisons

For each output ball test, one admitted branch encloses the complete finite
causal cone. A genuinely embedded completed round ball places the input
causal base inside its visible region and its whole outer witness inside
both the input host and that branch. Actual round-ball uniqueness then
derives the causal-base agreement needed by the original circuit. The
result is a positive output satisfying every original ball constraint.

The comparison package contains only geometry and admission conditions;
it contains no state equality or desired quantum conclusion.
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

/-- Actual branch and round-ball geometry enclosing one target's causal
cone and input base. All source images retain the selected source sheet. -/
structure RoundCausalCover (c : LayerCircuit F Y Z) (hrpos : 0 < r) (hrR : r ≤ R)
    (hfinite : data.IsExtendible Λ) (Winput : Set P) (Q : Finset s.Occurrence) where
  branchCenter : Ambient d
  branchRadius : ℝ
  branch : BallSection s branchCenter branchRadius
  branchRadius_le : branchRadius ≤ R
  branch_admitted : ball branchCenter R ⊆ U
  cone_subset : c.geometric.cone Q ⊆ (s.regionSites branch.patch : Set s.Occurrence)
  roundCenter : Ambient d
  visibleRadius : ℝ
  radius_ge : r ≤ visibleRadius
  embedding : SourceEmbedding
    (RoundBallStateFamily.source H roundCenter visibleRadius r hrpos radius_ge) s
  isEmbedding : Topology.IsEmbedding embedding.map
  witness_subset_input : embedding.map '' RoundBallStateFamily.witness r ⊆ Winput
  witness_subset_branch : embedding.map '' RoundBallStateFamily.witness r ⊆ branch.patch
  base_subset_visible : c.causalBase hrR hfinite Q ⊆
    s.regionSites (embedding.map '' RoundBallStateFamily.visible r)
  buffered : ∀ x ∈ ball roundCenter (visibleRadius+2*r), ball x R ⊆ U

set_option maxHeartbeats 800000 in
/-- The input marginal on the actual circuit causal base equals the
admitted branch marginal. This equality is derived from two actual locally
consistent witnesses and the proved round-ball uniqueness theorem. -/
theorem round_causalBase_eq (c : LayerCircuit F Y Z) (hrpos : 0 < r) (hrR : r ≤ R)
    (hfinite : data.IsExtendible Λ) {micro : ℝ} (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    {Winput : Set P} (hY : Y ⊆ s.regionSites Winput) (hQZ : Q ⊆ Z)
    (cover : RoundCausalCover c hrpos hrR hfinite Winput Q)
    (σ : s.RegionState Winput) (hσ : IsConsistentOn s data Winput r hrR σ) :
    restrictState (H := s.localBasis) (c.causalBase_subset hrR hfinite hQZ)
        (restrictState (H := s.localBasis) hY σ) =
      restrictState (H := s.localBasis)
        (c.causalBase_subset_host_of_cone hrR hfinite cover.cone_subset)
        (cover.branch.reference data cover.branchRadius_le cover.branch_admitted) := by
  have heq := RoundBallConsistency.finite_host_visible_eq_on
    cover.embedding cover.isEmbedding data hrR hmicro hmicroMax cover.buffered hdata
    cover.witness_subset_input cover.witness_subset_branch σ hσ
    (cover.branch.reference data cover.branchRadius_le cover.branch_admitted)
    (cover.branch.reference_isConsistentOn data cover.branchRadius_le
      cover.branch_admitted r hrR)
    (c.causalBase hrR hfinite Q) cover.base_subset_visible
  calc
    _ = restrictState (H := s.localBasis)
        ((c.causalBase_subset hrR hfinite hQZ).trans hY) σ := by
      apply QState.ext
      exact restriction_comp (H := s.localBasis)
        (s := s.regionSites Winput) (t := Y) (u := c.causalBase hrR hfinite Q)
        hY (c.causalBase_subset hrR hfinite hQZ) σ.val
    _ = _ := heq

/-- Every output ball test is satisfied by the original circuit channel.
The input need only extend to the supplied locally consistent input host;
the circuit's own ambient host may be different. -/
theorem output_consistent_of_roundCovers {Winput V : Set P}
    (c : LayerCircuit F Y (s.regionSites V)) (hrpos : 0 < r) (hrR : r ≤ R)
    (hfinite : data.IsExtendible Λ) {micro : ℝ} (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ s.regionSites Winput)
    (covers : ∀ t : ReferenceQuery s U V R r,
      RoundCausalCover c hrpos hrR hfinite Winput (s.regionSites t.branch.patch))
    (σ : s.RegionState Winput) (hσ : IsConsistentOn s data Winput r hrR σ) :
    IsConsistentOn s data V r hrR
      ((c.channel hrR hfinite).mapState (restrictState (H := s.localBasis) hY σ)) := by
  apply c.output_consistent_of_cones hrR hfinite
    (restrictState (H := s.localBasis) hY σ)
    (fun t => (covers t).branchCenter) (fun t => (covers t).branchRadius)
    (fun t => (covers t).branch) (fun t => (covers t).branchRadius_le)
    (fun t => (covers t).branch_admitted) (fun t => (covers t).cone_subset)
  intro t
  exact c.round_causalBase_eq hrpos hrR hfinite hmicro hmicroMax hdata hY
    (s.regionSites_mono t.patch_subset) (covers t) σ hσ

section StandardFamily

variable {micro : ℝ}
variable {F : ConfigurationFamily s data W r
  (Admission.admittedConfigurations H U R (standardScheduledConfigurations d micro r)) ι}

omit [NeZero d] in
/-- The geometric T3 premise supplies exactly the finite-family recovery
premise used by the circuit, retaining geometric admission of each recipe. -/
theorem standardFiniteExtendible
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    data.IsExtendible
      (Admission.admittedConfigurations H U R (standardScheduledConfigurations d micro r)) :=
  (Admission.isReferenceExtendible_iff_isExtendible_admitted data _).mp hdata

/-- For the fixed standard family, a single T3 premise supplies both
the actual recovery circuit and the round comparisons proving its output
consistent. No input causal-base equation is assumed. -/
theorem standard_output_consistent_of_roundCovers {Y V Winput : Set P}
    (c : LayerCircuit F (s.regionSites Y) (s.regionSites V))
    (hrpos : 0 < r) (hrR : r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ Winput)
    (covers : ∀ t : ReferenceQuery s U V R r,
      RoundCausalCover c hrpos hrR (standardFiniteExtendible hdata) Winput
        (s.regionSites t.branch.patch))
    (σ : s.RegionState Winput) (hσ : IsConsistentOn s data Winput r hrR σ) :
    IsConsistentOn s data V r hrR
      ((c.channel hrR (standardFiniteExtendible hdata)).mapState
        ((s.restriction hY).mapState σ)) :=
  c.output_consistent_of_roundCovers hrpos hrR (standardFiniteExtendible hdata)
    hmicro hmicroMax hdata (s.regionSites_mono hY) covers σ hσ

/-- One physical channel from the actual input witness host to the target
host: first restrict to the circuit input, then apply its original channel. -/
def standardWitnessChannel {Y V Winput : Set P}
    (c : LayerCircuit F (s.regionSites Y) (s.regionSites V)) (hrR : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ Winput) : QChannel (s.RegionBasis Winput) (s.RegionBasis V) :=
  (c.channel hrR (standardFiniteExtendible hdata)).comp (s.restriction hY)

/-- The same physical channel preserves the entire family of locally
consistent positive witnesses. Its definition does not depend on a witness. -/
theorem standardWitnessChannel_preserves_consistency {Y V Winput : Set P}
    (c : LayerCircuit F (s.regionSites Y) (s.regionSites V))
    (hrpos : 0 < r) (hrR : r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ Winput)
    (covers : ∀ t : ReferenceQuery s U V R r,
      RoundCausalCover c hrpos hrR (standardFiniteExtendible hdata) Winput
        (s.regionSites t.branch.patch))
    (σ : s.RegionState Winput) (hσ : IsConsistentOn s data Winput r hrR σ) :
    IsConsistentOn s data V r hrR ((c.standardWitnessChannel hrR hdata hY).mapState σ) := by
  rw [standardWitnessChannel, QChannel.mapState_comp]
  exact c.standard_output_consistent_of_roundCovers hrpos hrR hmicro hmicroMax
    hdata hY covers σ hσ

/-- The channel's output is itself an explicit positive outer witness. -/
theorem exists_consistent_output_of_roundCovers {Y V Winput : Set P}
    (c : LayerCircuit F (s.regionSites Y) (s.regionSites V))
    (hrpos : 0 < r) (hrR : r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hY : Y ⊆ Winput)
    (covers : ∀ t : ReferenceQuery s U V R r,
      RoundCausalCover c hrpos hrR (standardFiniteExtendible hdata) Winput
        (s.regionSites t.branch.patch))
    (σ : s.RegionState Winput) (hσ : IsConsistentOn s data Winput r hrR σ) :
    ∃ τ : s.RegionState V, IsConsistentOn s data V r hrR τ :=
  ⟨_, c.standard_output_consistent_of_roundCovers hrpos hrR hmicro hmicroMax
    hdata hY covers σ hσ⟩

end StandardFamily

end ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.RoundCausalCover,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.round_causalBase_eq,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_consistent_of_roundCovers,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standardFiniteExtendible,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standard_output_consistent_of_roundCovers,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standardWitnessChannel,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.standardWitnessChannel_preserves_consistency,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.exists_consistent_output_of_roundCovers] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
