import ExtendibilityPaper.Quantum.ImmersedBranchCausal
import ExtendibilityPaper.Quantum.ImmersedLocalWitness
import ExtendibilityPaper.Quantum.ImmersedBranchWitnessReference
import ExtendibilityPaper.Quantum.PatchCausalHost

/-!
# Local positive witnesses for actual immersed branch circuits

Only the active reference patches must match a local positive witness. The
causal readout is extracted from the original circuit, retaining its original
recovery channels. Agreement of the input causal base with this witness then
proves the target marginal, without requiring a positive witness on the
circuit's entire outer host.
-/

noncomputable section
namespace ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit

open FiniteSystem FiniteLocalAxioms ImmersedConstraints PatchCircuit

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R} {Λ : Set (Configuration H.Site)} {ι : Type*}
variable {F : ConfigurationFamily s data W r Λ ι} {Y Z Q V : Finset s.Occurrence}

theorem causalBase_subset_host (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQV : Q ⊆ V)
    (hactive : (c.toPlan hr hdata).AllCausal Q (fun i => F.patch i ⊆ V)) :
    c.causalBase hr hdata Q ⊆ V :=
  (c.toPlan hr hdata).causalBase_subset_host hQV hactive

/-- The same causal channel extracted from the original circuit reconstructs
any actual local density matching just its active references. -/
theorem causalChannel_on_localWitness (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQZ : Q ⊆ Z)
    (σ : QState (Basis s.localBasis V)) (hQV : Q ⊆ V)
    (hlocal : (c.toPlan hr hdata).MatchesCausal Q σ) :
    (c.causalChannel hr hdata hQZ).mapState
      (restrictState (H := s.localBasis)
        (c.causalBase_subset_host hr hdata hQV
          (LayerPlan.Sequence.MatchesCausal.supports _ hlocal)) σ) =
      restrictState (H := s.localBasis) hQV σ :=
  (c.toPlan hr hdata).causal_reconstruct hQZ σ hQV hlocal

/-- Causal-base agreement suffices for the entire target marginal of the
actual output state; consistency of a global input witness is not required. -/
theorem output_eq_localWitness (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQZ : Q ⊆ Z)
    (σ : QState (Basis s.localBasis V)) (hQV : Q ⊆ V)
    (hlocal : (c.toPlan hr hdata).MatchesCausal Q σ)
    (ρ : QState (Basis s.localBasis Y))
    (hbase : restrictState (H := s.localBasis) (c.causalBase_subset hr hdata hQZ) ρ =
      restrictState (H := s.localBasis)
        (c.causalBase_subset_host hr hdata hQV
          (LayerPlan.Sequence.MatchesCausal.supports _ hlocal)) σ) :
    restrictState (H := s.localBasis) hQZ ((c.channel hr hdata).mapState ρ) =
      restrictState (H := s.localBasis) hQV σ := by
  calc
    _ = (c.causalChannel hr hdata hQZ).mapState
        (restrictState (H := s.localBasis) (c.causalBase_subset hr hdata hQZ) ρ) :=
      c.causal_factorization_state hr hdata hQZ ρ
    _ = _ := by
      rw [hbase]
      exact c.causalChannel_on_localWitness hr hdata hQZ σ hQV hlocal

/-- The original parallel cone encloses every active full reference patch. -/
theorem allCausal_supports_subset_host_of_cone (c : LayerCircuit F Y Z)
    (hr : r ≤ R) (hdata : data.IsExtendible Λ)
    (hcone : c.geometric.cone Q ⊆ (V : Set s.Occurrence)) :
    (c.toPlan hr hdata).AllCausal Q (fun i => F.patch i ⊆ V) := by
  apply (c.toPlan hr hdata).allCausal_supports_subset_host
  simpa only [toPlan_geometric] using hcone

theorem target_subset_host_of_cone (c : LayerCircuit F Y Z)
    (hcone : c.geometric.cone Q ⊆ (V : Set s.Occurrence)) : Q ⊆ V :=
  fun _ hx => hcone (c.geometric.subset_cone Q hx)

theorem causalBase_subset_host_of_cone (c : LayerCircuit F Y Z)
    (hr : r ≤ R) (hdata : data.IsExtendible Λ)
    (hcone : c.geometric.cone Q ⊆ (V : Set s.Occurrence)) :
    c.causalBase hr hdata Q ⊆ V :=
  fun _ hx => hcone (c.causalBase_subset_cone hr hdata Q hx)

variable {center d : E} {q : ℝ}

/-- Full overlap consistency of the original data supplies the active
reference equations from an actual admitted branch density matrix. -/
theorem matchesCausal_branch (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (b : BallSection s center q)
    (hq : q ≤ R) (hb : Metric.ball center R ⊆ U)
    (hactive : (c.toPlan hr hdata).AllCausal Q
      (fun i => F.patch i ⊆ s.regionSites b.patch)) :
    (c.toPlan hr hdata).MatchesCausal Q (b.reference data hq hb) := by
  apply LayerPlan.Sequence.AllCausal.mono _ hactive
  intro i hi
  exact ⟨hi, F.reference_eq_restrict_branch hr i b hq hb hi⟩

theorem causalChannel_on_branch (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQZ : Q ⊆ Z) (b : BallSection s center q)
    (hq : q ≤ R) (hb : Metric.ball center R ⊆ U) (hQV : Q ⊆ s.regionSites b.patch)
    (hactive : (c.toPlan hr hdata).AllCausal Q
      (fun i => F.patch i ⊆ s.regionSites b.patch)) :
    (c.causalChannel hr hdata hQZ).mapState
      (restrictState (H := s.localBasis) (c.causalBase_subset_host hr hdata hQV hactive)
        (b.reference data hq hb)) =
      restrictState (H := s.localBasis) hQV (b.reference data hq hb) :=
  c.causalChannel_on_localWitness hr hdata hQZ (b.reference data hq hb) hQV
    (c.matchesCausal_branch hr hdata b hq hb hactive)

set_option maxHeartbeats 800000 in
/-- Agreement only on the actual input causal base implies the target
marginal of the original channel, using the admitted local branch witness. -/
theorem output_eq_branch (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQZ : Q ⊆ Z) (b : BallSection s center q)
    (hq : q ≤ R) (hb : Metric.ball center R ⊆ U) (hQV : Q ⊆ s.regionSites b.patch)
    (hactive : (c.toPlan hr hdata).AllCausal Q
      (fun i => F.patch i ⊆ s.regionSites b.patch))
    (ρ : QState (Basis s.localBasis Y))
    (hbase : restrictState (H := s.localBasis) (c.causalBase_subset hr hdata hQZ) ρ =
      restrictState (H := s.localBasis) (c.causalBase_subset_host hr hdata hQV hactive)
        (b.reference data hq hb)) :
    restrictState (H := s.localBasis) hQZ ((c.channel hr hdata).mapState ρ) =
      restrictState (H := s.localBasis) hQV (b.reference data hq hb) :=
  c.output_eq_localWitness hr hdata hQZ (b.reference data hq hb) hQV
    (c.matchesCausal_branch hr hdata b hq hb hactive) ρ hbase

set_option maxHeartbeats 800000 in
/-- Enclosing the whole parallel cone supplies every active patch needed
for simulation, with the already selected circuit recoveries. -/
theorem output_eq_branch_of_cone (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQZ : Q ⊆ Z) (b : BallSection s center q)
    (hq : q ≤ R) (hb : Metric.ball center R ⊆ U)
    (hcone : c.geometric.cone Q ⊆ (s.regionSites b.patch : Set s.Occurrence))
    (ρ : QState (Basis s.localBasis Y))
    (hbase : restrictState (H := s.localBasis) (c.causalBase_subset hr hdata hQZ) ρ =
      restrictState (H := s.localBasis) (c.causalBase_subset_host_of_cone hr hdata hcone)
        (b.reference data hq hb)) :
    restrictState (H := s.localBasis) hQZ ((c.channel hr hdata).mapState ρ) =
      restrictState (H := s.localBasis) (c.target_subset_host_of_cone hcone)
        (b.reference data hq hb) :=
  c.output_eq_branch hr hdata hQZ b hq hb (c.target_subset_host_of_cone hcone)
    (c.allCausal_supports_subset_host_of_cone hr hdata hcone) ρ hbase

set_option maxHeartbeats 800000 in
/-- The actual channel output passes one target ball test. Both the large
local witness and the target reference come from the original admitted data;
finite occurrence containment suffices, without whole-branch containment. -/
theorem output_reference_of_cone (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (target : BallSection s d r)
    (ht : Metric.ball d R ⊆ U) (hTZ : s.regionSites target.patch ⊆ Z)
    (b : BallSection s center q) (hq : q ≤ R) (hb : Metric.ball center R ⊆ U)
    (hcone : c.geometric.cone (s.regionSites target.patch) ⊆
      (s.regionSites b.patch : Set s.Occurrence))
    (ρ : QState (Basis s.localBasis Y))
    (hbase : restrictState (H := s.localBasis) (c.causalBase_subset hr hdata hTZ) ρ =
      restrictState (H := s.localBasis) (c.causalBase_subset_host_of_cone hr hdata hcone)
        (b.reference data hq hb)) :
    restrictState (H := s.localBasis) hTZ ((c.channel hr hdata).mapState ρ) =
      target.reference data hr ht :=
  (c.output_eq_branch_of_cone hr hdata hTZ b hq hb hcone ρ hbase).trans
    (b.reference_restrict_of_sites_subset target data hq hr hb ht
      (c.target_subset_host_of_cone hcone))

set_option maxHeartbeats 800000 in
/-- One admitted enclosing branch for each target query proves all output
ball constraints. The input is any positive density satisfying the displayed
local causal-base equations; no global consistent input witness is assumed. -/
theorem output_consistent_of_cones {V : Set P}
    (c : LayerCircuit F Y (s.regionSites V)) (hr : r ≤ R) (hdata : data.IsExtendible Λ)
    (ρ : QState (Basis s.localBasis Y))
    (center : ReferenceQuery s U V R r → E) (radius : ReferenceQuery s U V R r → ℝ)
    (branch : ∀ t, BallSection s (center t) (radius t))
    (hlarge : ∀ t, radius t ≤ R) (admitted : ∀ t, Metric.ball (center t) R ⊆ U)
    (hcone : ∀ t, c.geometric.cone (s.regionSites t.branch.patch) ⊆
      (s.regionSites (branch t).patch : Set s.Occurrence))
    (hbase : ∀ t, restrictState (H := s.localBasis)
        (c.causalBase_subset hr hdata (s.regionSites_mono t.patch_subset)) ρ =
      restrictState (H := s.localBasis) (c.causalBase_subset_host_of_cone hr hdata (hcone t))
        ((branch t).reference data (hlarge t) (admitted t))) :
    IsConsistentOn s data V r hr ((c.channel hr hdata).mapState ρ) := by
  intro t
  exact c.output_reference_of_cone hr hdata t.branch t.data_admitted
    (s.regionSites_mono t.patch_subset) (branch t) (hlarge t) (admitted t) (hcone t) ρ (hbase t)

set_option maxHeartbeats 800000 in
/-- The constructed output itself is a positive outer witness for the full
target constraint family whenever the local causal-base hypotheses hold. -/
theorem exists_consistent_output_of_cones {V : Set P}
    (c : LayerCircuit F Y (s.regionSites V)) (hr : r ≤ R) (hdata : data.IsExtendible Λ)
    (ρ : QState (Basis s.localBasis Y))
    (center : ReferenceQuery s U V R r → E) (radius : ReferenceQuery s U V R r → ℝ)
    (branch : ∀ t, BallSection s (center t) (radius t))
    (hlarge : ∀ t, radius t ≤ R) (admitted : ∀ t, Metric.ball (center t) R ⊆ U)
    (hcone : ∀ t, c.geometric.cone (s.regionSites t.branch.patch) ⊆
      (s.regionSites (branch t).patch : Set s.Occurrence))
    (hbase : ∀ t, restrictState (H := s.localBasis)
        (c.causalBase_subset hr hdata (s.regionSites_mono t.patch_subset)) ρ =
      restrictState (H := s.localBasis) (c.causalBase_subset_host_of_cone hr hdata (hcone t))
        ((branch t).reference data (hlarge t) (admitted t))) :
    ∃ σ : s.RegionState V, IsConsistentOn s data V r hr σ :=
  ⟨(c.channel hr hdata).mapState ρ,
    c.output_consistent_of_cones hr hdata ρ center radius branch hlarge admitted hcone hbase⟩

end ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalChannel_on_localWitness,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_eq_localWitness,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.matchesCausal_branch,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalChannel_on_branch,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_eq_branch_of_cone,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_reference_of_cone,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.output_consistent_of_cones,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.exists_consistent_output_of_cones] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
