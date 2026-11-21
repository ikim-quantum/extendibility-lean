import ExtendibilityPaper.Quantum.BallConstraints
import ExtendibilityPaper.Quantum.PatchCircuit
import Lean.Util.CollectAxioms

/-!
# Finite positive witnesses from local causal simulations

The comparison states below are supplied density matrices on individual
admitted data balls. There is no assumed global state or common witness on
the whole circuit host. Arbitrary-input causal factorization and equality on
the finite causal base imply output consistency; that conclusion is not an
input assumption. Producing the factorization and the geometric envelopes
which force causal-base equality remains a separate construction obligation.
-/
noncomputable section
namespace ExtendibilityPaper
open FiniteSystem FiniteLocalAxioms
universe u v w

namespace LocalConstraints
variable {Ω : Type*} [DecidableEq Ω]
  {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
  {W V B : Finset Ω} {ι : Type*}

/-- A subsingleton visible envelope determines each smaller causal-base
marginal of two actual local witnesses. This does not assert their existence. -/
theorem base_eq_of_subsingleton (D : LocalConstraints H W ι) (hV : V ⊆ W)
    (hB : B ⊆ V) (hunique : (D.informationConvex hV).Subsingleton)
    (ρ σ : QState (Basis H W)) (hρ : D.IsConsistent ρ) (hσ : D.IsConsistent σ) :
    restrictState (hB.trans hV) ρ = restrictState (hB.trans hV) σ := by
  have hv := hunique ⟨ρ, hρ, rfl⟩ ⟨σ, hσ, rfl⟩
  have hb := congrArg (restrictState hB) hv
  change restrictState hB (restrictState hV ρ) = restrictState hB (restrictState hV σ) at hb
  simpa only [restrictState_trans] using hb

/-- The local envelope's uniqueness is supplied by an actual recovery circuit
from one reference seed, rather than by an assumed global uniqueness theorem. -/
theorem base_eq_of_reconstruction (D : LocalConstraints H W ι) (seed : ι)
    (c : PatchCircuit.Circuit D (D.patch seed) V) (hB : B ⊆ V)
    (ρ σ : QState (Basis H W)) (hρ : D.IsConsistent ρ) (hσ : D.IsConsistent σ) :
    restrictState (hB.trans c.target_subset) ρ =
      restrictState (hB.trans c.target_subset) σ :=
  D.base_eq_of_subsingleton c.target_subset hB
    (c.reference_output_subsingleton seed) ρ σ hρ hσ

end LocalConstraints

namespace BallDataOn
variable {E : Type u} [MetricSpace E] [ProperSpace E]
  {H : AmbientSpinSystem.{u,v} E} {U : Set E} {R r : ℝ}
  (data : BallDataOn H U R)

/-- A reference restricted from its own admitted data ball agrees with the
marginal of any other admitted data ball containing its full finite support. -/
theorem referenceConstraints_eq_finiteMarginal {W : Finset H.Site} {ι : Type*}
    (F : data.ReferenceBallFamily W r ι) (hr : r ≤ R) (i : ι)
    (c : E) (hc : Metric.ball c R ⊆ U)
    (hp : (data.referenceConstraints F hr).patch i ⊆
      H.regionSites (Metric.ball c R) Metric.isBounded_ball) :
    (data.referenceConstraints F hr).reference i =
      data.finiteMarginal ((data.referenceConstraints F hr).patch i) c hc hp := by
  exact data.finiteMarginal_independent _ (F.center i) c (F.data_admitted i) hc
    (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball
      (Metric.ball_subset_ball hr)) hp

/-- Every supplied reference enclosed by one admitted data ball is satisfied by
that ball's actual state. Only full-overlap compatibility is used. -/
theorem referenceConstraints_data_consistent {W : Finset H.Site} {ι : Type*}
    (F : data.ReferenceBallFamily W r ι) (hr : r ≤ R)
    (c : E) (hc : Metric.ball c R ⊆ U)
    (hp : ∀ i, (data.referenceConstraints F hr).patch i ⊆
      H.regionSites (Metric.ball c R) Metric.isBounded_ball) :
    ((data.referenceConstraints F hr).onHost
      (H.regionSites (Metric.ball c R) Metric.isBounded_ball) hp).IsConsistent (data.state c hc) := by
  intro i
  exact (data.referenceConstraints_eq_finiteMarginal F hr i c hc (hp i)).symm

/-- The analogous local witness for a family of microscopic recovery tests. -/
theorem configurationConstraints_data_consistent {W : Finset H.Site}
    {Λ : Set (Configuration H.Site)} {ι : Type*}
    (F : data.ConfigurationFamily W Λ ι) (c : E) (hc : Metric.ball c R ⊆ U)
    (hp : ∀ i, (data.configurationConstraints F).patch i ⊆
      H.regionSites (Metric.ball c R) Metric.isBounded_ball) :
    ((data.configurationConstraints F).onHost
      (H.regionSites (Metric.ball c R) Metric.isBounded_ball) hp).IsConsistent (data.state c hc) := by
  intro i
  exact data.finiteMarginal_independent _ c (F.center i) hc (F.data_admitted i)
    (hp i) (F.enclosed i)

/-- A circuit localized inside one admitted data ball reconstructs the true
output marginal of that ball. Its local recovery certificates are the only
quantum recovery assumptions; no witness on the original large host is needed. -/
theorem localCircuit_on_data {Λ : Set (Configuration H.Site)} {ι : Type*}
    (c : E) (hc : Metric.ball c R ⊆ U)
    (F : data.ConfigurationFamily
      (H.regionSites (Metric.ball c R) Metric.isBounded_ball) Λ ι)
    {Y Z : Finset H.Site} (C : PatchCircuit.Circuit (data.configurationConstraints F) Y Z) :
    C.channel.mapState (data.finiteMarginal Y c hc C.source_subset) =
      data.finiteMarginal Z c hc C.target_subset := by
  apply C.realizes (data.state c hc)
  exact data.configurationConstraints_data_consistent F c hc (F.available)

/-- Sufficient finite hypotheses for a positive output to satisfy every target
reference. Causal factorization is an identity for arbitrary input states;
base agreement is only needed for the supplied input. Each comparison circuit
is supported in its own original admitted data ball. -/
theorem output_consistent_of_causal_simulations
    {Y Z : Finset H.Site} {κ : Type*} {Λ : Set (Configuration H.Site)}
    (target : data.ReferenceBallFamily Z r κ) (hr : r ≤ R)
    (ρ : QState (Basis H.siteBasis Y))
    (Φ : QChannel (Basis H.siteBasis Y) (Basis H.siteBasis Z))
    (base : κ → Finset H.Site) (hbase : ∀ i, base i ⊆ Y)
    (center : κ → E) (admitted : ∀ i, Metric.ball (center i) R ⊆ U)
    (Query : κ → Type w)
    (gate : ∀ i, data.ConfigurationFamily
      (H.regionSites (Metric.ball (center i) R) Metric.isBounded_ball) Λ (Query i))
    (simulation : ∀ i, PatchCircuit.Circuit (data.configurationConstraints (gate i))
      (base i) ((data.referenceConstraints target hr).patch i))
    (hcausal : ∀ i (τ : QState (Basis H.siteBasis Y)),
      restrictState (H := H.siteBasis) (target.sites_available i) (Φ.mapState τ) =
        (simulation i).channel.mapState (restrictState (H := H.siteBasis) (hbase i) τ))
    (hbase_match : ∀ i, restrictState (H := H.siteBasis) (hbase i) ρ =
      data.finiteMarginal (base i) (center i) (admitted i) (simulation i).source_subset) :
    (data.referenceConstraints target hr).IsConsistent (Φ.mapState ρ) := by
  intro i
  change restrictState (H := H.siteBasis) (target.sites_available i) (Φ.mapState ρ) = _
  exact (hcausal i ρ).trans
    ((congrArg (simulation i).channel.mapState (hbase_match i)).trans
      ((data.localCircuit_on_data (center i) (admitted i) (gate i) (simulation i)).trans
        (data.referenceConstraints_eq_finiteMarginal target hr i
          (center i) (admitted i) (simulation i).target_subset).symm))

end BallDataOn
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.LocalConstraints.base_eq_of_subsingleton,
      ``ExtendibilityPaper.LocalConstraints.base_eq_of_reconstruction,
      ``ExtendibilityPaper.BallDataOn.referenceConstraints_data_consistent,
      ``ExtendibilityPaper.BallDataOn.configurationConstraints_data_consistent,
      ``ExtendibilityPaper.BallDataOn.localCircuit_on_data,
      ``ExtendibilityPaper.BallDataOn.output_consistent_of_causal_simulations] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
