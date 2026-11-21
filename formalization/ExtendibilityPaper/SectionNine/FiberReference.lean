import ExtendibilityPaper.Quantum.ExtensionReference
import ExtendibilityPaper.Quantum.BallLayer
import ExtendibilityPaper.Quantum.ImmersedBranchReference
import ExtendibilityPaper.Quantum.PatchCausalCircuit
import ExtendibilityPaper.Quantum.BallConstraints
import ExtendibilityPaper.Quantum.GlobalState

/-! Reference extension for circuits on the ambient physical lattice, including
sequences that alternate recovery circuits with ordinary partial traces. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace ExtendibilityPaper.SectionNine
open FiniteSystem FiniteLocalAxioms

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U : Set E} {R : ℝ}
variable (σ : GlobalState H.siteBasis) {W Y Z : Finset H.Site}
variable {Λ : Set (Configuration H.Site)} {ι : Type w}

/-- An admitted gate reads precisely the corresponding marginal of the
global reference, even when its containing data ball differs from the host. -/
theorem global_configuration_consistent
    (F : (BallDataOn.ofGlobalState (U := U) (R := R) σ).ConfigurationFamily W Λ ι) :
    ((BallDataOn.ofGlobalState σ).configurationConstraints F).IsConsistent (σ.state W) := by
  intro i
  exact (σ.consistent (F.available i)).trans (σ.consistent (F.enclosed i)).symm

/-- Lemma 9.6 with physical initial and final marginals. -/
theorem global_extension_reference
    (F : (BallDataOn.ofGlobalState (U := U) (R := R) σ).ConfigurationFamily W Λ ι)
    (c : PatchCircuit.Circuit ((BallDataOn.ofGlobalState σ).configurationConstraints F) Y Z) :
    c.channel.mapState (σ.state Y) = σ.state Z := by
  simpa only [σ.consistent] using
    PatchCircuit.extension_reference c (σ.state W) (global_configuration_consistent σ F)

/-- A parallel geometric circuit, with all gate channels chosen from the
microscopic reference extendibility test, sends the global input marginal
to the global output marginal. -/
theorem physical_layer_reference
    (F : (BallDataOn.ofGlobalState (U := U) (R := R) σ).ConfigurationFamily W Λ ι)
    (hdata : (BallDataOn.ofGlobalState (U := U) (R := R) σ).IsExtendible Λ)
    (c : BallCircuit.LayerCircuit F Y Z) :
    (c.channel hdata).mapState (σ.state Y) = σ.state Z := by
  let plan := c.toPlan hdata
  have h := plan.realizes (σ.state W) (global_configuration_consistent σ F)
  change plan.channel.mapState (restrictState (H := H.siteBasis) plan.source_subset (σ.state W)) =
    restrictState (H := H.siteBasis) plan.target_subset (σ.state W) at h
  change plan.channel.mapState (σ.state Y) = σ.state Z
  simpa only [σ.consistent] using h

/-- A circuit with independent finite physical hosts for successive blocks.
Partial traces keep the labels of all surviving spins. -/
inductive ReferenceProcess (σ : GlobalState H.siteBasis) (U : Set E) (R : ℝ)
    (Λ : Set (Configuration H.Site)) : Finset H.Site → Finset H.Site → Type (max u v (w+1))
  | id (Y : Finset H.Site) : ReferenceProcess σ U R Λ Y Y
  | trace {X Y Z : Finset H.Site} : ReferenceProcess σ U R Λ X Y → Z ⊆ Y →
      ReferenceProcess σ U R Λ X Z
  | circuit {X Y Z W : Finset H.Site} {ι : Type w} : ReferenceProcess σ U R Λ X Y →
      (F : (BallDataOn.ofGlobalState (U := U) (R := R) σ).ConfigurationFamily W Λ ι) →
      PatchCircuit.Circuit ((BallDataOn.ofGlobalState σ).configurationConstraints F) Y Z →
      ReferenceProcess σ U R Λ X Z

  | layers {X Y Z W : Finset H.Site} {ι : Type w} : ReferenceProcess σ U R Λ X Y →
      (F : (BallDataOn.ofGlobalState (U := U) (R := R) σ).ConfigurationFamily W Λ ι) →
      (BallDataOn.ofGlobalState (U := U) (R := R) σ).IsExtendible Λ →
      BallCircuit.LayerCircuit F Y Z → ReferenceProcess σ U R Λ X Z

namespace ReferenceProcess
variable {σ} {X Y Z : Finset H.Site}

def channel {Y Z : Finset H.Site} : ReferenceProcess σ U R Λ Y Z →
    QChannel (Basis H.siteBasis Y) (Basis H.siteBasis Z)
  | .id _ => QChannel.id
  | .trace p h => (restriction (H := H.siteBasis) h).comp p.channel
  | .circuit p _ c => c.channel.comp p.channel
  | .layers p _ hdata c => (c.channel hdata).comp p.channel

/-- The output on the physical reference is independent of every discarded
region and every choice of recovery channel certified by the patch data. -/
theorem on_reference (p : ReferenceProcess σ U R Λ Y Z) :
    p.channel.mapState (σ.state Y) = σ.state Z := by
  induction p with
  | id => exact QChannel.mapState_id (σ.state _)
  | trace p h ih =>
      rw [channel, QChannel.mapState_comp, ih]
      exact σ.consistent h
  | circuit p F c ih =>
      rw [channel, QChannel.mapState_comp, ih]
      exact global_extension_reference σ F c
  | layers p F hdata c ih =>
      rw [channel, QChannel.mapState_comp, ih]
      exact physical_layer_reference σ F hdata c

end ReferenceProcess
end ExtendibilityPaper.SectionNine
