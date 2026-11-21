import ExtendibilityPaper.Quantum.DomainCircuit

/-!
# Canonical domain comparisons with joint protected readouts

The source and target are arbitrary bounded regions in one physical witness
domain. Canonical reference-ball consistency supplies all recovery references;
forward and reverse actual circuits then identify their visible states. The
physical channels are fixed before introducing an ancilla, protected region,
or prescribed joint state. No nonemptiness or comparison of different witness
domains is inferred here.
-/
noncomputable section
namespace ExtendibilityPaper.BallDataOn
open FiniteSystem FiniteLocalAxioms
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
  {H : AmbientSpinSystem.{u,v} E} {U V Y Z T : Set E} {R r : ℝ}
  (data : BallDataOn H U R)
  {hV : Bornology.IsBounded V} {hr : r ≤ R}
  {Λ : Set (Configuration H.Site)} {ι : Type*}

/-- The external system may be jointly correlated with the full positive
witness; only its physical marginal satisfies the canonical ball tests. -/
def informationConvexOnWithAncilla (Y V : Set E)
    (hY : Bornology.IsBounded Y) (hV : Bornology.IsBounded V) (hYV : Y ⊆ V)
    (r : ℝ) (hr : r ≤ R) (A : Type*) [Fintype A] [DecidableEq A] :
    StateSet (A × H.RegionBasis Y hY) :=
  (data.domainConstraints V hV r hr).informationConvexWithAncilla A
    (H.regionSites_mono hY hV hYV)

/-- Canonical ball tests imply all local circuit constraints on a correlated
outer witness, by applying the proved physical-marginal implication. -/
theorem domainWitnessWithAncilla_configuration
    (F : data.ConfigurationFamily (H.regionSites V hV) Λ ι)
    (href : ∀ i, Metric.ball (F.center i) r ⊆ V)
    (hpatch : ∀ i, (F.configuration i).support ⊆
      H.regionSites (Metric.ball (F.center i) r) Metric.isBounded_ball)
    (A : Type*) [Fintype A] [DecidableEq A] :
    (data.domainConstraints V hV r hr).witnessStatesWithAncilla A ⊆
      (data.configurationConstraints F).witnessStatesWithAncilla A := by
  intro σ hσ
  exact IsConsistentOn.configurationConstraints data hσ F href hpatch

/-- An actual patch circuit reconstructs the entire joint target marginal of
every canonical-domain witness, with the same physical channel for every A. -/
theorem circuit_on_domainWitness_ancilla
    (F : data.ConfigurationFamily (H.regionSites V hV) Λ ι)
    (href : ∀ i, Metric.ball (F.center i) r ⊆ V)
    (hpatch : ∀ i, (F.configuration i).support ⊆
      H.regionSites (Metric.ball (F.center i) r) Metric.isBounded_ball)
    {S Q : Finset H.Site} (c : PatchCircuit.Circuit (data.configurationConstraints F) S Q)
    (A : Type*) [Fintype A] [DecidableEq A] :
    Realizes ((data.domainConstraints V hV r hr).witnessStatesWithAncilla A)
      ((restriction (H := H.siteBasis) c.source_subset).ancilla A)
      ((restriction (H := H.siteBasis) c.target_subset).ancilla A)
      (c.channel.ancilla A) := by
  intro σ hσ
  exact c.realizes_ancilla A σ
    (data.domainWitnessWithAncilla_configuration F href hpatch A hσ)

variable (F : data.ConfigurationFamily (H.regionSites V hV) Λ ι)
  (href : ∀ i, Metric.ball (F.center i) r ⊆ V)
  (hpatch : ∀ i, (F.configuration i).support ⊆
    H.regionSites (Metric.ball (F.center i) r) Metric.isBounded_ball)
  {hY : Bornology.IsBounded Y} {hZ : Bornology.IsBounded Z}
  {hT : Bornology.IsBounded T}

/-- Actual forward and reverse physical circuits compare possibly nonnested
bounded readouts of the same canonical-domain positive witness set. -/
def circuitIsoOn (hYV : Y ⊆ V) (hZV : Z ⊆ V)
    (c : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Y hY) (H.regionSites Z hZ))
    (d : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Z hZ) (H.regionSites Y hY)) :
    ChannelIso (data.informationConvexOn Y V hY hV hYV r hr)
      (data.informationConvexOn Z V hZ hV hZV r hr) :=
  commonWitnessIso _ _ _ c.channel d.channel
    (fun _ hσ ↦ data.circuit_on_domainWitness hσ F href hpatch c)
    (fun _ hσ ↦ data.circuit_on_domainWitness hσ F href hpatch d)

@[simp] theorem circuitIsoOn_forward (hYV : Y ⊆ V) (hZV : Z ⊆ V)
    (c : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Y hY) (H.regionSites Z hZ))
    (d : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Z hZ) (H.regionSites Y hY)) :
    (data.circuitIsoOn F href hpatch (hr := hr) hYV hZV c d).forward = c.channel := rfl

/-- The very same two physical channels work with every correlated ancilla. -/
def circuitIsoOnWithAncilla (hYV : Y ⊆ V) (hZV : Z ⊆ V)
    (c : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Y hY) (H.regionSites Z hZ))
    (d : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Z hZ) (H.regionSites Y hY))
    (A : Type*) [Fintype A] [DecidableEq A] :
    ChannelIso (data.informationConvexOnWithAncilla Y V hY hV hYV r hr A)
      (data.informationConvexOnWithAncilla Z V hZ hV hZV r hr A) :=
  commonWitnessIso _ _ _ (c.channel.ancilla A) (d.channel.ancilla A)
    (data.circuit_on_domainWitness_ancilla F href hpatch c A)
    (data.circuit_on_domainWitness_ancilla F href hpatch d A)

@[simp] theorem circuitIsoOnWithAncilla_forward (hYV : Y ⊆ V) (hZV : Z ⊆ V)
    (c : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Y hY) (H.regionSites Z hZ))
    (d : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Z hZ) (H.regionSites Y hY))
    (A : Type*) [Fintype A] [DecidableEq A] :
    (data.circuitIsoOnWithAncilla F href hpatch (hr := hr) hYV hZV c d A).forward =
      c.channel.ancilla A := rfl

@[simp] theorem circuitIsoOnWithAncilla_backward (hYV : Y ⊆ V) (hZV : Z ⊆ V)
    (c : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Y hY) (H.regionSites Z hZ))
    (d : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Z hZ) (H.regionSites Y hY))
    (A : Type*) [Fintype A] [DecidableEq A] :
    (data.circuitIsoOnWithAncilla F href hpatch (hr := hr) hYV hZV c d A).backward =
      d.channel.ancilla A := rfl

include href hpatch in
/-- Preserve the full joint A × K density for any K present at both endpoints.
No gatewise avoidance of K is required. -/
theorem circuit_preserves_joint_on (hYV : Y ⊆ V)
    (c : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Y hY) (H.regionSites Z hZ))
    (A : Type*) [Fintype A] [DecidableEq A]
    {K : Finset H.Site} (hKY : K ⊆ H.regionSites Y hY) (hKZ : K ⊆ H.regionSites Z hZ)
    (ρ : QState (A × H.RegionBasis Y hY))
    (hρ : ρ ∈ data.informationConvexOnWithAncilla Y V hY hV hYV r hr A) :
    ((restriction (H := H.siteBasis) hKZ).ancilla A).mapState
        ((c.channel.ancilla A).mapState ρ) =
      ((restriction (H := H.siteBasis) hKY).ancilla A).mapState ρ := by
  apply (data.circuit_on_domainWitness_ancilla F href hpatch c A).preserves_readout
    ((restriction (H := H.siteBasis) hKY).ancilla A)
    ((restriction (H := H.siteBasis) hKZ).ancilla A) ?_ ρ hρ
  intro σ _
  simp only [restriction_comp_ancilla_state]

/-- Each prescribed joint fiber inherits the same physical forward and reverse
channels, including when the prescribed density is incompatible and the fiber
is empty. The circuits are parameters before A, K, and τ. -/
def circuitIsoOnJointFiber (hYV : Y ⊆ V) (hZV : Z ⊆ V)
    (c : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Y hY) (H.regionSites Z hZ))
    (d : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Z hZ) (H.regionSites Y hY))
    (A : Type*) [Fintype A] [DecidableEq A]
    {K : Finset H.Site} (hKY : K ⊆ H.regionSites Y hY) (hKZ : K ⊆ H.regionSites Z hZ)
    (τ : QState (A × Basis H.siteBasis K)) :
    ChannelIso
      ((data.informationConvexOnWithAncilla Y V hY hV hYV r hr A).fiber
        ((restriction (H := H.siteBasis) hKY).ancilla A) τ)
      ((data.informationConvexOnWithAncilla Z V hZ hV hZV r hr A).fiber
        ((restriction (H := H.siteBasis) hKZ).ancilla A) τ) :=
  (data.circuitIsoOnWithAncilla F href hpatch hYV hZV c d A).onFiber _ _
    (data.circuit_preserves_joint_on F href hpatch hYV c A hKY hKZ)
    (data.circuit_preserves_joint_on F href hpatch hZV d A hKZ hKY) τ

@[simp] theorem circuitIsoOnJointFiber_forward (hYV : Y ⊆ V) (hZV : Z ⊆ V)
    (c : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Y hY) (H.regionSites Z hZ))
    (d : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Z hZ) (H.regionSites Y hY))
    (A : Type*) [Fintype A] [DecidableEq A]
    {K : Finset H.Site} (hKY : K ⊆ H.regionSites Y hY) (hKZ : K ⊆ H.regionSites Z hZ)
    (τ : QState (A × Basis H.siteBasis K)) :
    (data.circuitIsoOnJointFiber F href hpatch (hr := hr) hYV hZV c d A hKY hKZ τ).forward =
      c.channel.ancilla A := rfl

@[simp] theorem circuitIsoOnJointFiber_backward (hYV : Y ⊆ V) (hZV : Z ⊆ V)
    (c : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Y hY) (H.regionSites Z hZ))
    (d : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Z hZ) (H.regionSites Y hY))
    (A : Type*) [Fintype A] [DecidableEq A]
    {K : Finset H.Site} (hKY : K ⊆ H.regionSites Y hY) (hKZ : K ⊆ H.regionSites Z hZ)
    (τ : QState (A × Basis H.siteBasis K)) :
    (data.circuitIsoOnJointFiber F href hpatch (hr := hr) hYV hZV c d A hKY hKZ τ).backward =
      d.channel.ancilla A := rfl

include href hpatch in
/-- The induced joint-state action is independent of the certified circuit. -/
theorem circuit_coherent_on_withAncilla (hYV : Y ⊆ V)
    (c d : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Y hY) (H.regionSites Z hZ))
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis Y hY))
    (hρ : ρ ∈ data.informationConvexOnWithAncilla Y V hY hV hYV r hr A) :
    (c.channel.ancilla A).mapState ρ = (d.channel.ancilla A).mapState ρ :=
  (data.circuit_on_domainWitness_ancilla F href hpatch c A).unique_on_visible
    (data.circuit_on_domainWitness_ancilla F href hpatch d A) ρ hρ

include href hpatch in
/-- Two successive comparisons and a direct comparison agree on the full
joint visible state, by their common canonical-domain witness. -/
theorem circuit_triangle_on_withAncilla (hYV : Y ⊆ V)
    (c : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Y hY) (H.regionSites Z hZ))
    (d : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Z hZ) (H.regionSites T hT))
    (e : PatchCircuit.Circuit (data.configurationConstraints F)
      (H.regionSites Y hY) (H.regionSites T hT))
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis Y hY))
    (hρ : ρ ∈ data.informationConvexOnWithAncilla Y V hY hV hYV r hr A) :
    (d.channel.ancilla A).mapState ((c.channel.ancilla A).mapState ρ) =
      (e.channel.ancilla A).mapState ρ :=
  commonWitness_coherence (data.circuit_on_domainWitness_ancilla F href hpatch c A)
    (data.circuit_on_domainWitness_ancilla F href hpatch d A)
    (data.circuit_on_domainWitness_ancilla F href hpatch e A) ρ hρ

end ExtendibilityPaper.BallDataOn

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.BallDataOn.domainWitnessWithAncilla_configuration,
      ``ExtendibilityPaper.BallDataOn.circuit_on_domainWitness_ancilla,
      ``ExtendibilityPaper.BallDataOn.circuitIsoOn,
      ``ExtendibilityPaper.BallDataOn.circuitIsoOnWithAncilla,
      ``ExtendibilityPaper.BallDataOn.circuit_preserves_joint_on,
      ``ExtendibilityPaper.BallDataOn.circuitIsoOnJointFiber,
      ``ExtendibilityPaper.BallDataOn.circuitIsoOnJointFiber_forward,
      ``ExtendibilityPaper.BallDataOn.circuitIsoOnJointFiber_backward,
      ``ExtendibilityPaper.BallDataOn.circuit_coherent_on_withAncilla,
      ``ExtendibilityPaper.BallDataOn.circuit_triangle_on_withAncilla] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
