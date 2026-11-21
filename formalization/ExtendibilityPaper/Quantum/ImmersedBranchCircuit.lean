import ExtendibilityPaper.Quantum.ImmersedBranchRecovery
import ExtendibilityPaper.Quantum.PatchLayer

/-!
# Physical circuits on immersed source branches

The gates are recovered from the admitted physical ball data on each chosen
source branch. Actual geometric layers and chronological sequences select
physical channels before any spectator is supplied. Their reconstruction
identities hold on the full family of immersed ball constraints, by the
proved implication from those ball tests to the microscopic branch tests.
No positive outer witness is assumed to exist.
-/

noncomputable section
namespace ExtendibilityPaper.ImmersedBranchCircuit

open FiniteSystem FiniteLocalAxioms ImmersedConstraints PatchCircuit

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R} {Λ : Set (Configuration H.Site)} {ι : Type*}
variable {Y Z T : Finset s.Occurrence}

/-- Every correlated witness satisfying all ball-branch tests also satisfies
the microscopic tests: apply the physical-marginal implication after tracing
out the spectator. -/
theorem witnessStatesWithAncilla_subset (F : ConfigurationFamily s data W r Λ ι)
    (hr : r ≤ R) (A : Type*) [Fintype A] [DecidableEq A] :
    (ImmersedConstraints.constraints s data W r hr).witnessStatesWithAncilla A ⊆
      (F.constraints hr).witnessStatesWithAncilla A := by
  intro σ hσ
  exact F.consistent_of_ball_consistent hr
    ((QChannel.traceLeft A (Basis s.localBasis (s.regionSites W))).mapState σ) hσ

/-- One genuine parallel geometric layer. All its inputs are geometric;
the quantum recovery maps are subsequently obtained from the ball data. -/
structure LayerStep (F : ConfigurationFamily s data W r Λ ι)
    (Y Z : Finset s.Occurrence) where
  layer : Geometry.Layer s.Occurrence
  query : Fin layer.count → ι
  support_eq : ∀ i, (F.patch (query i) : Set s.Occurrence) = (layer.gate i).support
  input_eq : ∀ i,
    ((F.query (query i)).branch.pullSites (F.configuration (query i)).input : Set s.Occurrence) =
      (layer.gate i).input
  output_eq : ∀ i,
    ((F.query (query i)).branch.pullSites (F.configuration (query i)).output : Set s.Occurrence) =
      (layer.gate i).output
  source_subset : Y ⊆ s.regionSites W
  target_subset : Z ⊆ s.regionSites W
  transforms : layer.Transforms Y Z

namespace LayerStep
variable {F : ConfigurationFamily s data W r Λ ι}

/-- Supply the proved branch recoveries to the deterministic layer compiler. -/
def toPlan (p : LayerStep F Y Z) (hr : r ≤ R) (hdata : data.IsExtendible Λ) :
    LayerPlan (F.constraints hr) Y Z where
  layer := p.layer
  gate := fun i => F.localGate hr hdata (p.query i)
  support_eq := by intro i; simpa only [ConfigurationFamily.localGate_support] using p.support_eq i
  input_eq := by intro i; simpa only [ConfigurationFamily.localGate_input] using p.input_eq i
  output_eq := by intro i; simpa only [ConfigurationFamily.localGate_output] using p.output_eq i
  source_subset := p.source_subset
  target_subset := p.target_subset
  transforms := p.transforms

def channel (p : LayerStep F Y Z) (hr : r ≤ R) (hdata : data.IsExtendible Λ) :
    QChannel (Basis s.localBasis Y) (Basis s.localBasis Z) := (p.toPlan hr hdata).channel

/-- The chosen layer channel reconstructs every full ball-consistent witness
jointly with every finite spectator. -/
theorem realizes_ancilla (p : LayerStep F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (A : Type*) [Fintype A] [DecidableEq A] :
    Realizes ((ImmersedConstraints.constraints s data W r hr).witnessStatesWithAncilla A)
      ((restriction (H := s.localBasis) p.source_subset).ancilla A)
      ((restriction (H := s.localBasis) p.target_subset).ancilla A)
      ((p.channel hr hdata).ancilla A) := by
  intro σ hσ
  exact (p.toPlan hr hdata).realizes_ancilla A σ
    (witnessStatesWithAncilla_subset F hr A hσ)

theorem exists_channel (p : LayerStep F Y Z) (hr : r ≤ R) (hdata : data.IsExtendible Λ) :
    ∃ Φ : QChannel (Basis s.localBasis Y) (Basis s.localBasis Z),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((ImmersedConstraints.constraints s data W r hr).witnessStatesWithAncilla A)
          ((restriction (H := s.localBasis) p.source_subset).ancilla A)
          ((restriction (H := s.localBasis) p.target_subset).ancilla A) (Φ.ancilla A) :=
  ⟨p.channel hr hdata, p.realizes_ancilla hr hdata⟩

end LayerStep

/-- The original layer theorem, with all quantum hypotheses supplied by
extendibility of the admitted ball data. -/
theorem exists_layer_channel (F : ConfigurationFamily s data W r Λ ι)
    (hr : r ≤ R) (hdata : data.IsExtendible Λ) (L : Geometry.Layer s.Occurrence)
    (query : Fin L.count → ι)
    (hsupport : ∀ i, (F.patch (query i) : Set s.Occurrence) = (L.gate i).support)
    (hinput : ∀ i,
      ((F.query (query i)).branch.pullSites (F.configuration (query i)).input : Set s.Occurrence) =
        (L.gate i).input)
    (houtput : ∀ i,
      ((F.query (query i)).branch.pullSites (F.configuration (query i)).output : Set s.Occurrence) =
        (L.gate i).output)
    (hY : Y ⊆ s.regionSites W) (hZ : Z ⊆ s.regionSites W) (hstep : L.Transforms Y Z) :
    ∃ Φ : QChannel (Basis s.localBasis Y) (Basis s.localBasis Z),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((ImmersedConstraints.constraints s data W r hr).witnessStatesWithAncilla A)
          ((restriction (H := s.localBasis) hY).ancilla A)
          ((restriction (H := s.localBasis) hZ).ancilla A) (Φ.ancilla A) :=
  (LayerStep.mk L query hsupport hinput houtput hY hZ hstep).exists_channel hr hdata

/-- A chronological sequence retains the literal intermediate occurrence sets. -/
inductive LayerCircuit (F : ConfigurationFamily s data W r Λ ι) :
    Finset s.Occurrence → Finset s.Occurrence → Type _
  | nil {Y : Finset s.Occurrence} (hY : Y ⊆ s.regionSites W) : LayerCircuit F Y Y
  | cons {Y Z T : Finset s.Occurrence} (step : LayerStep F Y Z)
      (tail : LayerCircuit F Z T) : LayerCircuit F Y T

namespace LayerCircuit
variable {F : ConfigurationFamily s data W r Λ ι}

theorem source_subset {Y Z : Finset s.Occurrence} : LayerCircuit F Y Z → Y ⊆ s.regionSites W
  | .nil hY => hY
  | .cons p _ => p.source_subset

theorem target_subset {Y Z : Finset s.Occurrence} : LayerCircuit F Y Z → Z ⊆ s.regionSites W
  | .nil hY => hY
  | .cons _ t => t.target_subset

def toPlan {Y Z : Finset s.Occurrence} (c : LayerCircuit F Y Z)
    (hr : r ≤ R) (hdata : data.IsExtendible Λ) : LayerPlan.Sequence (F.constraints hr) Y Z :=
  match c with
  | .nil hY => .nil hY
  | .cons p t => .cons (p.toPlan hr hdata) (t.toPlan hr hdata)

def geometric {Y Z : Finset s.Occurrence} : LayerCircuit F Y Z → Geometry.Circuit s.Occurrence
  | .nil _ => []
  | .cons p t => p.layer :: t.geometric

@[simp] theorem toPlan_geometric (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) : (c.toPlan hr hdata).geometric = c.geometric := by
  induction c with
  | nil => rfl
  | cons p t ih => exact congrArg (p.layer :: ·) ih

/-- Compose the actual physical layer channels, before choosing a spectator. -/
def channel (c : LayerCircuit F Y Z) (hr : r ≤ R) (hdata : data.IsExtendible Λ) :
    QChannel (Basis s.localBasis Y) (Basis s.localBasis Z) := (c.toPlan hr hdata).channel

theorem realizes_ancilla (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (A : Type*) [Fintype A] [DecidableEq A] :
    Realizes ((ImmersedConstraints.constraints s data W r hr).witnessStatesWithAncilla A)
      ((restriction (H := s.localBasis) c.source_subset).ancilla A)
      ((restriction (H := s.localBasis) c.target_subset).ancilla A)
      ((c.channel hr hdata).ancilla A) := by
  intro σ hσ
  exact (c.toPlan hr hdata).realizes_ancilla A σ
    (witnessStatesWithAncilla_subset F hr A hσ)

theorem exists_channel (c : LayerCircuit F Y Z) (hr : r ≤ R) (hdata : data.IsExtendible Λ) :
    ∃ Φ : QChannel (Basis s.localBasis Y) (Basis s.localBasis Z),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((ImmersedConstraints.constraints s data W r hr).witnessStatesWithAncilla A)
          ((restriction (H := s.localBasis) c.source_subset).ancilla A)
          ((restriction (H := s.localBasis) c.target_subset).ancilla A) (Φ.ancilla A) :=
  ⟨c.channel hr hdata, c.realizes_ancilla hr hdata⟩

/-- Different geometric circuits with these endpoints agree on every visible
input that has a witness satisfying the full ball-branch constraints. -/
theorem coherent (c d : LayerCircuit F Y Z) (hr : r ≤ R) (hdata : data.IsExtendible Λ)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × Basis s.localBasis Y))
    (hρ : ρ ∈ (ImmersedConstraints.constraints s data W r hr).informationConvexWithAncilla
      A c.source_subset) :
    ((c.channel hr hdata).ancilla A).mapState ρ =
      ((d.channel hr hdata).ancilla A).mapState ρ :=
  (c.realizes_ancilla hr hdata A).unique_on_visible (d.realizes_ancilla hr hdata A) ρ hρ

/-- Preserve the full joint state of the spectator and any occurrence region
present at both endpoints, including when intermediate layers touch it. -/
theorem preserves_joint (c : LayerCircuit F Y Z) (hr : r ≤ R) (hdata : data.IsExtendible Λ)
    (A : Type*) [Fintype A] [DecidableEq A] {K : Finset s.Occurrence}
    (hKY : K ⊆ Y) (hKZ : K ⊆ Z) (ρ : QState (A × Basis s.localBasis Y))
    (hρ : ρ ∈ (ImmersedConstraints.constraints s data W r hr).informationConvexWithAncilla
      A c.source_subset) :
    ((restriction (H := s.localBasis) hKZ).ancilla A).mapState
        (((c.channel hr hdata).ancilla A).mapState ρ) =
      ((restriction (H := s.localBasis) hKY).ancilla A).mapState ρ := by
  apply (c.realizes_ancilla hr hdata A).preserves_readout
    ((restriction (H := s.localBasis) hKY).ancilla A)
    ((restriction (H := s.localBasis) hKZ).ancilla A) ?_ ρ hρ
  intro σ _
  simp only [restriction_comp_ancilla_state]

/-- Forward and reverse geometric circuits give a CPTP isomorphism of the
actual immersed ball-information convex sets with every spectator. -/
def isoWithAncilla (c : LayerCircuit F Y Z) (d : LayerCircuit F Z Y)
    (hr : r ≤ R) (hdata : data.IsExtendible Λ)
    (A : Type*) [Fintype A] [DecidableEq A] :
    ChannelIso
      ((ImmersedConstraints.constraints s data W r hr).informationConvexWithAncilla A c.source_subset)
      ((ImmersedConstraints.constraints s data W r hr).informationConvexWithAncilla A c.target_subset) :=
  commonWitnessIso _ _ _ ((c.channel hr hdata).ancilla A) ((d.channel hr hdata).ancilla A)
    (c.realizes_ancilla hr hdata A) (d.realizes_ancilla hr hdata A)

end LayerCircuit
end ExtendibilityPaper.ImmersedBranchCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedBranchCircuit.witnessStatesWithAncilla_subset,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerStep.toPlan,
      ``ExtendibilityPaper.ImmersedBranchCircuit.exists_layer_channel,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.channel,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.exists_channel,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.realizes_ancilla,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.coherent,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.preserves_joint,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.isoWithAncilla] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
