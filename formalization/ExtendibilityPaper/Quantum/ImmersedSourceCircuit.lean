import ExtendibilityPaper.Quantum.ImmersedGeometricCircuit
import ExtendibilityPaper.Quantum.ImmersedBranchGeometry

/-!
# Compile actual source-region circuits to quantum channels

A source layer supplies a geometric gate identity for each chosen ball
branch. The finite support, input, and output identities are then proved
from literal occurrence selection. Source circuits retain their intermediate
regions, layer counts, and exact occurrence-level geometric circuits.
The only quantum premise is extendibility of the original admitted geometric
family; the resulting channels work with every full ball-consistent witness
and every spectator.
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily

open FiniteSystem Geometry.MicroRecipe

universe u v w

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R} {Γ : Set (Configuration E)} {ι : Type*}

/-- A source geometric layer contains no finite-factor matching or quantum
recovery assumptions. Its gates are actual chosen-branch microscopic gates. -/
structure SourceLayerStep (F : GeometricConfigurationFamily s data W r Γ ι)
    (Y Z : Set P) where
  layer : Geometry.Layer P
  query : Fin layer.count → ι
  gate_eq : ∀ i, (F.query (query i)).branch.sourceGate (F.configuration (query i)).toGate =
    layer.gate i
  source_subset : Y ⊆ W
  target_subset : Z ⊆ W
  transforms : layer.Transforms Y Z

namespace SourceLayerStep

variable {F : GeometricConfigurationFamily s data W r Γ ι} {Y Z : Set P}

/-- All finite matching fields are consequences of the geometric gate equality. -/
def toFiniteStep (p : SourceLayerStep F Y Z) (hr : r ≤ R) :
    ImmersedBranchCircuit.LayerStep (F.toConfigurationFamily hr)
      (s.regionSites Y) (s.regionSites Z) where
  layer := s.occurrenceLayer p.layer
  query := p.query
  support_eq i := by
    change Fin p.layer.count at i
    change ((F.query (p.query i)).branch.pullSites
      ((F.configuration (p.query i)).ambientConfiguration H (F.support_bounded (p.query i))).support :
      Set s.Occurrence) = _
    rw [s.occurrenceLayer_gate, ← p.gate_eq i]
    exact (F.query (p.query i)).branch.coe_pullSites_ambientConfiguration_support
      (F.configuration (p.query i)) (F.support_bounded (p.query i))
  input_eq i := by
    change Fin p.layer.count at i
    change ((F.query (p.query i)).branch.pullSites
      ((F.configuration (p.query i)).ambientConfiguration H (F.support_bounded (p.query i))).input :
      Set s.Occurrence) = _
    rw [s.occurrenceLayer_gate, ← p.gate_eq i]
    exact (F.query (p.query i)).branch.coe_pullSites_ambientConfiguration_input
      (F.configuration (p.query i)) (F.support_bounded (p.query i))
  output_eq i := by
    change Fin p.layer.count at i
    change ((F.query (p.query i)).branch.pullSites
      ((F.configuration (p.query i)).ambientConfiguration H (F.support_bounded (p.query i))).output :
      Set s.Occurrence) = _
    rw [s.occurrenceLayer_gate, ← p.gate_eq i]
    exact (F.query (p.query i)).branch.coe_pullSites_ambientConfiguration_output
      (F.configuration (p.query i)) (F.support_bounded (p.query i))
  source_subset := s.regionSites_mono p.source_subset
  target_subset := s.regionSites_mono p.target_subset
  transforms := s.occurrenceLayer_transforms p.transforms

@[simp] theorem toFiniteStep_layer (p : SourceLayerStep F Y Z) (hr : r ≤ R) :
    (p.toFiniteStep hr).layer = s.occurrenceLayer p.layer := rfl

end SourceLayerStep

/-- Chronological layers with literal intermediate source regions. -/
inductive SourceLayerCircuit (F : GeometricConfigurationFamily s data W r Γ ι) :
    Set P → Set P → Type _
  | nil {Y : Set P} (hY : Y ⊆ W) : SourceLayerCircuit F Y Y
  | cons {Y Z T : Set P} (step : SourceLayerStep F Y Z)
      (tail : SourceLayerCircuit F Z T) : SourceLayerCircuit F Y T

namespace SourceLayerCircuit

variable {F : GeometricConfigurationFamily s data W r Γ ι} {Y Z : Set P}

omit [CompactSpace P] in
theorem source_subset {Y Z : Set P} : SourceLayerCircuit F Y Z → Y ⊆ W
  | .nil hY => hY
  | .cons p _ => p.source_subset

omit [CompactSpace P] in
theorem target_subset {Y Z : Set P} : SourceLayerCircuit F Y Z → Z ⊆ W
  | .nil hY => hY
  | .cons _ t => t.target_subset

def geometric {Y Z : Set P} : SourceLayerCircuit F Y Z → Geometry.Circuit P
  | .nil _ => []
  | .cons p t => p.layer :: t.geometric

omit [CompactSpace P] in
theorem geometric_transforms (c : SourceLayerCircuit F Y Z) : c.geometric.Transforms Y Z := by
  induction c with
  | nil => exact .nil _
  | cons p t ih => exact .cons p.transforms ih

def toFiniteCircuit {Y Z : Set P} (c : SourceLayerCircuit F Y Z) (hr : r ≤ R) :
    ImmersedBranchCircuit.LayerCircuit (F.toConfigurationFamily hr)
      (s.regionSites Y) (s.regionSites Z) :=
  match c with
  | .nil hY => .nil (s.regionSites_mono hY)
  | .cons p t => .cons (p.toFiniteStep hr) (t.toFiniteCircuit hr)

/-- Compiling the circuit retains the exact source-point pullback of every
geometric layer, not merely a support containment or a depth bound. -/
@[simp] theorem toFiniteCircuit_geometric (c : SourceLayerCircuit F Y Z) (hr : r ≤ R) :
    (c.toFiniteCircuit hr).geometric = s.occurrenceCircuit c.geometric := by
  induction c with
  | nil => rfl
  | cons p t ih => exact congrArg (s.occurrenceLayer p.layer :: ·) ih

theorem toFiniteCircuit_length (c : SourceLayerCircuit F Y Z) (hr : r ≤ R) :
    (c.toFiniteCircuit hr).geometric.length = c.geometric.length := by
  rw [c.toFiniteCircuit_geometric, s.occurrenceCircuit_length]

theorem toFiniteCircuit_counts (c : SourceLayerCircuit F Y Z) (hr : r ≤ R) :
    (c.toFiniteCircuit hr).geometric.map Geometry.Layer.count =
      c.geometric.map Geometry.Layer.count := by
  rw [c.toFiniteCircuit_geometric]
  exact Geometry.Circuit.pullback_counts c.geometric s.sourcePoint

theorem toFiniteCircuit_cone (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (Q : Set s.Occurrence) :
    (c.toFiniteCircuit hr).geometric.cone Q = (s.occurrenceCircuit c.geometric).cone Q := by
  rw [c.toFiniteCircuit_geometric]

/-- Projecting the finite causal cone lands in the original source cone.
No surjectivity of the set of occupied source points is assumed. -/
theorem image_toFiniteCircuit_cone_subset (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (Q : Set s.Occurrence) :
    s.sourcePoint '' (c.toFiniteCircuit hr).geometric.cone Q ⊆
      c.geometric.cone (s.sourcePoint '' Q) := by
  rw [c.toFiniteCircuit_geometric]
  exact Geometry.Circuit.image_pullback_cone_subset c.geometric s.sourcePoint Q

/-- One physical CPTP channel, chosen without an outer witness or spectator. -/
def channel (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) :
    QChannel (s.RegionBasis Y) (s.RegionBasis Z) :=
  F.channel hr hdata (c.toFiniteCircuit hr)

theorem realizes_ancilla (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ)
    (A : Type*) [Fintype A] [DecidableEq A] :
    Realizes ((ImmersedConstraints.constraints s data W r hr).witnessStatesWithAncilla A)
      ((s.restriction c.source_subset).ancilla A)
      ((s.restriction c.target_subset).ancilla A) ((c.channel hr hdata).ancilla A) :=
  F.channel_realizes_ancilla hr hdata (c.toFiniteCircuit hr) A

theorem exists_channel (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) :
    ∃ Φ : QChannel (s.RegionBasis Y) (s.RegionBasis Z),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((ImmersedConstraints.constraints s data W r hr).witnessStatesWithAncilla A)
          ((s.restriction c.source_subset).ancilla A)
          ((s.restriction c.target_subset).ancilla A) (Φ.ancilla A) :=
  ⟨c.channel hr hdata, c.realizes_ancilla hr hdata⟩

/-- Different source circuits agree on every visible state with a positive
full ball-consistent witness, jointly with the spectator. -/
theorem coherent (c d : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × s.RegionBasis Y))
    (hρ : ρ ∈ (ImmersedConstraints.constraints s data W r hr).informationConvexWithAncilla
      A (s.regionSites_mono c.source_subset)) :
    ((c.channel hr hdata).ancilla A).mapState ρ =
      ((d.channel hr hdata).ancilla A).mapState ρ :=
  (c.realizes_ancilla hr hdata A).unique_on_visible (d.realizes_ancilla hr hdata A) ρ hρ

/-- Any source region retained at both endpoints keeps its full joint state
with the spectator, including when intermediate layers touch it. -/
theorem preserves_joint (c : SourceLayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ)
    (A : Type*) [Fintype A] [DecidableEq A] {K : Set P}
    (hKY : K ⊆ Y) (hKZ : K ⊆ Z) (ρ : QState (A × s.RegionBasis Y))
    (hρ : ρ ∈ (ImmersedConstraints.constraints s data W r hr).informationConvexWithAncilla
      A (s.regionSites_mono c.source_subset)) :
    ((s.restriction hKZ).ancilla A).mapState (((c.channel hr hdata).ancilla A).mapState ρ) =
      ((s.restriction hKY).ancilla A).mapState ρ :=
  (c.toFiniteCircuit hr).preserves_joint hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)
    A (s.regionSites_mono hKY) (s.regionSites_mono hKZ) ρ hρ

/-- Forward and reverse source circuits produce a CPTP isomorphism of the
actual immersed information-convex sets, with every finite spectator. -/
def isoWithAncilla (c : SourceLayerCircuit F Y Z) (d : SourceLayerCircuit F Z Y)
    (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ)
    (A : Type*) [Fintype A] [DecidableEq A] :
    ChannelIso
      ((ImmersedConstraints.constraints s data W r hr).informationConvexWithAncilla
        A (s.regionSites_mono c.source_subset))
      ((ImmersedConstraints.constraints s data W r hr).informationConvexWithAncilla
        A (s.regionSites_mono c.target_subset)) :=
  (c.toFiniteCircuit hr).isoWithAncilla (d.toFiniteCircuit hr) hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata) A

end SourceLayerCircuit
end ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerStep.toFiniteStep,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.geometric_transforms,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_geometric,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_length,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_counts,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.image_toFiniteCircuit_cone_subset,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.channel,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.realizes_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.exists_channel,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.coherent,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.preserves_joint,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.isoWithAncilla] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
