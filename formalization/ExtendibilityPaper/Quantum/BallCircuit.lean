import ExtendibilityPaper.Quantum.BallConstraints
import ExtendibilityPaper.Quantum.PatchCircuitLayer

/-!
# Quantum circuit realization from admitted extendible ball data

The local channels are chosen from the original data's purification recovery
axiom, on their actual full configuration marginals. Finite geometric layers
and chronological sequences then reconstruct the target restriction of every
common positive constrained witness, with one physical channel independent of
the spectator. The existence of such an outer witness is not asserted here.
-/

noncomputable section
namespace ExtendibilityPaper.BallCircuit
open FiniteSystem FiniteLocalAxioms PatchCircuit
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U : Set E} {R : ℝ}
variable {data : BallDataOn H U R} {W Y Z T : Finset H.Site}
variable {Λ : Set (Configuration H.Site)} {ι : Type*}

/-- Select each local recovery once from the admitted original reference. -/
def localGate (F : data.ConfigurationFamily W Λ ι) (hdata : data.IsExtendible Λ)
    (i : ι) : LocalGate (data.configurationConstraints F) where
  query := i
  input := (F.configuration i).input
  output := (F.configuration i).output
  input_subset := (F.configuration i).input_subset
  output_subset := (F.configuration i).output_subset
  recovery := (data.configurationConstraints_recoverable F hdata i).choose
  recovers := (data.configurationConstraints_recoverable F hdata i).choose_spec

@[simp] theorem localGate_support (F : data.ConfigurationFamily W Λ ι)
    (hdata : data.IsExtendible Λ) (i : ι) :
    (localGate F hdata i).support = (F.configuration i).support := rfl

@[simp] theorem localGate_input (F : data.ConfigurationFamily W Λ ι)
    (hdata : data.IsExtendible Λ) (i : ι) :
    (localGate F hdata i).input = (F.configuration i).input := rfl

@[simp] theorem localGate_output (F : data.ConfigurationFamily W Λ ι)
    (hdata : data.IsExtendible Λ) (i : ι) :
    (localGate F hdata i).output = (F.configuration i).output := rfl

/-- Physical realization of one actual disjoint layer, directly from the raw
extendibility axiom rather than from separately assumed recovery maps. -/
theorem exists_layer_channel (F : data.ConfigurationFamily W Λ ι)
    (hdata : data.IsExtendible Λ) (L : Geometry.Layer H.Site) (query : Fin L.count → ι)
    (hsupport : ∀ i, ((F.configuration (query i)).support : Set H.Site) = (L.gate i).support)
    (hinput : ∀ i, ((F.configuration (query i)).input : Set H.Site) = (L.gate i).input)
    (houtput : ∀ i, ((F.configuration (query i)).output : Set H.Site) = (L.gate i).output)
    (hY : Y ⊆ W) (hZ : Z ⊆ W) (hstep : L.Transforms Y Z) :
    ∃ Φ : QChannel (Basis H.siteBasis Y) (Basis H.siteBasis Z),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((data.configurationConstraints F).witnessStatesWithAncilla A)
          ((restriction (H := H.siteBasis) hY).ancilla A) ((restriction (H := H.siteBasis) hZ).ancilla A) (Φ.ancilla A) :=
  PatchCircuit.exists_layer_channel L (fun i => localGate F hdata (query i))
    hsupport hinput houtput hY hZ hstep

/-- A layer's remaining inputs are purely geometric; quantum recovery comes
from `data.IsExtendible` when realizing the circuit. -/
structure LayerStep (F : data.ConfigurationFamily W Λ ι) (Y Z : Finset H.Site) where
  layer : Geometry.Layer H.Site
  query : Fin layer.count → ι
  support_eq : ∀ i, ((F.configuration (query i)).support : Set H.Site) = (layer.gate i).support
  input_eq : ∀ i, ((F.configuration (query i)).input : Set H.Site) = (layer.gate i).input
  output_eq : ∀ i, ((F.configuration (query i)).output : Set H.Site) = (layer.gate i).output
  source_subset : Y ⊆ W
  target_subset : Z ⊆ W
  transforms : layer.Transforms Y Z

namespace LayerStep
variable {F : data.ConfigurationFamily W Λ ι}

theorem exists_channel (s : LayerStep F Y Z) (hdata : data.IsExtendible Λ) :
    ∃ Φ : QChannel (Basis H.siteBasis Y) (Basis H.siteBasis Z),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((data.configurationConstraints F).witnessStatesWithAncilla A)
          ((restriction (H := H.siteBasis) s.source_subset).ancilla A)
          ((restriction (H := H.siteBasis) s.target_subset).ancilla A) (Φ.ancilla A) :=
  BallCircuit.exists_layer_channel F hdata s.layer s.query s.support_eq s.input_eq s.output_eq
    s.source_subset s.target_subset s.transforms

end LayerStep

/-- Finite chronological layers on one outer host, with literal intermediate regions. -/
inductive LayerCircuit (F : data.ConfigurationFamily W Λ ι) :
    Finset H.Site → Finset H.Site → Type _
  | nil {Y : Finset H.Site} (hY : Y ⊆ W) : LayerCircuit F Y Y
  | cons {Y Z T : Finset H.Site} (step : LayerStep F Y Z)
      (tail : LayerCircuit F Z T) : LayerCircuit F Y T

namespace LayerCircuit
variable {F : data.ConfigurationFamily W Λ ι}

theorem source_subset {Y Z : Finset H.Site} : LayerCircuit F Y Z → Y ⊆ W
  | .nil hY => hY
  | .cons s _ => s.source_subset

theorem target_subset {Y Z : Finset H.Site} : LayerCircuit F Y Z → Z ⊆ W
  | .nil hY => hY
  | .cons _ t => t.target_subset

/-- Raw admitted ball-data extendibility realizes the entire geometric sequence.
The physical channel is chosen before the arbitrary finite spectator. -/
theorem exists_channel (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ) :
    ∃ Φ : QChannel (Basis H.siteBasis Y) (Basis H.siteBasis Z),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((data.configurationConstraints F).witnessStatesWithAncilla A)
          ((restriction (H := H.siteBasis) c.source_subset).ancilla A)
          ((restriction (H := H.siteBasis) c.target_subset).ancilla A) (Φ.ancilla A) := by
  induction c with
  | nil hY =>
    refine ⟨restriction (H := H.siteBasis) (Finset.Subset.refl _), ?_⟩
    intro A _ _ σ hσ
    exact restriction_comp_ancilla_state A _ _ _
  | cons s t ih =>
    obtain ⟨Ψ, hΨ⟩ := ih
    obtain ⟨Φ, hΦ⟩ := s.exists_channel hdata
    refine ⟨Ψ.comp Φ, ?_⟩
    intro A _ _ σ hσ
    rw [QChannel.mapState_ancilla_comp, hΦ A σ hσ]
    exact hΨ A σ hσ

end LayerCircuit
end ExtendibilityPaper.BallCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.BallCircuit.localGate,
      ``ExtendibilityPaper.BallCircuit.exists_layer_channel,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.exists_channel] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
