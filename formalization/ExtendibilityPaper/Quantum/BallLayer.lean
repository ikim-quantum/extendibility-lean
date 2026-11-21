import ExtendibilityPaper.Quantum.BallCircuit
import ExtendibilityPaper.Quantum.PatchLayer

/-!
# Deterministic parallel circuits from extendible ball data

The plans retain the original geometry and use the local recovery channels
chosen from the admitted configuration marginals. Realization requires a
common constrained witness; this construction does not assert its existence.
-/

noncomputable section
namespace ExtendibilityPaper.BallCircuit
open FiniteSystem PatchCircuit
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U : Set E} {R : ℝ}
variable {data : BallDataOn H U R} {W Y Z Q : Finset H.Site}
variable {Λ : Set (FiniteLocalAxioms.Configuration H.Site)} {ι : Type*}
variable {F : data.ConfigurationFamily W Λ ι}

namespace LayerStep

def toPlan (s : LayerStep F Y Z) (hdata : data.IsExtendible Λ) :
    LayerPlan (data.configurationConstraints F) Y Z where
  layer := s.layer
  gate := fun i => localGate F hdata (s.query i)
  support_eq := s.support_eq
  input_eq := s.input_eq
  output_eq := s.output_eq
  source_subset := s.source_subset
  target_subset := s.target_subset
  transforms := s.transforms

@[simp] theorem toPlan_layer (s : LayerStep F Y Z) (hdata : data.IsExtendible Λ) :
    (s.toPlan hdata).layer = s.layer := rfl

def channel (s : LayerStep F Y Z) (hdata : data.IsExtendible Λ) :
    QChannel (Basis H.siteBasis Y) (Basis H.siteBasis Z) := (s.toPlan hdata).channel

theorem realizes_ancilla (s : LayerStep F Y Z) (hdata : data.IsExtendible Λ)
    (A : Type*) [Fintype A] [DecidableEq A] :
    Realizes ((data.configurationConstraints F).witnessStatesWithAncilla A)
      ((restriction (H := H.siteBasis) s.source_subset).ancilla A)
      ((restriction (H := H.siteBasis) s.target_subset).ancilla A)
      ((s.channel hdata).ancilla A) := (s.toPlan hdata).realizes_ancilla A

end LayerStep

namespace LayerCircuit

def toPlan {Y Z : Finset H.Site} (c : LayerCircuit F Y Z)
    (hdata : data.IsExtendible Λ) : LayerPlan.Sequence (data.configurationConstraints F) Y Z :=
  match c with
  | .nil hY => .nil hY
  | .cons s t => .cons (s.toPlan hdata) (t.toPlan hdata)

/-- The chronological parallel geometry is independent of the chosen quantum recovery. -/
def geometric {Y Z : Finset H.Site} : LayerCircuit F Y Z → Geometry.Circuit H.Site
  | .nil _ => []
  | .cons s t => s.layer :: t.geometric

@[simp] theorem toPlan_geometric (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ) :
    (c.toPlan hdata).geometric = c.geometric := by
  induction c with
  | nil => rfl
  | cons s t ih => exact congrArg (s.layer :: ·) ih

def channel (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ) :
    QChannel (Basis H.siteBasis Y) (Basis H.siteBasis Z) := (c.toPlan hdata).channel

def causalBase (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ)
    (Q : Finset H.Site) : Finset H.Site := (c.toPlan hdata).causalBase Q

theorem causalBase_subset (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ)
    (hQ : Q ⊆ Z) : c.causalBase hdata Q ⊆ Y := (c.toPlan hdata).causalBase_subset hQ

def causalChannel (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ) (hQ : Q ⊆ Z) :
    QChannel (Basis H.siteBasis (c.causalBase hdata Q)) (Basis H.siteBasis Q) :=
  (c.toPlan hdata).causalChannel hQ

theorem realizes_ancilla (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ)
    (A : Type*) [Fintype A] [DecidableEq A] :
    Realizes ((data.configurationConstraints F).witnessStatesWithAncilla A)
      ((restriction (H := H.siteBasis) c.source_subset).ancilla A)
      ((restriction (H := H.siteBasis) c.target_subset).ancilla A)
      ((c.channel hdata).ancilla A) := by
  have h := (c.toPlan hdata).realizes_ancilla A
  convert h using 1
  rfl

theorem causal_factorization (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ)
    (hQ : Q ⊆ Z) (X : Operator (Basis H.siteBasis Y)) :
    (restriction (H := H.siteBasis) hQ).toLinearMap ((c.channel hdata).toLinearMap X) =
      (c.causalChannel hdata hQ).toLinearMap
        ((restriction (H := H.siteBasis) (c.causalBase_subset hdata hQ)).toLinearMap X) :=
  (c.toPlan hdata).causal_factorization hQ X

theorem causal_factorization_ancilla (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ)
    (hQ : Q ⊆ Z) (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × Basis H.siteBasis Y)) :
    ((restriction (H := H.siteBasis) hQ).ancilla A).toLinearMap
        (((c.channel hdata).ancilla A).toLinearMap X) =
      ((c.causalChannel hdata hQ).ancilla A).toLinearMap
        (((restriction (H := H.siteBasis) (c.causalBase_subset hdata hQ)).ancilla A).toLinearMap X) :=
  (c.toPlan hdata).causal_factorization_ancilla hQ A X

theorem causalBase_subset_cone (c : LayerCircuit F Y Z) (hdata : data.IsExtendible Λ)
    (Q : Finset H.Site) : (c.causalBase hdata Q : Set H.Site) ⊆ c.geometric.cone Q := by
  simpa only [toPlan_geometric, causalBase] using (c.toPlan hdata).causalBase_subset_cone Q

end LayerCircuit
end ExtendibilityPaper.BallCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.BallCircuit.LayerStep.toPlan,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.channel,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.realizes_ancilla,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.causal_factorization,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.causal_factorization_ancilla,
      ``ExtendibilityPaper.BallCircuit.LayerCircuit.causalBase_subset_cone] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
