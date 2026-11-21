import ExtendibilityPaper.Quantum.PatchCausalGeometry

/-!
# Deterministic quantum realization and causality of parallel patch layers

Each plan retains its original geometric layer and local gate certificates.
Its channel is explicitly the serial circuit followed by the requested
partial trace. Causal factorization holds on every operator; constrained
reconstruction is proved separately from local recovery. No witness
nonemptiness is inferred from either statement.
-/

noncomputable section
namespace ExtendibilityPaper.PatchCircuit
open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z T Q : Finset Ω} {ι : Type*} {D : LocalConstraints H W ι}

structure LayerPlan (D : LocalConstraints H W ι) (Y Z : Finset Ω) where
  layer : Geometry.Layer Ω
  gate : Fin layer.count → LocalGate D
  support_eq : ∀ i, ((gate i).support : Set Ω) = (layer.gate i).support
  input_eq : ∀ i, ((gate i).input : Set Ω) = (layer.gate i).input
  output_eq : ∀ i, ((gate i).output : Set Ω) = (layer.gate i).output
  source_subset : Y ⊆ W
  target_subset : Z ⊆ W
  transforms : layer.Transforms Y Z

namespace LayerPlan

theorem pairwise (p : LayerPlan D Y Z) :
    (List.ofFn p.gate).Pairwise (fun g k => Disjoint g.support k.support) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  have hd := p.layer.disjoint (ne_of_lt hij)
  dsimp only at hd
  rw [← p.support_eq i, ← p.support_eq j] at hd
  exact Finset.disjoint_coe.mp hd

theorem inputs_available (p : LayerPlan D Y Z) :
    ∀ g ∈ List.ofFn p.gate, g.input ⊆ Y := by
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  intro x hx
  apply ((p.layer.transforms_iff _ _).mp p.transforms).1 i
  simpa only [← p.input_eq i, Finset.mem_coe] using hx

/-- The literal ascending-index serialization, including each original recovery map. -/
def serialized (p : LayerPlan D Y Z) :
    Circuit D Y (LocalGate.runMax (List.ofFn p.gate) Y) :=
  LocalGate.serialize (List.ofFn p.gate) p.pairwise p.source_subset p.inputs_available

theorem target_available (p : LayerPlan D Y Z) :
    Z ⊆ LocalGate.runMax (List.ofFn p.gate) Y := by
  have hc := (p.layer.transforms_iff _ _).mp p.transforms
  apply LocalGate.target_subset_runMax _ p.pairwise
  · intro g hg x hx hxg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    have hh := hc.2.1 i ⟨hx, by simpa only [← p.support_eq i, Finset.mem_coe] using hxg⟩
    simpa only [← p.output_eq i, Finset.mem_coe] using hh
  · intro x hx hout
    apply (hc.2.2 ⟨hx, ?_⟩).1
    intro hh
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hh
    apply hout (p.gate i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simpa only [← p.support_eq i, Finset.mem_coe] using hi

def channel (p : LayerPlan D Y Z) : QChannel (Basis H Y) (Basis H Z) :=
  (restriction p.target_available).comp p.serialized.channel

theorem realizes_ancilla (p : LayerPlan D Y Z)
    (A : Type*) [Fintype A] [DecidableEq A] :
    Realizes (D.witnessStatesWithAncilla A)
      ((restriction p.source_subset).ancilla A) ((restriction p.target_subset).ancilla A)
      (p.channel.ancilla A) := by
  intro σ hσ
  rw [channel, QChannel.mapState_ancilla_comp, p.serialized.realizes_ancilla A σ hσ]
  exact restriction_comp_ancilla_state A _ _ _

def causalBase (p : LayerPlan D Y Z) (Q : Finset Ω) : Finset Ω := p.serialized.causalBase Q

theorem causalBase_subset (p : LayerPlan D Y Z) (hQ : Q ⊆ Z) : p.causalBase Q ⊆ Y :=
  p.serialized.causalBase_subset (hQ.trans p.target_available)

def causalChannel (p : LayerPlan D Y Z) (hQ : Q ⊆ Z) :
    QChannel (Basis H (p.causalBase Q)) (Basis H Q) :=
  p.serialized.causalChannel (hQ.trans p.target_available)

/-- The original layer's actual channel factors through the computed finite
input base on all operators, including states with no reference constraints. -/
theorem causal_factorization (p : LayerPlan D Y Z) (hQ : Q ⊆ Z)
    (X : Operator (Basis H Y)) :
    (restriction hQ).toLinearMap (p.channel.toLinearMap X) =
      (p.causalChannel hQ).toLinearMap ((restriction (p.causalBase_subset hQ)).toLinearMap X) := by
  change (restriction hQ).toLinearMap
    ((restriction p.target_available).toLinearMap (p.serialized.channel.toLinearMap X)) = _
  rw [restriction_comp]
  exact p.serialized.causal_factorization (hQ.trans p.target_available) X

theorem causal_factorization_ancilla (p : LayerPlan D Y Z) (hQ : Q ⊆ Z)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × Basis H Y)) :
    ((restriction hQ).ancilla A).toLinearMap ((p.channel.ancilla A).toLinearMap X) =
      ((p.causalChannel hQ).ancilla A).toLinearMap
        (((restriction (p.causalBase_subset hQ)).ancilla A).toLinearMap X) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (p.causal_factorization hQ (Matrix.bipartiteBlock X a b)) x) y

/-- One parallel layer contributes one support expansion, despite serialization. -/
theorem causalBase_subset_backward (p : LayerPlan D Y Z) (Q : Finset Ω) :
    (p.causalBase Q : Set Ω) ⊆ p.layer.backward Q :=
  LocalGate.serialized_layer_causalBase_subset p.layer p.gate p.support_eq
    p.pairwise p.source_subset p.inputs_available Q

/-- Actual chronological plans; intermediate regions are explicit finite sets. -/
inductive Sequence (D : LocalConstraints H W ι) : Finset Ω → Finset Ω → Type _
  | nil {Y : Finset Ω} (hY : Y ⊆ W) : Sequence D Y Y
  | cons {Y Z T : Finset Ω} (head : LayerPlan D Y Z) (tail : Sequence D Z T) : Sequence D Y T

namespace Sequence

theorem source_subset {Y Z : Finset Ω} : Sequence D Y Z → Y ⊆ W
  | .nil hY => hY
  | .cons p _ => p.source_subset

theorem target_subset {Y Z : Finset Ω} : Sequence D Y Z → Z ⊆ W
  | .nil hY => hY
  | .cons _ t => t.target_subset

/-- Retain the parallel layers, not the flattened list of singleton gates. -/
def geometric {Y Z : Finset Ω} : Sequence D Y Z → Geometry.Circuit Ω
  | .nil _ => []
  | .cons p t => p.layer :: t.geometric

def channel {Y Z : Finset Ω} : Sequence D Y Z → QChannel (Basis H Y) (Basis H Z)
  | .nil _ => restriction (Finset.Subset.refl _)
  | .cons p t => t.channel.comp p.channel

def causalBase {Y Z : Finset Ω} : Sequence D Y Z → Finset Ω → Finset Ω
  | .nil _, Q => Q
  | .cons p t, Q => p.causalBase (t.causalBase Q)

theorem causalBase_subset (c : Sequence D Y Z) (hQ : Q ⊆ Z) : c.causalBase Q ⊆ Y := by
  induction c with
  | nil => exact hQ
  | cons p t ih => exact p.causalBase_subset (ih hQ)

def causalChannel {Y Z : Finset Ω} (c : Sequence D Y Z) {Q : Finset Ω} (hQ : Q ⊆ Z) :
    QChannel (Basis H (c.causalBase Q)) (Basis H Q) :=
  match c with
  | .nil _ => QChannel.id
  | .cons p t => (t.causalChannel hQ).comp (p.causalChannel (t.causalBase_subset hQ))

theorem causal_factorization (c : Sequence D Y Z) (hQ : Q ⊆ Z)
    (X : Operator (Basis H Y)) :
    (restriction hQ).toLinearMap (c.channel.toLinearMap X) =
      (c.causalChannel hQ).toLinearMap ((restriction (c.causalBase_subset hQ)).toLinearMap X) := by
  induction c with
  | nil hY =>
    change (restriction hQ).toLinearMap
      ((restriction (Finset.Subset.refl _)).toLinearMap X) = (restriction hQ).toLinearMap X
    rw [restriction_self]
  | cons p t ih =>
    change (restriction hQ).toLinearMap (t.channel.toLinearMap (p.channel.toLinearMap X)) =
      (t.causalChannel hQ).toLinearMap
        ((p.causalChannel (t.causalBase_subset hQ)).toLinearMap
          ((restriction (p.causalBase_subset (t.causalBase_subset hQ))).toLinearMap X))
    rw [ih hQ, p.causal_factorization]

theorem causal_factorization_ancilla (c : Sequence D Y Z) (hQ : Q ⊆ Z)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × Basis H Y)) :
    ((restriction hQ).ancilla A).toLinearMap ((c.channel.ancilla A).toLinearMap X) =
      ((c.causalChannel hQ).ancilla A).toLinearMap
        (((restriction (c.causalBase_subset hQ)).ancilla A).toLinearMap X) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (c.causal_factorization hQ (Matrix.bipartiteBlock X a b)) x) y

theorem realizes_ancilla (c : Sequence D Y Z) (A : Type*) [Fintype A] [DecidableEq A] :
    Realizes (D.witnessStatesWithAncilla A)
      ((restriction c.source_subset).ancilla A) ((restriction c.target_subset).ancilla A)
      (c.channel.ancilla A) := by
  induction c with
  | nil hY =>
    intro σ hσ
    simp only [channel, restriction_comp_ancilla_state]
  | cons p t ih =>
    intro σ hσ
    rw [channel, QChannel.mapState_ancilla_comp, p.realizes_ancilla A σ hσ]
    exact ih σ hσ

/-- Ancestors are bounded by the cone of the original parallel circuit. -/
theorem causalBase_subset_cone (c : Sequence D Y Z) (Q : Finset Ω) :
    (c.causalBase Q : Set Ω) ⊆ c.geometric.cone Q := by
  induction c with
  | nil => exact Set.Subset.refl _
  | cons p t ih =>
    exact (p.causalBase_subset_backward (t.causalBase Q)).trans (p.layer.backward_mono ih)

/-- Metric locality depends on the number of parallel layers. -/
theorem causalBase_near [PseudoMetricSpace Ω] (c : Sequence D Y Z) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ L ∈ c.geometric, L.SupportBound δ) {x : Ω} (hx : x ∈ c.causalBase Q) :
    ∃ y ∈ Q, dist x y ≤ (c.geometric.length : ℝ) * δ :=
  c.geometric.cone_near hδ hc (c.causalBase_subset_cone Q hx)

end Sequence
end LayerPlan
end ExtendibilityPaper.PatchCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.PatchCircuit.LayerPlan.channel,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.realizes_ancilla,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.causal_factorization,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.causal_factorization_ancilla,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.realizes_ancilla,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.causal_factorization,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.causal_factorization_ancilla,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.causalBase_subset_cone,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.causalBase_near] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
