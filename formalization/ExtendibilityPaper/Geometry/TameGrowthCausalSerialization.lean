import ExtendibilityPaper.Geometry.TameGrowthCircuit
import Mathlib.Data.List.OfFn
import Lean.Util.CollectAxioms

/-!
# Serializing disjoint gates preserves the parallel causal cone

A backwards cone can acquire material from a gate only when its support meets
the requested readout. Material acquired from one gate cannot activate another
disjoint gate. Consequently serializing every parallel layer preserves the
cone exactly, and the metric bound uses parallel depth rather than gate count.
-/

noncomputable section
namespace ExtendibilityPaper.Geometry.CausalSerialization

variable {X : Type*}

def singleton (g : Gate X) : Layer X where
  count := 1
  gate := fun _ => g
  disjoint := by
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim

theorem backward_singleton (g : Gate X) (S : Set X) :
    (singleton g).backward S = S ∪ {x | x ∈ g.support ∧ (g.support ∩ S).Nonempty} := by
  ext x
  simp only [Layer.backward, singleton, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (hx | ⟨i, hx, hs⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨hx, hs⟩
  · rintro (hx | ⟨hx, hs⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨0, hx, hs⟩

/-- The simultaneous cone of a list of supports, before imposing disjointness. -/
def listBackward (gs : List (Gate X)) (S : Set X) : Set X :=
  S ∪ {x | ∃ g ∈ gs, x ∈ g.support ∧ (g.support ∩ S).Nonempty}

/-- A gate disjoint from the tail cannot be activated by material added by the tail. -/
theorem no_new_activation (g : Gate X) (gs : List (Gate X)) (S : Set X)
    (hdis : ∀ k ∈ gs, Disjoint g.support k.support) :
    (g.support ∩ listBackward gs S).Nonempty ↔ (g.support ∩ S).Nonempty := by
  constructor
  · rintro ⟨x, hx, hs⟩
    rcases hs with hs | ⟨k, hk, hxk, _⟩
    · exact ⟨x, hx, hs⟩
    · exact (Set.disjoint_left.mp (hdis k hk) hx hxk).elim
  · rintro ⟨x, hx, hs⟩
    exact ⟨x, hx, Or.inl hs⟩

theorem backward_list_cons (g : Gate X) (gs : List (Gate X)) (S : Set X)
    (hdis : ∀ k ∈ gs, Disjoint g.support k.support) :
    (singleton g).backward (listBackward gs S) = listBackward (g :: gs) S := by
  rw [backward_singleton, no_new_activation g gs S hdis]
  ext x
  constructor
  · rintro ((hx | ⟨k, hk, hxk, hmeet⟩) | ⟨hxg, hmeet⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hxk, hmeet⟩
    · exact Or.inr ⟨g, List.mem_cons_self, hxg, hmeet⟩
  · rintro (hx | ⟨k, hk, hxk, hmeet⟩)
    · exact Or.inl (Or.inl hx)
    · rcases List.mem_cons.mp hk with he | hk
      · subst k
        exact Or.inr ⟨hxk, hmeet⟩
      · exact Or.inl (Or.inr ⟨k, hk, hxk, hmeet⟩)

def serialize (gs : List (Gate X)) : Circuit X := gs.map singleton

theorem cone_serialize (gs : List (Gate X))
    (hdis : gs.Pairwise (fun g k => Disjoint g.support k.support)) (S : Set X) :
    (serialize gs).cone S = listBackward gs S := by
  induction gs with
  | nil => ext x; simp [serialize, Circuit.cone, listBackward]
  | cons g gs ih =>
    have hd := List.pairwise_cons.mp hdis
    change (singleton g).backward ((serialize gs).cone S) = _
    rw [ih hd.2, backward_list_cons g gs S hd.1]

/-- Ascending-index serial execution of one finite parallel layer. -/
def serializeLayer (L : Layer X) : Circuit X := serialize (List.ofFn L.gate)

theorem cone_serializeLayer (L : Layer X) (S : Set X) :
    (serializeLayer L).cone S = L.backward S := by
  have hd : (List.ofFn L.gate).Pairwise (fun g k => Disjoint g.support k.support) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact L.disjoint (ne_of_lt hij)
  rw [serializeLayer, cone_serialize _ hd]
  ext x
  simp only [listBackward, Layer.backward, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (hx | ⟨g, hg, hxg, hmeet⟩)
    · exact Or.inl hx
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
      exact Or.inr ⟨i, hxg, hmeet⟩
  · rintro (hx | ⟨i, hxg, hmeet⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨L.gate i, List.mem_ofFn.mpr ⟨i, rfl⟩, hxg, hmeet⟩

/-- Flatten all parallel layers into their singleton-gate serializations. -/
def serializeCircuit (C : Circuit X) : Circuit X := C.flatMap serializeLayer

theorem cone_serializeCircuit (C : Circuit X) (S : Set X) :
    (serializeCircuit C).cone S = C.cone S := by
  induction C with
  | nil => rfl
  | cons L C ih =>
    change (serializeLayer L ++ serializeCircuit C).cone S = L.backward (Circuit.cone C S)
    rw [Circuit.cone_append, ih, cone_serializeLayer]

theorem causalBase_serializeCircuit (C : Circuit X) (initial output : Set X) :
    (serializeCircuit C).causalBase initial output = C.causalBase initial output := by
  simp only [Circuit.causalBase, cone_serializeCircuit]

section Metric
variable [PseudoMetricSpace X]

/-- The bound is proportional to original parallel depth, irrespective of
how many disjoint gates appear in each layer. -/
theorem serialized_cone_near (C : Circuit X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ L ∈ C, L.SupportBound δ) {S : Set X} {x : X}
    (hx : x ∈ (serializeCircuit C).cone S) :
    ∃ y ∈ S, dist x y ≤ (C.length : ℝ) * δ := by
  rw [cone_serializeCircuit] at hx
  exact C.cone_near hδ hC hx

theorem serialized_cone_ball_diameter (C : Circuit X) {r : ℝ} (hr : 0 ≤ r)
    (hC : ∀ L ∈ C, L.SupportBound (2*r)) {S : Set X} {p : X}
    (hS : S ⊆ Metric.closedBall p r) {x y : X}
    (hx : x ∈ (serializeCircuit C).cone S) (hy : y ∈ (serializeCircuit C).cone S) :
    dist x y ≤ 2 * (2 * (C.length : ℝ) + 1) * r := by
  rw [cone_serializeCircuit] at hx hy
  exact C.cone_ball_diameter_bound hr hC hS hx hy

end Metric
end ExtendibilityPaper.Geometry.CausalSerialization

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.CausalSerialization.no_new_activation,
      ``ExtendibilityPaper.Geometry.CausalSerialization.cone_serializeLayer,
      ``ExtendibilityPaper.Geometry.CausalSerialization.cone_serializeCircuit,
      ``ExtendibilityPaper.Geometry.CausalSerialization.serialized_cone_ball_diameter] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
