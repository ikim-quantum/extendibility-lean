import ExtendibilityPaper.Quantum.PatchCausalCircuit
import ExtendibilityPaper.Quantum.PatchCircuitLayer
import ExtendibilityPaper.Geometry.TameGrowthCausalSerialization

/-!
# Actual quantum ancestors lie in geometric backward cones

The active/inactive causal rule of a physical patch circuit is bounded by
the support-based geometric cone. Serializations of disjoint layers inherit
the simultaneous layer cone, so metric bounds use parallel depth.
-/

noncomputable section
namespace ExtendibilityPaper
open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z Q : Finset Ω} {ι : Type*} {D : LocalConstraints H W ι}

namespace PatchGeometry

def geometric (p : PatchGeometry D Y Z) : Geometry.Gate Ω where
  support := D.patch p.query
  input := p.input
  output := p.output
  input_subset := p.input_subset
  output_subset := p.output_subset

theorem causalBase_subset_backward (p : PatchGeometry D Y Z) (Q : Finset Ω) :
    (p.causalBase Q : Set Ω) ⊆ (Geometry.CausalSerialization.singleton p.geometric).backward Q := by
  rw [Geometry.CausalSerialization.backward_singleton]
  intro x hx
  by_cases hd : Disjoint Q (D.patch p.query)
  · rw [p.causalBase_of_disjoint hd] at hx
    exact Or.inl hx
  · rw [p.causalBase_of_not_disjoint hd] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inl (Finset.mem_sdiff.mp hx).1
    · obtain ⟨y, hyQ, hyP⟩ := Finset.not_disjoint_iff.mp hd
      exact Or.inr ⟨p.input_subset hx, y, hyP, hyQ⟩

end PatchGeometry

namespace PatchCircuit.Circuit

/-- The literal chronological geometric support/input/output gates of a circuit. -/
def geometric {Y Z : Finset Ω} : Circuit D Y Z → Geometry.Circuit Ω
  | .nil _ => []
  | .cons s t => Geometry.CausalSerialization.singleton s.geometry.geometric :: t.geometric

/-- The computed actual causal input is contained in its support-based cone.
No boundedness or recovery hypothesis is needed for this inclusion. -/
theorem causalBase_subset_cone (c : Circuit D Y Z) (Q : Finset Ω) :
    (c.causalBase Q : Set Ω) ⊆ c.geometric.cone Q := by
  induction c with
  | nil hY => exact Set.Subset.refl _
  | cons s t ih =>
    exact (s.geometry.causalBase_subset_backward (t.causalBase Q)).trans
      ((Geometry.CausalSerialization.singleton s.geometry.geometric).backward_mono ih)

theorem causalBase_subset_geometricBase (c : Circuit D Y Z) (hQ : Q ⊆ Z) :
    (c.causalBase Q : Set Ω) ⊆ c.geometric.causalBase Y Q := by
  intro x hx
  exact ⟨c.causalBase_subset hQ hx, c.causalBase_subset_cone Q hx⟩

end PatchCircuit.Circuit

namespace PatchCircuit.LocalGate

def geometric (g : LocalGate D) : Geometry.Gate Ω where
  support := g.support
  input := g.input
  output := g.output
  input_subset := g.input_subset
  output_subset := g.output_subset

/-- Serialization uses exactly the local gate supports in their original order. -/
theorem serialize_geometric (gs : List (LocalGate D))
    (hdis : gs.Pairwise (fun g k => Disjoint g.support k.support))
    (hY : Y ⊆ W) (hin : ∀ g ∈ gs, g.input ⊆ Y) :
    (serialize gs hdis hY hin).geometric =
      Geometry.CausalSerialization.serialize (gs.map geometric) := by
  induction gs generalizing Y with
  | nil => rfl
  | cons g gs ih =>
    simp only [serialize, Circuit.geometric, Geometry.CausalSerialization.serialize,
      List.map_cons]
    congr 1
    exact ih _ _ _

/-- The physical causal input of a serialized disjoint layer is contained
in the simultaneous support cone, rather than a gate-count enlargement. -/
theorem serialized_causalBase_subset (gs : List (LocalGate D))
    (hdis : gs.Pairwise (fun g k => Disjoint g.support k.support))
    (hY : Y ⊆ W) (hin : ∀ g ∈ gs, g.input ⊆ Y) (Q : Finset Ω) :
    ((serialize gs hdis hY hin).causalBase Q : Set Ω) ⊆
      Geometry.CausalSerialization.listBackward (gs.map geometric) Q := by
  have hd : (gs.map geometric).Pairwise
      (fun g k => Disjoint g.support k.support) := by
    rw [List.pairwise_map]
    exact hdis.imp (fun h => Finset.disjoint_coe.mpr h)
  have hh := (serialize gs hdis hY hin).causalBase_subset_cone Q
  rw [serialize_geometric, Geometry.CausalSerialization.cone_serialize _ hd] at hh
  exact hh

/-- An actual geometric layer matching the certified patches bounds their
physical serialized causal base by its one-step backwards cone. -/
theorem serialized_layer_causalBase_subset (L : Geometry.Layer Ω)
    (gate : Fin L.count → LocalGate D)
    (hsupport : ∀ i, ((gate i).support : Set Ω) = (L.gate i).support)
    (hdis : (List.ofFn gate).Pairwise (fun g k => Disjoint g.support k.support))
    (hY : Y ⊆ W) (hin : ∀ g ∈ List.ofFn gate, g.input ⊆ Y) (Q : Finset Ω) :
    ((serialize (List.ofFn gate) hdis hY hin).causalBase Q : Set Ω) ⊆ L.backward Q := by
  intro x hx
  have hh := serialized_causalBase_subset (List.ofFn gate) hdis hY hin Q hx
  rcases hh with hx | ⟨g, hg, hxg, hmeet⟩
  · exact Or.inl hx
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
    exact Or.inr ⟨i, by simpa only [geometric, hsupport i] using hxg,
      by simpa only [geometric, hsupport i] using hmeet⟩

end PatchCircuit.LocalGate
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.PatchGeometry.causalBase_subset_backward,
      ``ExtendibilityPaper.PatchCircuit.Circuit.causalBase_subset_cone,
      ``ExtendibilityPaper.PatchCircuit.LocalGate.serialize_geometric,
      ``ExtendibilityPaper.PatchCircuit.LocalGate.serialized_layer_causalBase_subset] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
