import ExtendibilityPaper.Quantum.PatchCausalLocal
import ExtendibilityPaper.Quantum.PatchCausalGeometry
import ExtendibilityPaper.Quantum.PatchLayer
import Lean.Util.CollectAxioms

/-!
# Geometric cone enclosures contain all active recovery references

Bounding the actual input causal base alone does not suffice for local
reconstruction: every active gate's full reference patch must also be
available. This module proves the stronger support statement and retains
one-step parallel-layer bounds after disjoint serialization.
-/
noncomputable section
namespace ExtendibilityPaper
open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
  {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
  {W Y Z Q V : Finset Ω} {ι : Type*} {D : LocalConstraints H W ι}

namespace PatchCircuit.Circuit

/-- Every active recovery query contributes its entire reference support to
the backwards geometric cone, not just the channel's input factors. -/
theorem allCausal_supports_subset_cone (c : Circuit D Y Z) (Q : Finset Ω) :
    c.AllCausal Q (fun i ↦ (D.patch i : Set Ω) ⊆ c.geometric.cone Q) := by
  induction c with
  | nil => trivial
  | cons s t ih =>
      change t.AllCausal Q (fun i ↦ (D.patch i : Set Ω) ⊆
          (Geometry.CausalSerialization.singleton s.geometry.geometric).backward (t.geometric.cone Q)) ∧ _
      refine ⟨AllCausal.mono t ih (fun i hi ↦ hi.trans
        ((Geometry.CausalSerialization.singleton s.geometry.geometric).subset_backward _)), ?_⟩
      intro hd x hx
      obtain ⟨y, hybase, hypatch⟩ := Finset.not_disjoint_iff.mp hd
      change x ∈ (Geometry.CausalSerialization.singleton s.geometry.geometric).backward
        (t.geometric.cone Q)
      rw [Geometry.CausalSerialization.backward_singleton]
      exact Or.inr ⟨hx, y, hypatch, t.causalBase_subset_cone Q hybase⟩

/-- Enclosing the geometric cone supplies every local-host containment needed
by active-only reconstruction. -/
theorem allCausal_supports_subset_host (c : Circuit D Y Z)
    (hcone : c.geometric.cone Q ⊆ (V : Set Ω)) :
    c.AllCausal Q (fun i ↦ D.patch i ⊆ V) :=
  AllCausal.mono c (c.allCausal_supports_subset_cone Q)
    (fun _ hi _ hx ↦ hcone (hi hx))

end PatchCircuit.Circuit

namespace PatchCircuit.LocalGate

/-- All active reference supports in a serialized disjoint layer lie in the
single simultaneous backwards cone. Serial gate count causes no enlargement. -/
theorem serialized_allCausal_supports_subset (gs : List (LocalGate D))
    (hdis : gs.Pairwise (fun g k ↦ Disjoint g.support k.support))
    (hY : Y ⊆ W) (hin : ∀ g ∈ gs, g.input ⊆ Y) (Q : Finset Ω) :
    (serialize gs hdis hY hin).AllCausal Q (fun i ↦ (D.patch i : Set Ω) ⊆
      Geometry.CausalSerialization.listBackward (gs.map geometric) Q) := by
  have hd : (gs.map geometric).Pairwise
      (fun g k ↦ Disjoint g.support k.support) := by
    rw [List.pairwise_map]
    exact hdis.imp (fun h ↦ Finset.disjoint_coe.mpr h)
  have hh := (serialize gs hdis hY hin).allCausal_supports_subset_cone Q
  rw [serialize_geometric, Geometry.CausalSerialization.cone_serialize _ hd] at hh
  exact hh

/-- Matching the serialized patches to a real parallel layer bounds all of
its active reference supports by that layer's one-step geometric cone. -/
theorem serialized_layer_allCausal_supports_subset (L : Geometry.Layer Ω)
    (gate : Fin L.count → LocalGate D)
    (hsupport : ∀ i, ((gate i).support : Set Ω) = (L.gate i).support)
    (hdis : (List.ofFn gate).Pairwise (fun g k ↦ Disjoint g.support k.support))
    (hY : Y ⊆ W) (hin : ∀ g ∈ List.ofFn gate, g.input ⊆ Y) (Q : Finset Ω) :
    (serialize (List.ofFn gate) hdis hY hin).AllCausal Q
      (fun i ↦ (D.patch i : Set Ω) ⊆ L.backward Q) := by
  apply Circuit.AllCausal.mono _ (serialized_allCausal_supports_subset _ hdis hY hin Q)
  intro i hi x hx
  rcases hi hx with hx | ⟨g, hg, hxg, hmeet⟩
  · exact Or.inl hx
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hk
    exact Or.inr ⟨j, by simpa only [geometric, hsupport j] using hxg,
      by simpa only [geometric, hsupport j] using hmeet⟩

end PatchCircuit.LocalGate

namespace PatchCircuit.LayerPlan

/-- The actual deterministic layer channel retains the stronger support
bound needed to compare it with one locally supplied data-ball state. -/
theorem allCausal_supports_subset_backward (p : LayerPlan D Y Z) (Q : Finset Ω) :
    p.serialized.AllCausal Q (fun i ↦ (D.patch i : Set Ω) ⊆ p.layer.backward Q) :=
  LocalGate.serialized_layer_allCausal_supports_subset p.layer p.gate p.support_eq
    p.pairwise p.source_subset p.inputs_available Q

theorem allCausal_supports_subset_host (p : LayerPlan D Y Z)
    (hcone : p.layer.backward Q ⊆ (V : Set Ω)) :
    p.serialized.AllCausal Q (fun i ↦ D.patch i ⊆ V) :=
  Circuit.AllCausal.mono p.serialized (p.allCausal_supports_subset_backward Q)
    (fun _ hi _ hx ↦ hcone (hi hx))

namespace Sequence

/-- The active queries of the original chronological sequence, computed using
the actual finite causal bases between its parallel layers. -/
def AllCausal : {Y Z : Finset Ω} → Sequence D Y Z → Finset Ω → (ι → Prop) → Prop
  | _, _, .nil _, _, _ => True
  | _, _, .cons p t, Q, P =>
      t.AllCausal Q P ∧ p.serialized.AllCausal (t.causalBase Q) P

theorem AllCausal.mono (c : Sequence D Y Z) {P P' : ι → Prop}
    (h : c.AllCausal Q P) (hPP' : ∀ i, P i → P' i) : c.AllCausal Q P' := by
  induction c with
  | nil => trivial
  | cons p t ih => exact ⟨ih h.1, Circuit.AllCausal.mono _ h.2 hPP'⟩

/-- The original parallel cone contains every active full reference support.
The number of serialized gates does not enter this bound. -/
theorem allCausal_supports_subset_cone (c : Sequence D Y Z) (Q : Finset Ω) :
    c.AllCausal Q (fun i ↦ (D.patch i : Set Ω) ⊆ c.geometric.cone Q) := by
  induction c with
  | nil => trivial
  | cons p t ih =>
      refine ⟨AllCausal.mono t ih (fun _ hi ↦ hi.trans (p.layer.subset_backward _)), ?_⟩
      exact Circuit.AllCausal.mono p.serialized
        (p.allCausal_supports_subset_backward (t.causalBase Q))
        (fun _ hi ↦ hi.trans (p.layer.backward_mono (t.causalBase_subset_cone Q)))

/-- A finite host enclosing the parallel cone contains all recovery references
needed for local simulation of the actual sequence channel. -/
theorem allCausal_supports_subset_host (c : Sequence D Y Z)
    (hcone : c.geometric.cone Q ⊆ (V : Set Ω)) :
    c.AllCausal Q (fun i ↦ D.patch i ⊆ V) :=
  AllCausal.mono c (c.allCausal_supports_subset_cone Q)
    (fun _ hi _ hx ↦ hcone (hi hx))

/-- The computed finite base is hosted locally whenever the target and every
active reference support are hosted locally. -/
theorem causalBase_subset_host (c : Sequence D Y Z) (hQV : Q ⊆ V)
    (hactive : c.AllCausal Q (fun i ↦ D.patch i ⊆ V)) : c.causalBase Q ⊆ V := by
  induction c with
  | nil => exact hQV
  | cons p t ih => exact p.serialized.causalBase_subset_host (ih hactive.1) hactive.2

/-- Only causally active reference patches must agree with the local state. -/
def MatchesCausal (c : Sequence D Y Z) (Q : Finset Ω) (σ : QState (Basis H V)) : Prop :=
  c.AllCausal Q (fun i ↦ ∃ hp : D.patch i ⊆ V, restrictState hp σ = D.reference i)

theorem MatchesCausal.supports (c : Sequence D Y Z) {σ : QState (Basis H V)}
    (h : c.MatchesCausal Q σ) : c.AllCausal Q (fun i ↦ D.patch i ⊆ V) :=
  AllCausal.mono c h (fun _ hi ↦ hi.choose)

/-- The actual parallel sequence's localized channel reconstructs a supplied
local state. The full source and the intermediate regions need not lie in its
host; only the causally active patches require reference agreement. -/
theorem causal_reconstruct (c : Sequence D Y Z) (hQZ : Q ⊆ Z)
    (σ : QState (Basis H V)) (hQV : Q ⊆ V) (hlocal : c.MatchesCausal Q σ) :
    (c.causalChannel hQZ).mapState
      (restrictState (c.causalBase_subset_host hQV (MatchesCausal.supports c hlocal)) σ) =
      restrictState hQV σ := by
  induction c with
  | nil => exact QChannel.mapState_id _
  | cons p t ih =>
      have htail : t.MatchesCausal Q σ := hlocal.1
      have hbaseV := t.causalBase_subset_host hQV (MatchesCausal.supports t htail)
      have hhead : p.serialized.MatchesCausal (t.causalBase Q) σ := hlocal.2
      change (t.causalChannel hQZ).mapState
        ((p.serialized.causalChannel ((t.causalBase_subset hQZ).trans p.target_available)).mapState
          (restrictState _ σ)) = _
      rw [p.serialized.causal_reconstruct ((t.causalBase_subset hQZ).trans p.target_available)
        σ hbaseV hhead]
      exact ih hQZ htail

end Sequence
end PatchCircuit.LayerPlan
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.PatchCircuit.Circuit.allCausal_supports_subset_cone,
      ``ExtendibilityPaper.PatchCircuit.Circuit.allCausal_supports_subset_host,
      ``ExtendibilityPaper.PatchCircuit.LocalGate.serialized_allCausal_supports_subset,
      ``ExtendibilityPaper.PatchCircuit.LocalGate.serialized_layer_allCausal_supports_subset,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.allCausal_supports_subset_backward,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.AllCausal.mono,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.allCausal_supports_subset_cone,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.allCausal_supports_subset_host,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.causalBase_subset_host,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.causal_reconstruct] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
