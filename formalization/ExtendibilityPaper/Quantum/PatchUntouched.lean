import ExtendibilityPaper.Quantum.PatchLayer

/-!
# Untouched readouts of the actual patch-circuit channels

Disjointness from every gate support implies literal partial-trace identity
on every operator. No reference consistency or positive witness is used.
The deterministic serialization and final partial traces are retained.
-/

noncomputable section
namespace ExtendibilityPaper.PatchCircuit
open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z Q : Finset Ω} {ι : Type*} {D : LocalConstraints H W ι}

namespace Circuit

theorem untouched_source_subset (c : Circuit D Y Z) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set Ω) (L.gate i).support) : Q ⊆ Y := by
  induction c with
  | nil => exact hQZ
  | cons p t ih =>
    have htail : ∀ L ∈ t.geometric, ∀ i, Disjoint (Q : Set Ω) (L.gate i).support :=
      fun L hL i => hdis L (List.mem_cons_of_mem _ hL) i
    have hhead := hdis _ List.mem_cons_self ⟨0, Nat.zero_lt_one⟩
    exact (p.geometry.causalInactiveBase_subset_exterior (ih hQZ htail)
      (Finset.disjoint_coe.mp hhead)).trans Finset.sdiff_subset

theorem readout_untouched (c : Circuit D Y Z) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set Ω) (L.gate i).support)
    (X : Operator (Basis H Y)) :
    (restriction hQZ).toLinearMap (c.channel.toLinearMap X) =
      (restriction hQY).toLinearMap X := by
  induction c with
  | nil =>
    change (restriction hQZ).toLinearMap
      ((restriction (Finset.Subset.refl _)).toLinearMap X) = _
    rw [restriction_self]
  | cons p t ih =>
    have htail : ∀ L ∈ t.geometric, ∀ i, Disjoint (Q : Set Ω) (L.gate i).support :=
      fun L hL i => hdis L (List.mem_cons_of_mem _ hL) i
    have hmid := t.untouched_source_subset hQZ htail
    have hhead := hdis _ List.mem_cons_self ⟨0, Nat.zero_lt_one⟩
    change (restriction hQZ).toLinearMap
      (t.channel.toLinearMap ((p.geometry.channel p.recovery).toLinearMap X)) = _
    rw [ih hmid hQZ htail]
    exact p.geometry.causalInactive_factorization p.recovery hmid
      (Finset.disjoint_coe.mp hhead) X

theorem readout_untouched_ancilla (c : Circuit D Y Z) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set Ω) (L.gate i).support)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × Basis H Y)) :
    ((restriction hQZ).ancilla A).toLinearMap ((c.channel.ancilla A).toLinearMap X) =
      ((restriction hQY).ancilla A).toLinearMap X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (c.readout_untouched hQY hQZ hdis (Matrix.bipartiteBlock X a b)) x) y

end Circuit

namespace LayerPlan

theorem serialized_untouched (p : LayerPlan D Y Z)
    (hdis : ∀ i, Disjoint (Q : Set Ω) (p.layer.gate i).support) :
    ∀ L ∈ p.serialized.geometric, ∀ i, Disjoint (Q : Set Ω) (L.gate i).support := by
  rw [serialized, LocalGate.serialize_geometric]
  intro L hL i
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hL
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hk
  change Disjoint (Q : Set Ω) ((p.gate j).support : Set Ω)
  rw [p.support_eq]
  exact hdis j

theorem untouched_source_subset (p : LayerPlan D Y Z) (hQZ : Q ⊆ Z)
    (hdis : ∀ i, Disjoint (Q : Set Ω) (p.layer.gate i).support) : Q ⊆ Y :=
  p.serialized.untouched_source_subset (hQZ.trans p.target_available) (p.serialized_untouched hdis)

theorem readout_untouched (p : LayerPlan D Y Z) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ i, Disjoint (Q : Set Ω) (p.layer.gate i).support)
    (X : Operator (Basis H Y)) :
    (restriction hQZ).toLinearMap (p.channel.toLinearMap X) =
      (restriction hQY).toLinearMap X := by
  change (restriction hQZ).toLinearMap
    ((restriction p.target_available).toLinearMap (p.serialized.channel.toLinearMap X)) = _
  rw [restriction_comp]
  exact p.serialized.readout_untouched hQY (hQZ.trans p.target_available)
    (p.serialized_untouched hdis) X

namespace Sequence

theorem untouched_source_subset (c : Sequence D Y Z) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set Ω) (L.gate i).support) : Q ⊆ Y := by
  induction c with
  | nil => exact hQZ
  | cons p t ih =>
    exact p.untouched_source_subset
      (ih hQZ (fun L hL i => hdis L (List.mem_cons_of_mem _ hL) i))
      (hdis _ List.mem_cons_self)

theorem readout_untouched (c : Sequence D Y Z) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set Ω) (L.gate i).support)
    (X : Operator (Basis H Y)) :
    (restriction hQZ).toLinearMap (c.channel.toLinearMap X) =
      (restriction hQY).toLinearMap X := by
  induction c with
  | nil =>
    change (restriction hQZ).toLinearMap
      ((restriction (Finset.Subset.refl _)).toLinearMap X) = _
    rw [restriction_self]
  | cons p t ih =>
    have htail : ∀ L ∈ t.geometric, ∀ i, Disjoint (Q : Set Ω) (L.gate i).support :=
      fun L hL i => hdis L (List.mem_cons_of_mem _ hL) i
    have hmid := t.untouched_source_subset hQZ htail
    change (restriction hQZ).toLinearMap (t.channel.toLinearMap (p.channel.toLinearMap X)) = _
    rw [ih hmid hQZ htail]
    exact p.readout_untouched hQY hmid (hdis _ List.mem_cons_self) X

theorem readout_untouched_linearMap (c : Sequence D Y Z) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set Ω) (L.gate i).support) :
    (restriction hQZ).toLinearMap.comp c.channel.toLinearMap = (restriction hQY).toLinearMap := by
  apply LinearMap.ext
  intro X
  exact c.readout_untouched hQY hQZ hdis X

theorem readout_untouched_ancilla (c : Sequence D Y Z) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set Ω) (L.gate i).support)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × Basis H Y)) :
    ((restriction hQZ).ancilla A).toLinearMap ((c.channel.ancilla A).toLinearMap X) =
      ((restriction hQY).ancilla A).toLinearMap X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (c.readout_untouched hQY hQZ hdis (Matrix.bipartiteBlock X a b)) x) y

theorem readout_untouched_ancilla_state (c : Sequence D Y Z) (hQY : Q ⊆ Y) (hQZ : Q ⊆ Z)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint (Q : Set Ω) (L.gate i).support)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × Basis H Y)) :
    ((restriction hQZ).ancilla A).mapState ((c.channel.ancilla A).mapState ρ) =
      ((restriction hQY).ancilla A).mapState ρ :=
  QState.ext (c.readout_untouched_ancilla hQY hQZ hdis A ρ.val)

end Sequence
end LayerPlan
end ExtendibilityPaper.PatchCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.PatchCircuit.Circuit.readout_untouched,
      ``ExtendibilityPaper.PatchCircuit.Circuit.readout_untouched_ancilla,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.serialized_untouched,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.readout_untouched,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.readout_untouched,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.readout_untouched_ancilla_state] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
