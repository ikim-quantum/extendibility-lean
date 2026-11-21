import ExtendibilityPaper.Quantum.ImmersedSourceCircuit

/-!
# Compile an ordinary geometric circuit from branch provenance

Every source gate is identified with an admitted microscopic recipe on its
actual source branch. Those branches lie in the witness region, so all gate
inputs lie there. Intersecting intermediate regions with the witness region
therefore retains every layer transformation. The resulting quantum compiler
keeps the exact original geometric circuit and its parallel depth.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry

variable {X : Type*}

/-- Removing unused points outside a host preserves a gate transformation
when all inputs of that gate remain available. -/
theorem Gate.Transforms.inter_host {g : Gate X} {Y Z W : Set X}
    (h : g.Transforms Y Z) (hin : g.input ⊆ W) :
    g.Transforms (Y ∩ W) (Z ∩ W) := by
  refine ⟨fun x hx => ⟨h.1 hx, hin hx⟩, ?_, ?_⟩
  · intro x hx
    exact h.2.1 ⟨hx.1.1, hx.2⟩
  · intro x hx
    exact ⟨⟨(h.2.2 ⟨hx.1.1, hx.2⟩).1, hx.1.2⟩, hx.2⟩

theorem Layer.Transforms.inter_host {L : Layer X} {Y Z W : Set X}
    (h : L.Transforms Y Z) (hin : ∀ i, (L.gate i).input ⊆ W) :
    L.Transforms (Y ∩ W) (Z ∩ W) := by
  apply Gate.Transforms.inter_host h
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact hin i hi

end ExtendibilityPaper.Geometry

namespace ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily

open FiniteSystem Geometry.MicroRecipe

universe u v w

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R} {Γ : Set (Configuration E)} {ι : Type*}
variable (F : GeometricConfigurationFamily s data W r Γ ι)

/-- Every actual gate carries geometric recipe and ball-branch provenance. -/
def HasProvenance (C : Geometry.Circuit P) : Prop :=
  ∀ L ∈ C, ∀ i : Fin L.count, ∃ q : ι,
    (F.query q).branch.sourceGate (F.configuration q).toGate = L.gate i

omit [CompactSpace P] in
theorem HasProvenance.input_subset {C : Geometry.Circuit P}
    (hp : F.HasProvenance C) {L : Geometry.Layer P} (hL : L ∈ C) (i : Fin L.count) :
    (L.gate i).input ⊆ W := by
  obtain ⟨q, hq⟩ := hp L hL i
  rw [← hq]
  exact fun _ hx => (F.query q).patch_subset hx.1

namespace SourceLayerCircuit

omit [CompactSpace P] in
/-- Compile a geometric run after removing all unused intermediate points
outside the host. No intermediate-region choices are supplied by the caller. -/
theorem exists_ofTransforms_inter {C : Geometry.Circuit P} {Y Z : Set P}
    (hC : C.Transforms Y Z) (hp : F.HasProvenance C) :
    ∃ c : SourceLayerCircuit F (Y ∩ W) (Z ∩ W), c.geometric = C := by
  induction hC with
  | nil Y => exact ⟨.nil Set.inter_subset_right, rfl⟩
  | @cons L C Y V Z hL htail ih =>
    have hpL := fun i => hp L (by simp) i
    let query : Fin L.count → ι := fun i => (hpL i).choose
    have hgate : ∀ i, (F.query (query i)).branch.sourceGate
        (F.configuration (query i)).toGate = L.gate i :=
      fun i => (hpL i).choose_spec
    have hpC : F.HasProvenance C := fun K hK i => hp K (by simp [hK]) i
    obtain ⟨tail, htail⟩ := ih hpC
    let step : SourceLayerStep F (Y ∩ W) (V ∩ W) := {
      layer := L
      query := query
      gate_eq := hgate
      source_subset := Set.inter_subset_right
      target_subset := Set.inter_subset_right
      transforms := hL.inter_host (hp.input_subset F (by simp)) }
    refine ⟨.cons step tail, ?_⟩
    exact congrArg (L :: ·) htail

omit [CompactSpace P] in
/-- Endpoints already in the host remain literal, while every original layer
is retained. The construction depends only on geometry and provenance. -/
theorem exists_ofTransforms {C : Geometry.Circuit P} {Y Z : Set P}
    (hC : C.Transforms Y Z) (hp : F.HasProvenance C) (hY : Y ⊆ W) (hZ : Z ⊆ W) :
    ∃ c : SourceLayerCircuit F Y Z, c.geometric = C := by
  have hYW : Y ∩ W = Y := Set.inter_eq_left.mpr hY
  have hZW : Z ∩ W = Z := Set.inter_eq_left.mpr hZ
  have hc := exists_ofTransforms_inter F hC hp
  rw [hYW, hZW] at hc
  exact hc

/-- Choose the source-region implementation before any quantum state,
recovery choice, or spectator is supplied. -/
def ofTransforms {C : Geometry.Circuit P} {Y Z : Set P}
    (hC : C.Transforms Y Z) (hp : F.HasProvenance C) (hY : Y ⊆ W) (hZ : Z ⊆ W) :
    SourceLayerCircuit F Y Z :=
  (exists_ofTransforms F hC hp hY hZ).choose

omit [CompactSpace P] in
@[simp] theorem ofTransforms_geometric {C : Geometry.Circuit P} {Y Z : Set P}
    (hC : C.Transforms Y Z) (hp : F.HasProvenance C) (hY : Y ⊆ W) (hZ : Z ⊆ W) :
    (ofTransforms F hC hp hY hZ).geometric = C :=
  (exists_ofTransforms F hC hp hY hZ).choose_spec

theorem ofTransforms_finite_geometric {C : Geometry.Circuit P} {Y Z : Set P}
    (hC : C.Transforms Y Z) (hp : F.HasProvenance C) (hY : Y ⊆ W) (hZ : Z ⊆ W)
    (hr : r ≤ R) :
    ((ofTransforms F hC hp hY hZ).toFiniteCircuit hr).geometric = s.occurrenceCircuit C := by
  rw [toFiniteCircuit_geometric, ofTransforms_geometric]

/-- Actual admitted geometric extendibility realizes the ordinary source
circuit uniformly on all full ball-consistent witnesses and all spectators. -/
theorem exists_channel_ofTransforms {C : Geometry.Circuit P} {Y Z : Set P}
    (hC : C.Transforms Y Z) (hp : F.HasProvenance C) (hY : Y ⊆ W) (hZ : Z ⊆ W)
    (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ) :
    ∃ Φ : QChannel (s.RegionBasis Y) (s.RegionBasis Z),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((ImmersedConstraints.constraints s data W r hr).witnessStatesWithAncilla A)
          ((s.restriction hY).ancilla A) ((s.restriction hZ).ancilla A) (Φ.ancilla A) :=
  (ofTransforms F hC hp hY hZ).exists_channel hr hdata

end SourceLayerCircuit

end ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.Gate.Transforms.inter_host,
      ``ExtendibilityPaper.Geometry.Layer.Transforms.inter_host,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.exists_ofTransforms_inter,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.ofTransforms,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.ofTransforms_geometric,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.ofTransforms_finite_geometric,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.exists_channel_ofTransforms] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
