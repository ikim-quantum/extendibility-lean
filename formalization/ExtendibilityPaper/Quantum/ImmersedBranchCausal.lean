import ExtendibilityPaper.Quantum.ImmersedBranchCircuit

/-!
# Causal readouts and physical locality on immersed branches

The actual branch circuit channel factors through its computed input base
on all operators, independently of any reference constraints. The same
identity holds beside every finite spectator. Ball containment of each
physical support bounds the physical distance travelled through each
parallel layer, without identifying distinct source occurrences or assuming
that their physical positions are injective.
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
variable {F : ConfigurationFamily s data W r Λ ι} {Y Z Q : Finset s.Occurrence}

/-- The physical label-position of an occurrence; different occurrences can
have the same value. -/
def occurrencePosition (s : Source H P) (i : s.Occurrence) : E := H.position i.val.1

omit [ProperSpace E] [CompactSpace P] in
@[simp] theorem occurrencePosition_eq_map (i : s.Occurrence) :
    occurrencePosition s i = s.map i.val.2 := i.property.symm

namespace LayerStep

/-- Every selected branch support is still in its original physical ball. -/
theorem support_position_mem_ball (p : LayerStep F Y Z) (i : Fin p.layer.count)
    {x : s.Occurrence} (hx : x ∈ (p.layer.gate i).support) :
    occurrencePosition s x ∈ Metric.ball (F.query (p.query i)).center r := by
  have hxp : x ∈ F.patch (p.query i) := by
    simpa only [← p.support_eq i, Finset.mem_coe] using hx
  have hlabel := ((F.query (p.query i)).branch.mem_pullSites
    (F.configuration (p.query i)).support x).mp hxp |>.2
  exact (H.mem_regionSites _ _ _).mp (F.enclosed (p.query i) hlabel)

/-- Radius-r admitted balls bound physical support diameter by 2r, even
when the ambient source has self-overlaps. -/
theorem physical_supportBound (p : LayerStep F Y Z) (i : Fin p.layer.count)
    (x : s.Occurrence) (hx : x ∈ (p.layer.gate i).support)
    (y : s.Occurrence) (hy : y ∈ (p.layer.gate i).support) :
    dist (occurrencePosition s x) (occurrencePosition s y) ≤ 2 * r := by
  have hx' := p.support_position_mem_ball i hx
  have hy' := p.support_position_mem_ball i hy
  have ht := dist_triangle (occurrencePosition s x) (F.query (p.query i)).center
    (occurrencePosition s y)
  rw [dist_comm (F.query (p.query i)).center] at ht
  change dist (occurrencePosition s x) (F.query (p.query i)).center < r at hx'
  change dist (occurrencePosition s y) (F.query (p.query i)).center < r at hy'
  linarith

end LayerStep

namespace LayerCircuit

/-- Input factors that can influence the requested output factors. -/
def causalBase (c : LayerCircuit F Y Z) (hr : r ≤ R) (hdata : data.IsExtendible Λ)
    (Q : Finset s.Occurrence) : Finset s.Occurrence := (c.toPlan hr hdata).causalBase Q

theorem causalBase_subset (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQ : Q ⊆ Z) : c.causalBase hr hdata Q ⊆ Y :=
  (c.toPlan hr hdata).causalBase_subset hQ

/-- The actual channel for the causal readout, selected without a spectator. -/
def causalChannel (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQ : Q ⊆ Z) :
    QChannel (Basis s.localBasis (c.causalBase hr hdata Q)) (Basis s.localBasis Q) :=
  (c.toPlan hr hdata).causalChannel hQ

/-- Exact causal factorization of the actual circuit on every operator. -/
theorem causal_factorization (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQ : Q ⊆ Z) (X : Operator (Basis s.localBasis Y)) :
    (restriction (H := s.localBasis) hQ).toLinearMap ((c.channel hr hdata).toLinearMap X) =
      (c.causalChannel hr hdata hQ).toLinearMap
        ((restriction (H := s.localBasis) (c.causalBase_subset hr hdata hQ)).toLinearMap X) :=
  (c.toPlan hr hdata).causal_factorization hQ X

/-- Causal factorization retains every spectator coherence and needs no
reference-state or consistency premise on the operator. -/
theorem causal_factorization_ancilla (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQ : Q ⊆ Z)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × Basis s.localBasis Y)) :
    ((restriction (H := s.localBasis) hQ).ancilla A).toLinearMap
        (((c.channel hr hdata).ancilla A).toLinearMap X) =
      ((c.causalChannel hr hdata hQ).ancilla A).toLinearMap
        (((restriction (H := s.localBasis) (c.causalBase_subset hr hdata hQ)).ancilla A).toLinearMap X) :=
  (c.toPlan hr hdata).causal_factorization_ancilla hQ A X

theorem causal_factorization_state (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQ : Q ⊆ Z) (ρ : QState (Basis s.localBasis Y)) :
    (restriction (H := s.localBasis) hQ).mapState ((c.channel hr hdata).mapState ρ) =
      (c.causalChannel hr hdata hQ).mapState
        ((restriction (H := s.localBasis) (c.causalBase_subset hr hdata hQ)).mapState ρ) :=
  QState.ext (c.causal_factorization hr hdata hQ ρ.val)

theorem causal_factorization_ancilla_state (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hQ : Q ⊆ Z)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × Basis s.localBasis Y)) :
    ((restriction (H := s.localBasis) hQ).ancilla A).mapState
        (((c.channel hr hdata).ancilla A).mapState ρ) =
      ((c.causalChannel hr hdata hQ).ancilla A).mapState
        (((restriction (H := s.localBasis) (c.causalBase_subset hr hdata hQ)).ancilla A).mapState ρ) :=
  QState.ext (c.causal_factorization_ancilla hr hdata hQ A ρ.val)

theorem causalBase_subset_cone (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (Q : Finset s.Occurrence) :
    (c.causalBase hr hdata Q : Set s.Occurrence) ⊆ c.geometric.cone Q := by
  simpa only [toPlan_geometric, causalBase] using
    (c.toPlan hr hdata).causalBase_subset_cone Q

theorem geometric_physicalSupportBound (c : LayerCircuit F Y Z) :
    ∀ L ∈ c.geometric, ∀ i, ∀ x ∈ (L.gate i).support, ∀ y ∈ (L.gate i).support,
      dist (occurrencePosition s x) (occurrencePosition s y) ≤ 2 * r := by
  induction c with
  | nil => simp [geometric]
  | cons p t ih =>
    intro L hL
    rcases List.mem_cons.mp hL with hL | hL
    · subst L
      exact p.physical_supportBound
    · exact ih L hL

/-- The physical distance bound counts parallel layers. It uses only the
physical label positions, so distinct immersed sheets remain distinct factors. -/
theorem causalBase_near_physical (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hr0 : 0 ≤ r) (Q : Finset s.Occurrence)
    {x : s.Occurrence} (hx : x ∈ c.causalBase hr hdata Q) :
    ∃ y ∈ Q, dist (occurrencePosition s x) (occurrencePosition s y) ≤
      (c.geometric.length : ℝ) * (2 * r) := by
  let : PseudoMetricSpace s.Occurrence :=
    PseudoMetricSpace.induced (occurrencePosition s) inferInstance
  have hbound : ∀ L ∈ c.geometric, L.SupportBound (2 * r) :=
    c.geometric_physicalSupportBound
  exact c.geometric.cone_near (by positivity) hbound
    (c.causalBase_subset_cone hr hdata Q hx)

theorem causalBase_near_sourceImage (c : LayerCircuit F Y Z) (hr : r ≤ R)
    (hdata : data.IsExtendible Λ) (hr0 : 0 ≤ r) (Q : Finset s.Occurrence)
    {x : s.Occurrence} (hx : x ∈ c.causalBase hr hdata Q) :
    ∃ y ∈ Q, dist (s.map x.val.2) (s.map y.val.2) ≤
      (c.geometric.length : ℝ) * (2 * r) := by
  simpa only [occurrencePosition_eq_map] using c.causalBase_near_physical hr hdata hr0 Q hx

end LayerCircuit
end ExtendibilityPaper.ImmersedBranchCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerStep.physical_supportBound,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalChannel,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causal_factorization,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causal_factorization_ancilla,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causal_factorization_ancilla_state,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalBase_subset_cone,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalBase_near_physical,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalBase_near_sourceImage] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
