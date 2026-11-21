import ExtendibilityPaper.Quantum.ImmersedRoundCausalWitness
import ExtendibilityPaper.Quantum.RoundBallEmbedding

/-!
# Constructing round causal covers from actual branch geometry

A single admitted source ball supplies the ambient branch. Containment of
the completed physical round ball constructs its source embedding, and the
literal branch-specific open and closed ball regions supply the witness
and visible regions. No state equality or embedding certificate is assumed.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit

open Geometry ImmersedConstraints

universe u v
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {P : Type v} [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set (Ambient d)} {R r : ℝ}
variable {data : BallDataOn H U R} {W : Set P}
variable {Λ : Set (FiniteLocalAxioms.Configuration H.Site)} {ι : Type*}
variable {F : ConfigurationFamily s data W r Λ ι} {Y Z : Finset s.Occurrence}

omit [NeZero d] in
/-- A branch containing the full cone also contains its actual finite
input base. A physical norm bound puts that base in its closed round ball. -/
theorem causalBase_subset_branch_closedBall (c : LayerCircuit F Y Z)
    (hrR : r ≤ R) (hfinite : data.IsExtendible Λ) (Q : Finset s.Occurrence)
    {branchCenter : Ambient d} {q : ℝ} (b : BallSection s branchCenter q)
    (hcone : c.geometric.cone Q ⊆ (s.regionSites b.patch : Set s.Occurrence))
    (roundCenter : Ambient d) (S : ℝ)
    (hbound : ∀ x ∈ c.causalBase hrR hfinite Q, ‖s.map x.val.2-roundCenter‖ ≤ S) :
    c.causalBase hrR hfinite Q ⊆
      s.regionSites (b.patch ∩ s.map ⁻¹' closedBall roundCenter S) := by
  intro x hx
  apply (s.mem_regionSites _ x).mpr
  refine ⟨(s.mem_regionSites b.patch x).mp
    (hcone (c.causalBase_subset_cone hrR hfinite Q hx)),?_⟩
  exact Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hbound x hx)

namespace RoundCausalCover

/-- Construct the actual round comparison directly from one admitted ball
branch and literal physical containment data. -/
def ofBranchGeometry (c : LayerCircuit F Y Z)
    (hrpos : 0 < r) (hrR : r ≤ R) (hfinite : data.IsExtendible Λ)
    (Winput : Set P) (Q : Finset s.Occurrence)
    {branchCenter : Ambient d} {q : ℝ} (b : BallSection s branchCenter q)
    (hq : q ≤ R) (hadmitted : ball branchCenter R ⊆ U)
    (hcone : c.geometric.cone Q ⊆ (s.regionSites b.patch : Set s.Occurrence))
    (roundCenter : Ambient d) (S : ℝ) (hS : r ≤ S)
    (hball : closedBall roundCenter (S+3*r) ⊆ ball branchCenter q)
    (hinput : b.patch ∩ s.map ⁻¹' ball roundCenter (S+2*r) ⊆ Winput)
    (hbase : c.causalBase hrR hfinite Q ⊆
      s.regionSites (b.patch ∩ s.map ⁻¹' closedBall roundCenter S))
    (hbuffer : ∀ x ∈ ball roundCenter (S+2*r), ball x R ⊆ U) :
    RoundCausalCover c hrpos hrR hfinite Winput Q where
  branchCenter := branchCenter
  branchRadius := q
  branch := b
  branchRadius_le := hq
  branch_admitted := hadmitted
  cone_subset := hcone
  roundCenter := roundCenter
  visibleRadius := S
  radius_ge := hS
  embedding := b.roundBallEmbedding roundCenter S r hrpos hS hball
  isEmbedding := b.isEmbedding_roundBallEmbedding roundCenter S r hrpos hS hball
  witness_subset_input := by
    rw [b.roundBallEmbedding_witness_image roundCenter S r hrpos hS hball]
    exact hinput
  witness_subset_branch := by
    rw [b.roundBallEmbedding_witness_image roundCenter S r hrpos hS hball]
    exact inter_subset_left
  base_subset_visible := by
    rw [b.roundBallEmbedding_visible_image roundCenter S r hrpos hS hball]
    exact hbase
  buffered := hbuffer

/-- A version using only physical pointwise distances for the finite causal
base; its source-branch membership follows from the full cone enclosure. -/
def ofBranchBounds (c : LayerCircuit F Y Z)
    (hrpos : 0 < r) (hrR : r ≤ R) (hfinite : data.IsExtendible Λ)
    (Winput : Set P) (Q : Finset s.Occurrence)
    {branchCenter : Ambient d} {q : ℝ} (b : BallSection s branchCenter q)
    (hq : q ≤ R) (hadmitted : ball branchCenter R ⊆ U)
    (hcone : c.geometric.cone Q ⊆ (s.regionSites b.patch : Set s.Occurrence))
    (roundCenter : Ambient d) (S : ℝ) (hS : r ≤ S)
    (hball : closedBall roundCenter (S+3*r) ⊆ ball branchCenter q)
    (hinput : b.patch ∩ s.map ⁻¹' ball roundCenter (S+2*r) ⊆ Winput)
    (hbound : ∀ x ∈ c.causalBase hrR hfinite Q, ‖s.map x.val.2-roundCenter‖ ≤ S)
    (hbuffer : ∀ x ∈ ball roundCenter (S+2*r), ball x R ⊆ U) :
    RoundCausalCover c hrpos hrR hfinite Winput Q :=
  ofBranchGeometry c hrpos hrR hfinite Winput Q b hq hadmitted hcone roundCenter S hS
    hball hinput (c.causalBase_subset_branch_closedBall hrR hfinite Q b hcone
      roundCenter S hbound) hbuffer

end RoundCausalCover

end ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.causalBase_subset_branch_closedBall,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.RoundCausalCover.ofBranchGeometry,
      ``ExtendibilityPaper.ImmersedBranchCircuit.LayerCircuit.RoundCausalCover.ofBranchBounds] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
