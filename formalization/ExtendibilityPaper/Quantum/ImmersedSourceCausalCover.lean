import ExtendibilityPaper.Quantum.ImmersedRoundCausalCover
import ExtendibilityPaper.Quantum.ImmersedBranchUntouched

/-!
# Source geometry supplies finite causal covers

The compiled occurrence circuit retains the original source geometry. A
finite cone maps into the complete source cone, and its actual input base
maps into the original source causal base. Consequently source branch
enclosures and physical bounds supply the finite round-cover hypotheses.
These statements do not assume that every source point carries a spin.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit

open Geometry.MicroRecipe

universe u v w

section General

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R} {Γ : Set (Configuration E)} {ι : Type*}
variable {F : GeometricConfigurationFamily s data W r Γ ι} {Y Z A B : Set P}

/-- Each actual occurrence in the finite cone projects into the complete
source cone of the original target region. -/
theorem sourcePoint_mem_toFiniteCircuit_cone (c : SourceLayerCircuit F Y Z)
    (hr : r ≤ R) {x : s.Occurrence}
    (hx : x ∈ (c.toFiniteCircuit hr).geometric.cone (s.regionSites A)) :
    s.sourcePoint x ∈ c.geometric.cone A := by
  have htarget : s.sourcePoint '' (s.regionSites A : Set s.Occurrence) ⊆ A := by
    rintro p ⟨i, hi, rfl⟩
    exact (s.mem_regionSites A i).mp hi
  exact c.geometric.cone_mono htarget
    (c.image_toFiniteCircuit_cone_subset hr (s.regionSites A) ⟨x, hx, rfl⟩)

/-- Enclosing the entire source cone encloses every actual finite occurrence
of the compiled circuit's cone. -/
theorem toFiniteCircuit_cone_subset_regionSites (c : SourceLayerCircuit F Y Z)
    (hr : r ≤ R) (hcone : c.geometric.cone A ⊆ B) :
    (c.toFiniteCircuit hr).geometric.cone (s.regionSites A) ⊆
      (s.regionSites B : Set s.Occurrence) := by
  intro x hx
  exact (s.mem_regionSites B x).mpr
    (hcone (c.sourcePoint_mem_toFiniteCircuit_cone hr hx))

/-- The finite causal input is contained in the original source input and
the original source cone, hence in their actual intersection. -/
theorem sourcePoint_mem_toFiniteCircuit_causalBase (c : SourceLayerCircuit F Y Z)
    (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ)
    (hAZ : A ⊆ Z) {x : s.Occurrence}
    (hx : x ∈ (c.toFiniteCircuit hr).causalBase hr
      ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)
      (s.regionSites A)) :
    s.sourcePoint x ∈ c.geometric.causalBase Y A := by
  refine ⟨?_, c.sourcePoint_mem_toFiniteCircuit_cone hr
    ((c.toFiniteCircuit hr).causalBase_subset_cone hr
      ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)
      (s.regionSites A) hx)⟩
  exact (s.mem_regionSites Y x).mp
    ((c.toFiniteCircuit hr).causalBase_subset hr
      ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)
      (s.regionSites_mono hAZ) hx)

/-- Complete query disjointness on the source implies literal disjointness
of its finite readout from every compiled gate support. -/
theorem toFiniteCircuit_query_untouched (c : SourceLayerCircuit F Y Z)
    (hr : r ≤ R) (t : ReferenceQuery s U Z R r)
    (hdis : ∀ L ∈ c.geometric, ∀ i, Disjoint t.branch.patch (L.gate i).support) :
    ∀ L ∈ (c.toFiniteCircuit hr).geometric, ∀ i,
      Disjoint (s.regionSites t.branch.patch : Set s.Occurrence) (L.gate i).support :=
  c.toFiniteCircuit_untouched hr hdis

end General

section Round

open Geometry

variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {P : Type v} [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set (Ambient d)} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R} {Γ : Set (Configuration (Ambient d))} {ι : Type*}
variable {F : GeometricConfigurationFamily s data W r Γ ι} {Y Z A : Set P}

omit [NeZero d] in
/-- A physical bound on the source causal base holds for the actual finite
input base of the same compiled circuit and the same selected recoveries. -/
theorem toFiniteCircuit_causalBase_norm_le (c : SourceLayerCircuit F Y Z)
    (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ)
    (hAZ : A ⊆ Z) (center : Ambient d) (S : ℝ)
    (hbound : ∀ p ∈ c.geometric.causalBase Y A, ‖s.map p-center‖ ≤ S) :
    ∀ x ∈ (c.toFiniteCircuit hr).causalBase hr
      ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)
      (s.regionSites A), ‖s.map x.val.2-center‖ ≤ S := by
  intro x hx
  exact hbound _ (c.sourcePoint_mem_toFiniteCircuit_causalBase hr hdata hAZ hx)

/-- Construct the full finite round comparison from bounds stated entirely
on the original geometric source circuit. The embedding, finite enclosure,
and finite-base bound are derived, not supplied as new assumptions. -/
def roundCausalCover_of_sourceBounds (c : SourceLayerCircuit F Y Z)
    (hrpos : 0 < r) (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ)
    (Winput : Set P) (t : ReferenceQuery s U Z R r)
    {branchCenter : Ambient d} {q : ℝ} (b : BallSection s branchCenter q)
    (hq : q ≤ R) (hadmitted : ball branchCenter R ⊆ U)
    (hcone : c.geometric.cone t.branch.patch ⊆ b.patch)
    (roundCenter : Ambient d) (S : ℝ) (hS : r ≤ S)
    (hball : closedBall roundCenter (S+3*r) ⊆ ball branchCenter q)
    (hinput : b.patch ∩ s.map ⁻¹' ball roundCenter (S+2*r) ⊆ Winput)
    (hbound : ∀ p ∈ c.geometric.causalBase Y t.branch.patch,
      ‖s.map p-roundCenter‖ ≤ S)
    (hbuffer : ∀ x ∈ ball roundCenter (S+2*r), ball x R ⊆ U) :
    ImmersedBranchCircuit.LayerCircuit.RoundCausalCover (c.toFiniteCircuit hr)
      hrpos hr ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)
      Winput (s.regionSites t.branch.patch) :=
  ImmersedBranchCircuit.LayerCircuit.RoundCausalCover.ofBranchBounds
    (c.toFiniteCircuit hr) hrpos hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)
    Winput (s.regionSites t.branch.patch) b hq hadmitted
    (c.toFiniteCircuit_cone_subset_regionSites hr hcone) roundCenter S hS hball hinput
    (c.toFiniteCircuit_causalBase_norm_le hr hdata t.patch_subset roundCenter S hbound) hbuffer

end Round

end ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.sourcePoint_mem_toFiniteCircuit_cone,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_cone_subset_regionSites,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.sourcePoint_mem_toFiniteCircuit_causalBase,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_query_untouched,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.toFiniteCircuit_causalBase_norm_le,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.SourceLayerCircuit.roundCausalCover_of_sourceBounds] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
