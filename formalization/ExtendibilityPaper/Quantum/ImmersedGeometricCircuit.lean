import ExtendibilityPaper.Quantum.ImmersedBranchCircuit
import ExtendibilityPaper.Quantum.MicroRecipeAdmission

/-!
# Geometrically admitted microscopic recipes on immersed sources

The full geometric support must fit a selected source ball branch before
the finite spin configuration is extracted. Extendibility on the original
geometric family then supplies every quantum recovery gate. No assumption
is made on configurations whose occupied sites fit a ball but whose full
geometric support does not.
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints

open FiniteSystem
open Geometry.MicroRecipe

universe u v w

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R}

/-- Each allowed microscopic configuration fits geometrically inside its
chosen reference branch, retaining the original data-ball admission. -/
structure GeometricConfigurationFamily (s : Source H P) (data : BallDataOn H U R)
    (W : Set P) (r : ℝ) (Γ : Set (Configuration E)) (ι : Type*) where
  query : ι → ReferenceQuery s U W R r
  configuration : ι → Configuration E
  allowed : ∀ i, configuration i ∈ Γ
  enclosed : ∀ i, (configuration i).support ⊆ Metric.ball (query i).center r

namespace GeometricConfigurationFamily

variable {Γ : Set (Configuration E)} {ι : Type*}
variable (F : GeometricConfigurationFamily s data W r Γ ι)

omit [CompactSpace P] in
theorem support_bounded (i : ι) : Bornology.IsBounded (F.configuration i).support :=
  Metric.isBounded_ball.subset (F.enclosed i)

/-- Extract all physical sites of the full admitted configuration. -/
def physicalConfiguration (i : ι) : FiniteLocalAxioms.Configuration H.Site :=
  (F.configuration i).ambientConfiguration H (F.support_bounded i)

/-- Full geometric enclosure, rather than site containment, establishes
membership in the finite family on which physical recovery is available. -/
def toConfigurationFamily (hr : r ≤ R) :
    ConfigurationFamily s data W r (Admission.admittedConfigurations H U R Γ) ι where
  query := F.query
  configuration := F.physicalConfiguration
  allowed i := ⟨F.configuration i, F.allowed i, (F.query i).center,
    (F.query i).data_admitted, (F.enclosed i).trans (Metric.ball_subset_ball hr), rfl⟩
  enclosed i := (F.configuration i).ambientConfiguration_support_subset H
    (F.support_bounded i) Metric.isBounded_ball (F.enclosed i)

omit [CompactSpace P] in
@[simp] theorem toConfigurationFamily_query (hr : r ≤ R) (i : ι) :
    (F.toConfigurationFamily hr).query i = F.query i := rfl

omit [CompactSpace P] in
@[simp] theorem toConfigurationFamily_configuration (hr : r ≤ R) (i : ι) :
    (F.toConfigurationFamily hr).configuration i = F.physicalConfiguration i := rfl

/-- The original geometric extendibility hypothesis suffices for every
actual branch recovery, with no additional quantum premise. -/
def localGate (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ) (i : ι) :
    PatchCircuit.LocalGate ((F.toConfigurationFamily hr).constraints hr) :=
  (F.toConfigurationFamily hr).localGate hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata) i

/-- A circuit with genuine geometric admission compiles to one channel
before choosing the spectator. Its reference family remains all immersed
ball tests, not just the finitely many recipes used by that circuit. -/
theorem exists_channel (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ)
    {Y Z : Finset s.Occurrence}
    (c : ImmersedBranchCircuit.LayerCircuit (F.toConfigurationFamily hr) Y Z) :
    ∃ Φ : QChannel (Basis s.localBasis Y) (Basis s.localBasis Z),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((ImmersedConstraints.constraints s data W r hr).witnessStatesWithAncilla A)
          ((restriction (H := s.localBasis) c.source_subset).ancilla A)
          ((restriction (H := s.localBasis) c.target_subset).ancilla A) (Φ.ancilla A) :=
  c.exists_channel hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)

/-- The explicit geometric-family circuit channel has no witness or
spectator parameter. -/
def channel (hr : r ≤ R) (hdata : Admission.IsReferenceExtendible data Γ)
    {Y Z : Finset s.Occurrence}
    (c : ImmersedBranchCircuit.LayerCircuit (F.toConfigurationFamily hr) Y Z) :
    QChannel (Basis s.localBasis Y) (Basis s.localBasis Z) :=
  c.channel hr ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata)

theorem channel_realizes_ancilla (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) {Y Z : Finset s.Occurrence}
    (c : ImmersedBranchCircuit.LayerCircuit (F.toConfigurationFamily hr) Y Z)
    (A : Type*) [Fintype A] [DecidableEq A] :
    Realizes ((ImmersedConstraints.constraints s data W r hr).witnessStatesWithAncilla A)
      ((restriction (H := s.localBasis) c.source_subset).ancilla A)
      ((restriction (H := s.localBasis) c.target_subset).ancilla A)
      ((F.channel hr hdata c).ancilla A) :=
  c.realizes_ancilla hr
    ((Admission.isReferenceExtendible_iff_isExtendible_admitted data Γ).mp hdata) A

end GeometricConfigurationFamily

end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.toConfigurationFamily,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.localGate,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.exists_channel,
      ``ExtendibilityPaper.ImmersedConstraints.GeometricConfigurationFamily.channel_realizes_ancilla] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
