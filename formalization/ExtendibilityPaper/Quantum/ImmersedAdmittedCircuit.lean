import ExtendibilityPaper.Quantum.ImmersedSourceCircuitBuilder

/-!
# A canonical compiler for every admitted source-branch recipe

The query type contains the geometric recipe, the actual ball section, and
full geometric admission. A source circuit needs only a transformation proof
and one such provenance witness for each gate. Its quantum realization is
then supplied by the original geometric extendibility axiom.
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints

open FiniteSystem Geometry.MicroRecipe

universe u v w

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {U : Set E} {R r : ℝ} (data : BallDataOn H U R)
variable (W : Set P) (r : ℝ) (Γ : Set (Configuration E))

/-- The original data-ball admission and full support enclosure are retained
as geometric facts before any finite spin set is extracted. -/
structure AdmittedRecipe where
  query : ReferenceQuery s U W R r
  configuration : Configuration E
  allowed : configuration ∈ Γ
  enclosed : configuration.support ⊆ Metric.ball query.center r

/-- The canonical family of all available geometric branch recipes. -/
def admittedRecipeFamily :
    GeometricConfigurationFamily s data W r Γ (AdmittedRecipe s (U := U) (R := R) W r Γ) where
  query := AdmittedRecipe.query
  configuration := AdmittedRecipe.configuration
  allowed := AdmittedRecipe.allowed
  enclosed := AdmittedRecipe.enclosed

/-- A gate's origin is supplied by one actual admitted recipe and branch. -/
def HasAdmittedRecipeProvenance (C : Geometry.Circuit P) : Prop :=
  ∀ L ∈ C, ∀ i : Fin L.count,
    ∃ q : AdmittedRecipe s (U := U) (R := R) W r Γ,
      q.query.branch.sourceGate q.configuration.toGate = L.gate i

variable {W r Γ}

/-- Compile directly from ordinary geometric transformations and actual
branch provenance. No quantum data enter the geometric compilation. -/
def compileAdmittedCircuit {C : Geometry.Circuit P} {Y Z : Set P}
    (hC : C.Transforms Y Z) (hp : HasAdmittedRecipeProvenance s (U := U) (R := R) W r Γ C)
    (hY : Y ⊆ W) (hZ : Z ⊆ W) :
    (admittedRecipeFamily s data W r Γ).SourceLayerCircuit Y Z :=
  GeometricConfigurationFamily.SourceLayerCircuit.ofTransforms
    (admittedRecipeFamily s data W r Γ) hC hp hY hZ

omit [CompactSpace P] in
@[simp] theorem compileAdmittedCircuit_geometric {C : Geometry.Circuit P} {Y Z : Set P}
    (hC : C.Transforms Y Z) (hp : HasAdmittedRecipeProvenance s (U := U) (R := R) W r Γ C)
    (hY : Y ⊆ W) (hZ : Z ⊆ W) :
    (compileAdmittedCircuit s data hC hp hY hZ).geometric = C :=
  GeometricConfigurationFamily.SourceLayerCircuit.ofTransforms_geometric
    (admittedRecipeFamily s data W r Γ) hC hp hY hZ

/-- The original local extendibility premise and an actual geometric circuit
give one physical channel that reconstructs every compatible positive witness
and every spectator, retaining the original ball-constraint family. -/
theorem exists_channel_of_admittedCircuit {C : Geometry.Circuit P} {Y Z : Set P}
    (hC : C.Transforms Y Z) (hp : HasAdmittedRecipeProvenance s (U := U) (R := R) W r Γ C)
    (hY : Y ⊆ W) (hZ : Z ⊆ W) (hr : r ≤ R)
    (hdata : Admission.IsReferenceExtendible data Γ) :
    ∃ Φ : QChannel (s.RegionBasis Y) (s.RegionBasis Z),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((constraints s data W r hr).witnessStatesWithAncilla A)
          ((s.restriction hY).ancilla A) ((s.restriction hZ).ancilla A) (Φ.ancilla A) :=
  (compileAdmittedCircuit s data hC hp hY hZ).exists_channel hr hdata

end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.compileAdmittedCircuit,
      ``ExtendibilityPaper.ImmersedConstraints.compileAdmittedCircuit_geometric,
      ``ExtendibilityPaper.ImmersedConstraints.exists_channel_of_admittedCircuit] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
