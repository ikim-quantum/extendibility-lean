import ExtendibilityPaper.Quantum.MicroRecipeStandard
import ExtendibilityPaper.Geometry.MicroRecipePoint

/-!
# Dimension-independent geometric admission for quantum recipes

An arbitrary family of geometric BCDE configurations can be tested whenever
its whole geometric support fits an admitted original data ball. Boundedness
is derived from that enclosure, and all ambient spins in the support are
retained. Full-overlap consistency then permits changing the finite reference
host without weakening the original geometric admission requirement.

The same framework covers equator-based graph recipes and the controlled-gap
point-horizontal recipes. No linking-degree identification is asserted.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe

universe u v

namespace Admission

variable {F : Type u} [MetricSpace F] [ProperSpace F]
variable {H : AmbientSpinSystem.{u,v} F} {U : Set F} {R : ℝ}

omit [ProperSpace F] in
/-- Geometric enclosure itself proves the boundedness needed for finite spins. -/
theorem supportBounded {q : Configuration F} {c : F}
    (hgeom : q.support ⊆ Metric.ball c R) : Bornology.IsBounded q.support :=
  Metric.isBounded_ball.subset hgeom

open FiniteSystem

/-- The actual reference for a complete geometrically admitted configuration. -/
def reference (data : BallDataOn H U R) (q : Configuration F) (c : F)
    (hc : Metric.ball c R ⊆ U) (hgeom : q.support ⊆ Metric.ball c R) :
    QState (Basis H.siteBasis (q.ambientConfiguration H (supportBounded hgeom)).support) :=
  q.ambientReference (supportBounded hgeom) data c hc hgeom

/-- Only configurations with at least one actual geometric host enter this
finite family. Merely containing their occupied sites is insufficient. -/
def admittedConfigurations (H : AmbientSpinSystem.{u,v} F) (U : Set F) (R : ℝ)
    (Γ : Set (Configuration F)) : Set (FiniteLocalAxioms.Configuration H.Site) :=
  {p | ∃ (q : Configuration F), q ∈ Γ ∧
    ∃ (c : F) (_hc : Metric.ball c R ⊆ U) (hgeom : q.support ⊆ Metric.ball c R),
      q.ambientConfiguration H (supportBounded hgeom) = p}

/-- Extendibility on a geometric family, quantified over actual enclosing
data balls and their physical-domain admission. -/
def IsReferenceExtendible (data : BallDataOn H U R) (Γ : Set (Configuration F)) : Prop :=
  ∀ (q : Configuration F), q ∈ Γ →
    ∀ (c : F) (hc : Metric.ball c R ⊆ U) (hgeom : q.support ⊆ Metric.ball c R),
      let ρ := reference data q c hc hgeom
      (q.ambientConfiguration H (supportBounded hgeom)).Extendible H.siteBasis ρ

theorem reference_eq_finiteMarginal (data : BallDataOn H U R)
    (q : Configuration F) (c d : F) (hc : Metric.ball c R ⊆ U)
    (hd : Metric.ball d R ⊆ U) (hgeom : q.support ⊆ Metric.ball c R)
    (hsites : (q.ambientConfiguration H (supportBounded hgeom)).support ⊆
      H.regionSites (Metric.ball d R) Metric.isBounded_ball) :
    reference data q c hc hgeom =
      data.finiteMarginal (q.ambientConfiguration H (supportBounded hgeom)).support
        d hd hsites :=
  data.finiteMarginal_independent _ c d hc hd _ hsites

/-- Exact equivalence with the existing finite quantum API. A second host
need only contain the sites because the first, geometric host exists and
full-overlap consistency identifies their density matrices. -/
theorem isReferenceExtendible_iff_isExtendible_admitted
    (data : BallDataOn H U R) (Γ : Set (Configuration F)) :
    IsReferenceExtendible data Γ ↔ data.IsExtendible (admittedConfigurations H U R Γ) := by
  constructor
  · intro h p hp d hd hsites
    obtain ⟨q, hq, c, hc, hgeom, rfl⟩ := hp
    have hlocal := h q hq c hc hgeom
    rw [reference_eq_finiteMarginal data q c d hc hd hgeom hsites] at hlocal
    exact hlocal
  · intro h q hq c hc hgeom
    exact h (q.ambientConfiguration H (supportBounded hgeom))
      ⟨q, hq, c, hc, hgeom, rfl⟩ c hc
      (q.ambientConfiguration_support_subset H (supportBounded hgeom)
        Metric.isBounded_ball hgeom)

/-- One channel is chosen before the external system and its correlated state. -/
theorem IsReferenceExtendible.exists_recovery
    {data : BallDataOn H U R} {Γ : Set (Configuration F)}
    (h : IsReferenceExtendible data Γ) (q : Configuration F) (hq : q ∈ Γ)
    (c : F) (hc : Metric.ball c R ⊆ U) (hgeom : q.support ⊆ Metric.ball c R) :
    ∃ T : QChannel
        (Basis H.siteBasis (q.ambientConfiguration H (supportBounded hgeom)).input)
        (Basis H.siteBasis (q.ambientConfiguration H (supportBounded hgeom)).output),
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × Basis H.siteBasis
          (q.ambientConfiguration H (supportBounded hgeom)).support)),
        Matrix.partialTraceLeft ρ.val = (reference data q c hc hgeom).val →
        (T.ancilla A).mapState
          (((q.ambientConfiguration H (supportBounded hgeom)).inputReadout H.siteBasis).ancilla A
            |>.mapState ρ) =
          (((q.ambientConfiguration H (supportBounded hgeom)).outputReadout H.siteBasis).ancilla A
            |>.mapState ρ) := by
  obtain ⟨T, hT⟩ := h q hq c hc hgeom
  exact ⟨T, fun A _ _ ρ hρ => hT.on_state ρ hρ⟩

end Admission

variable {E : Type*} {F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
variable {H : AmbientSpinSystem.{u,v} F} {U : Set F} {a r₁ r₂ : ℝ}

/-- The existing equator-based wrapper is exactly this generic admission
framework, so the two APIs impose the same condition. -/
theorem admission_standardGraph_iff (data : BallDataOn H U r₂) :
    Admission.IsReferenceExtendible data (standardGraphConfigurations E F a r₁) ↔
      IsReferenceExtendible E data a r₁ := by
  constructor
  · intro h q c hc hgeom
    exact h q.configuration ⟨q, rfl⟩ c hc hgeom
  · intro h q hq c hc hgeom
    obtain ⟨recipe, rfl⟩ := hq
    exact h recipe c hc hgeom

/-- The finite images of admitted equator-based recipes also agree exactly. -/
theorem admission_standardGraph_family_eq :
    Admission.admittedConfigurations H U r₂ (standardGraphConfigurations E F a r₁) =
      admittedStandardAmbientGraphConfigurations E H U a r₁ r₂ := by
  ext p
  constructor
  · rintro ⟨q, ⟨recipe, rfl⟩, c, hc, hgeom, heq⟩
    exact ⟨recipe, heq, c, hc, hgeom⟩
  · rintro ⟨recipe, heq, c, hc, hgeom⟩
    exact ⟨recipe.configuration, ⟨recipe, rfl⟩, c, hc, hgeom, heq⟩

namespace StandardPointGraphRecipe

variable [Subsingleton E]

omit [ProperSpace F] in
theorem support_bounded (q : StandardPointGraphRecipe E F a r₁) :
    Bornology.IsBounded q.configuration.support :=
  Metric.isBounded_ball.subset q.support_subset_ball

/-- Every ambient site in the point-horizontal recipe, including both endpoints
and the interval interior, selected from the complete geometric support. -/
def ambientConfiguration (q : StandardPointGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) : FiniteLocalAxioms.Configuration H.Site :=
  q.configuration.ambientConfiguration H q.support_bounded

@[simp] theorem mem_ambientConfiguration_B (q : StandardPointGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) (i : H.Site) :
    i ∈ (q.ambientConfiguration H).B ↔ H.position i ∈ q.configuration.B :=
  q.configuration.mem_ambientConfiguration_B H q.support_bounded i

@[simp] theorem mem_ambientConfiguration_C (q : StandardPointGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) (i : H.Site) :
    i ∈ (q.ambientConfiguration H).C ↔ H.position i ∈ q.configuration.C :=
  q.configuration.mem_ambientConfiguration_C H q.support_bounded i

@[simp] theorem mem_ambientConfiguration_D (q : StandardPointGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) (i : H.Site) :
    i ∈ (q.ambientConfiguration H).D ↔ H.position i ∈ q.configuration.D :=
  q.configuration.mem_ambientConfiguration_D H q.support_bounded i

@[simp] theorem mem_ambientConfiguration_E (q : StandardPointGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) (i : H.Site) :
    i ∈ (q.ambientConfiguration H).E ↔ H.position i ∈ q.configuration.E :=
  q.configuration.mem_ambientConfiguration_E H q.support_bounded i

@[simp] theorem ambientConfiguration_support (q : StandardPointGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) :
    (q.ambientConfiguration H).support =
      H.regionSites q.configuration.support q.support_bounded :=
  q.configuration.ambientConfiguration_support H q.support_bounded

/-- The explicit endpoint-gap bound, rather than a nonexistent equator,
places the complete physical configuration in its reference ball. -/
theorem ambientConfiguration_support_subset_ball (q : StandardPointGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) :
    (q.ambientConfiguration H).support ⊆
      H.regionSites (Metric.ball q.referenceCenter r₁) Metric.isBounded_ball :=
  q.configuration.ambientConfiguration_support_subset H q.support_bounded
    Metric.isBounded_ball q.support_subset_ball

open FiniteSystem

def reference (q : StandardPointGraphRecipe E F a r₁) (data : BallDataOn H U r₂)
    (hscale : r₁ ≤ r₂) (hadmitted : Metric.ball q.referenceCenter r₂ ⊆ U) :
    QState (Basis H.siteBasis (q.ambientConfiguration H).support) :=
  Admission.reference data q.configuration q.referenceCenter hadmitted
    (q.support_subset_ball.trans (Metric.ball_subset_ball hscale))

theorem reference_extendible (q : StandardPointGraphRecipe E F a r₁)
    (data : BallDataOn H U r₂) (hscale : r₁ ≤ r₂)
    (hadmitted : Metric.ball q.referenceCenter r₂ ⊆ U)
    (hdata : Admission.IsReferenceExtendible data (standardPointGraphConfigurations E F a r₁)) :
    let ρ := q.reference (H := H) data hscale hadmitted
    (q.ambientConfiguration H).Extendible H.siteBasis ρ :=
  hdata q.configuration ⟨q, rfl⟩ q.referenceCenter hadmitted
    (q.support_subset_ball.trans (Metric.ball_subset_ball hscale))

end StandardPointGraphRecipe

/-- The point-horizontal case uses precisely the same admission equivalence. -/
theorem admission_pointGraph_iff [Subsingleton E] (data : BallDataOn H U r₂) :
    Admission.IsReferenceExtendible data (standardPointGraphConfigurations E F a r₁) ↔
      data.IsExtendible (Admission.admittedConfigurations H U r₂
        (standardPointGraphConfigurations E F a r₁)) :=
  Admission.isReferenceExtendible_iff_isExtendible_admitted data _

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.Admission.isReferenceExtendible_iff_isExtendible_admitted,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Admission.IsReferenceExtendible.exists_recovery,
      ``ExtendibilityPaper.Geometry.MicroRecipe.admission_standardGraph_iff,
      ``ExtendibilityPaper.Geometry.MicroRecipe.admission_standardGraph_family_eq,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointGraphRecipe.ambientConfiguration_support,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointGraphRecipe.reference_extendible,
      ``ExtendibilityPaper.Geometry.MicroRecipe.admission_pointGraph_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
