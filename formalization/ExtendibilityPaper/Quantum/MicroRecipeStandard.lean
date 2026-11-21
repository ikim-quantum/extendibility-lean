import ExtendibilityPaper.Geometry.MicroRecipeStandard
import ExtendibilityPaper.Quantum.MicroRecipeAmbient

/-!
# Standard graph recipes as complete physical quantum configurations

The reference scale is fixed by `StandardGraphRecipe`: its disk scale is
exactly `r₁ / 6`, its normalized maps are half-Lipschitz, and its full support
fits a physical `r₁`-ball. Every ambient site in that support is included.

The original data radius `r₂` is kept distinct from the reference radius.
Applying extendible data requires `r₁ ≤ r₂` and physical admission of the
original radius-`r₂` ball. No global quantum state is assumed.

This is the graph subclass already specified in `MicroRecipeStandard`, not
an identification with the manuscript's entire linking-degree family.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe

universe u v

variable {E : Type*} {F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

namespace StandardGraphRecipe

variable {a r₁ : ℝ}

omit [ProperSpace F] in
/-- Boundedness of the actual configuration follows from its proved radius bound. -/
theorem support_bounded (q : StandardGraphRecipe E F a r₁) :
    Bornology.IsBounded q.configuration.support :=
  Metric.isBounded_ball.subset q.support_subset_ball

/-- The complete physical configuration associated with the standard recipe. -/
def ambientConfiguration (q : StandardGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) : FiniteLocalAxioms.Configuration H.Site :=
  q.configuration.ambientConfiguration H q.support_bounded

@[simp] theorem mem_ambientConfiguration_B (q : StandardGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) (i : H.Site) :
    i ∈ (q.ambientConfiguration H).B ↔
      H.position i ∈ Metric.thickening a q.lowerSheet \ Metric.thickening a q.upperSheet := by
  change i ∈ (q.configuration.ambientConfiguration H q.support_bounded).B ↔ _
  rw [Configuration.mem_ambientConfiguration_B, q.configuration_B]

@[simp] theorem mem_ambientConfiguration_C (q : StandardGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) (i : H.Site) :
    i ∈ (q.ambientConfiguration H).C ↔
      H.position i ∈ q.interior \
        (Metric.thickening a q.lowerSheet ∪ Metric.thickening a q.upperSheet) := by
  change i ∈ (q.configuration.ambientConfiguration H q.support_bounded).C ↔ _
  rw [Configuration.mem_ambientConfiguration_C, q.configuration_C]

@[simp] theorem mem_ambientConfiguration_D (q : StandardGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) (i : H.Site) :
    i ∈ (q.ambientConfiguration H).D ↔
      H.position i ∈ Metric.thickening a q.upperSheet \ Metric.thickening a q.lowerSheet := by
  change i ∈ (q.configuration.ambientConfiguration H q.support_bounded).D ↔ _
  rw [Configuration.mem_ambientConfiguration_D, q.configuration_D]

@[simp] theorem mem_ambientConfiguration_E (q : StandardGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) (i : H.Site) :
    i ∈ (q.ambientConfiguration H).E ↔
      H.position i ∈ Metric.thickening a q.lowerSheet ∩ Metric.thickening a q.upperSheet := by
  change i ∈ (q.configuration.ambientConfiguration H q.support_bounded).E ↔ _
  rw [Configuration.mem_ambientConfiguration_E, q.configuration_E]

@[simp] theorem ambientConfiguration_support (q : StandardGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) :
    (q.ambientConfiguration H).support =
      H.regionSites q.configuration.support q.support_bounded :=
  q.configuration.ambientConfiguration_support H q.support_bounded

/-- Every site of the complete configuration lies in the proved reference ball. -/
theorem ambientConfiguration_support_subset_referenceBall (q : StandardGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) :
    (q.ambientConfiguration H).support ⊆
      H.regionSites (Metric.ball q.referenceCenter r₁) Metric.isBounded_ball :=
  q.configuration.ambientConfiguration_support_subset H q.support_bounded
    Metric.isBounded_ball q.support_subset_ball

theorem ambientConfiguration_support_subset_dataBall (q : StandardGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) {r₂ : ℝ} (hscale : r₁ ≤ r₂) :
    (q.ambientConfiguration H).support ⊆
      H.regionSites (Metric.ball q.referenceCenter r₂) Metric.isBounded_ball :=
  (q.ambientConfiguration_support_subset_referenceBall H).trans
    (H.regionSites_mono Metric.isBounded_ball Metric.isBounded_ball
      (Metric.ball_subset_ball hscale))

open FiniteSystem

variable {H : AmbientSpinSystem.{u,v} F} {U : Set F} {r₂ : ℝ}

/-- The entire recipe reference from an admitted original data ball. -/
def reference (q : StandardGraphRecipe E F a r₁) (data : BallDataOn H U r₂)
    (hscale : r₁ ≤ r₂) (hadmitted : Metric.ball q.referenceCenter r₂ ⊆ U) :
    QState (Basis H.siteBasis (q.ambientConfiguration H).support) :=
  data.finiteMarginal _ q.referenceCenter hadmitted
    (q.ambientConfiguration_support_subset_dataBall H hscale)

/-- Admission requires an actual enclosing physical data ball, not merely
containment of the occupied sites in such a ball. -/
def Admitted (q : StandardGraphRecipe E F a r₁) (U : Set F) (r₂ : ℝ) : Prop :=
  ∃ c : F, Metric.ball c r₂ ⊆ U ∧ q.configuration.support ⊆ Metric.ball c r₂

/-- A reference obtained using any geometrically admitted enclosing data ball. -/
def referenceAt (q : StandardGraphRecipe E F a r₁) (data : BallDataOn H U r₂)
    (c : F) (hc : Metric.ball c r₂ ⊆ U)
    (hgeom : q.configuration.support ⊆ Metric.ball c r₂) :
    QState (Basis H.siteBasis (q.ambientConfiguration H).support) :=
  data.finiteMarginal _ c hc
    (q.configuration.ambientConfiguration_support_subset H q.support_bounded
      Metric.isBounded_ball hgeom)

/-- Once a recipe has a geometric host, overlap consistency identifies its
reference with every other admitted host containing the same finite sites. -/
theorem referenceAt_eq_finiteMarginal (q : StandardGraphRecipe E F a r₁)
    (data : BallDataOn H U r₂) (c d : F)
    (hc : Metric.ball c r₂ ⊆ U) (hd : Metric.ball d r₂ ⊆ U)
    (hgeom : q.configuration.support ⊆ Metric.ball c r₂)
    (hsites : (q.ambientConfiguration H).support ⊆
      H.regionSites (Metric.ball d r₂) Metric.isBounded_ball) :
    q.referenceAt data c hc hgeom =
      data.finiteMarginal (q.ambientConfiguration H).support d hd hsites :=
  data.finiteMarginal_independent _ c d hc hd _ hsites

end StandardGraphRecipe

/-- All complete ambient physical configurations obtained from standard graph
recipes at the specified thickness and reference scale. -/
def standardAmbientGraphConfigurations (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : AmbientSpinSystem.{u,v} F) (a r₁ : ℝ) :
    Set (FiniteLocalAxioms.Configuration H.Site) :=
  Set.range (fun q : StandardGraphRecipe E F a r₁ => q.ambientConfiguration H)

/-- The finite family contains only recipes having an actual geometric host
inside the domain of the original data. An empty gap between spins cannot
serve as a substitute for this geometric admission. -/
def admittedStandardAmbientGraphConfigurations
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : AmbientSpinSystem.{u,v} F) (U : Set F) (a r₁ r₂ : ℝ) :
    Set (FiniteLocalAxioms.Configuration H.Site) :=
  {p | ∃ q : StandardGraphRecipe E F a r₁,
    q.ambientConfiguration H = p ∧ q.Admitted U r₂}

/-- Recipewise extendibility with geometric admission. The entire support
must lie in the queried original data ball, which itself must lie in `U`. -/
def IsReferenceExtendible (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : AmbientSpinSystem.{u,v} F} {U : Set F} {r₂ : ℝ}
    (data : BallDataOn H U r₂) (a r₁ : ℝ) : Prop :=
  ∀ (q : StandardGraphRecipe E F a r₁) (c : F) (hc : Metric.ball c r₂ ⊆ U)
    (hgeom : q.configuration.support ⊆ Metric.ball c r₂),
    let ρ := q.referenceAt (H := H) data c hc hgeom
    (q.ambientConfiguration H).Extendible H.siteBasis ρ

/-- The finite formulation and the geometrically admitted formulation agree
exactly. The reverse host change uses full-overlap consistency of the data. -/
theorem isReferenceExtendible_iff_isExtendible_admitted
    {H : AmbientSpinSystem.{u,v} F} {U : Set F} {a r₁ r₂ : ℝ}
    (data : BallDataOn H U r₂) :
    IsReferenceExtendible E data a r₁ ↔
      data.IsExtendible (admittedStandardAmbientGraphConfigurations E H U a r₁ r₂) := by
  constructor
  · intro h p hp d hd hsites
    obtain ⟨q, rfl, c, hc, hgeom⟩ := hp
    have hq := h q c hc hgeom
    rw [q.referenceAt_eq_finiteMarginal data c d hc hd hgeom hsites] at hq
    exact hq
  · intro h q c hc hgeom
    exact h (q.ambientConfiguration H) ⟨q, rfl, c, hc, hgeom⟩ c hc
      (q.configuration.ambientConfiguration_support_subset H q.support_bounded
        Metric.isBounded_ball hgeom)

/-- Testing the unrestricted finite family is sufficient. On a restricted
physical domain it can be stronger than geometric recipewise extendibility. -/
theorem isReferenceExtendible_of_isExtendible
    {H : AmbientSpinSystem.{u,v} F} {U : Set F} {a r₁ r₂ : ℝ}
    (data : BallDataOn H U r₂)
    (h : data.IsExtendible (standardAmbientGraphConfigurations E H a r₁)) :
    IsReferenceExtendible E data a r₁ := by
  apply (isReferenceExtendible_iff_isExtendible_admitted data).mpr
  intro p hp c hc hs
  obtain ⟨q, rfl, _⟩ := hp
  exact h _ ⟨q, rfl⟩ c hc hs

/-- Globally supplied data admit every recipe at the reference scale. -/
theorem admittedStandardAmbientGraphConfigurations_univ
    (H : AmbientSpinSystem.{u,v} F) {a r₁ r₂ : ℝ} (hscale : r₁ ≤ r₂) :
    admittedStandardAmbientGraphConfigurations E H Set.univ a r₁ r₂ =
      standardAmbientGraphConfigurations E H a r₁ := by
  ext p
  constructor
  · rintro ⟨q, rfl, _⟩
    exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, rfl, q.referenceCenter, Set.subset_univ _,
      q.support_subset_ball.trans (Metric.ball_subset_ball hscale)⟩

theorem isReferenceExtendible_iff_isExtendible_global
    {H : AmbientSpinSystem.{u,v} F} {a r₁ r₂ : ℝ}
    (data : BallData H r₂) (hscale : r₁ ≤ r₂) :
    IsReferenceExtendible E data a r₁ ↔
      data.IsExtendible (standardAmbientGraphConfigurations E H a r₁) := by
  rw [isReferenceExtendible_iff_isExtendible_admitted,
    admittedStandardAmbientGraphConfigurations_univ H hscale]

namespace StandardGraphRecipe

variable {a r₁ : ℝ}

theorem ambientConfiguration_mem (q : StandardGraphRecipe E F a r₁)
    (H : AmbientSpinSystem.{u,v} F) :
    q.ambientConfiguration H ∈ standardAmbientGraphConfigurations E H a r₁ :=
  ⟨q, rfl⟩

open FiniteSystem

variable {H : AmbientSpinSystem.{u,v} F} {U : Set F} {r₂ : ℝ}

/-- A larger allowed family can supply the quantum recovery for this exact
standard physical recipe. The original data-ball admission remains explicit. -/
theorem reference_extendible_of_family (q : StandardGraphRecipe E F a r₁)
    (data : BallDataOn H U r₂) (hscale : r₁ ≤ r₂)
    (hadmitted : Metric.ball q.referenceCenter r₂ ⊆ U)
    {Λ : Set (FiniteLocalAxioms.Configuration H.Site)} (hdata : data.IsExtendible Λ)
    (hfamily : standardAmbientGraphConfigurations E H a r₁ ⊆ Λ) :
    let ρ := q.reference (H := H) data hscale hadmitted
    (q.ambientConfiguration H).Extendible H.siteBasis ρ :=
  hdata (q.ambientConfiguration H) (hfamily (q.ambientConfiguration_mem H))
    q.referenceCenter hadmitted (q.ambientConfiguration_support_subset_dataBall H hscale)

/-- Extendibility of the exact standard ambient family supplies the actual
recovery test on every geometrically admitted recipe reference. On a finite
domain its hypothesis is a sufficient, potentially stronger assumption. -/
theorem reference_extendible (q : StandardGraphRecipe E F a r₁)
    (data : BallDataOn H U r₂) (hscale : r₁ ≤ r₂)
    (hadmitted : Metric.ball q.referenceCenter r₂ ⊆ U)
    (hdata : data.IsExtendible (standardAmbientGraphConfigurations E H a r₁)) :
    let ρ := q.reference (H := H) data hscale hadmitted
    (q.ambientConfiguration H).Extendible H.siteBasis ρ :=
  q.reference_extendible_of_family data hscale hadmitted hdata (Set.Subset.refl _)

/-- The resulting channel preserves every external correlation. It is chosen
before the purifying system or correlated extension is supplied. -/
theorem exists_recovery (q : StandardGraphRecipe E F a r₁)
    (data : BallDataOn H U r₂) (hscale : r₁ ≤ r₂)
    (hadmitted : Metric.ball q.referenceCenter r₂ ⊆ U)
    (hdata : data.IsExtendible (standardAmbientGraphConfigurations E H a r₁)) :
    ∃ R : QChannel (Basis H.siteBasis (q.ambientConfiguration H).input)
        (Basis H.siteBasis (q.ambientConfiguration H).output),
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × Basis H.siteBasis (q.ambientConfiguration H).support)),
        Matrix.partialTraceLeft ρ.val = (q.reference data hscale hadmitted).val →
        (R.ancilla A).mapState
            (((q.ambientConfiguration H).inputReadout H.siteBasis).ancilla A |>.mapState ρ) =
          (((q.ambientConfiguration H).outputReadout H.siteBasis).ancilla A |>.mapState ρ) := by
  obtain ⟨R, hR⟩ := q.reference_extendible data hscale hadmitted hdata
  exact ⟨R, fun A _ _ ρ hρ => hR.on_state ρ hρ⟩

end StandardGraphRecipe

namespace IsReferenceExtendible

open FiniteSystem
variable {H : AmbientSpinSystem.{u,v} F} {U : Set F} {a r₁ r₂ : ℝ}
variable {data : BallDataOn H U r₂}

/-- The designated radius-bound center is a convenient admitted host for
recipewise extendibility; no unrestricted finite-family axiom is needed. -/
theorem reference_extendible (h : IsReferenceExtendible E data a r₁)
    (q : StandardGraphRecipe E F a r₁) (hscale : r₁ ≤ r₂)
    (hadmitted : Metric.ball q.referenceCenter r₂ ⊆ U) :
    let ρ := q.reference (H := H) data hscale hadmitted
    (q.ambientConfiguration H).Extendible H.siteBasis ρ :=
  h q q.referenceCenter hadmitted
    (q.support_subset_ball.trans (Metric.ball_subset_ball hscale))

/-- A geometrically admitted recipe supplies one channel, uniformly for all
external systems and all correlated extensions of its actual reference. -/
theorem exists_recovery (h : IsReferenceExtendible E data a r₁)
    (q : StandardGraphRecipe E F a r₁) (c : F) (hc : Metric.ball c r₂ ⊆ U)
    (hgeom : q.configuration.support ⊆ Metric.ball c r₂) :
    ∃ R : QChannel (Basis H.siteBasis (q.ambientConfiguration H).input)
        (Basis H.siteBasis (q.ambientConfiguration H).output),
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × Basis H.siteBasis (q.ambientConfiguration H).support)),
        Matrix.partialTraceLeft ρ.val = (q.referenceAt data c hc hgeom).val →
        (R.ancilla A).mapState
            (((q.ambientConfiguration H).inputReadout H.siteBasis).ancilla A |>.mapState ρ) =
          (((q.ambientConfiguration H).outputReadout H.siteBasis).ancilla A |>.mapState ρ) := by
  obtain ⟨R, hR⟩ := h q c hc hgeom
  exact ⟨R, fun A _ _ ρ hρ => hR.on_state ρ hρ⟩

end IsReferenceExtendible

/-- Each allowed physical configuration is enclosed in a genuine reference
ball, with no omission of sites near its geometric boundary. -/
theorem standardAmbientGraphConfigurations_support_enclosed
    (H : AmbientSpinSystem.{u,v} F) {a r₁ : ℝ}
    {p : FiniteLocalAxioms.Configuration H.Site}
    (hp : p ∈ standardAmbientGraphConfigurations E H a r₁) :
    ∃ c : F, p.support ⊆ H.regionSites (Metric.ball c r₁) Metric.isBounded_ball := by
  obtain ⟨q, rfl⟩ := hp
  exact ⟨q.referenceCenter, q.ambientConfiguration_support_subset_referenceBall H⟩

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardGraphRecipe.mem_ambientConfiguration_B,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardGraphRecipe.mem_ambientConfiguration_C,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardGraphRecipe.mem_ambientConfiguration_D,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardGraphRecipe.mem_ambientConfiguration_E,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardGraphRecipe.ambientConfiguration_support,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardGraphRecipe.reference_extendible,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardGraphRecipe.exists_recovery,
      ``ExtendibilityPaper.Geometry.MicroRecipe.isReferenceExtendible_iff_isExtendible_admitted,
      ``ExtendibilityPaper.Geometry.MicroRecipe.isReferenceExtendible_iff_isExtendible_global,
      ``ExtendibilityPaper.Geometry.MicroRecipe.IsReferenceExtendible.exists_recovery,
      ``ExtendibilityPaper.Geometry.MicroRecipe.standardAmbientGraphConfigurations_support_enclosed] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
